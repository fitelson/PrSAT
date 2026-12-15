#!/bin/sh
# Upload the built app (dist/) to the web server.
#
#   npm run deploy          build, then run this script
#   sh scripts/deploy.sh    upload the dist/ that is already built
#
# A plain "scp -r dist/." writes over the live files one at a time, index.html
# first: for the length of the 40 MB engine upload the live page names a bundle
# that is not on the server yet, and nothing is ever removed. This script:
#
#   1. copies dist/ to a new staging directory beside the live one;
#   2. checks every staged file against the local file (cksum);
#   3. moves the files into the live directory with mv, which is a rename, so
#      a visitor gets a whole old file or a whole new one. Bundles and the Z3
#      engine go first, then .htaccess, and index.html goes last, so the page
#      never names a file that is not there;
#   4. asks the live address for the page and the files it names. If they are
#      not served, it puts the previous .htaccess back at once (a new .htaccess
#      is the one file that can take the whole directory down), asks again,
#      and stops with an error either way;
#   5. after a passing check, removes superseded hashed bundles
#      (assets/index-*.js, .css) that the new index.html does not use, and
#      reports any other file it leaves alone.
#
# The live .htaccess and index.html are kept as .htaccess.previous and
# index.html.previous before they are replaced. Until step 5 the bundles of
# the previous page are still on the server, so that page can be put back.
#
# First use against a server: run with DEPLOY_DRY_RUN=1, then deploy once to a
# scratch DEPLOY_DIR with DEPLOY_URL empty, and only then to the real target.
#
# Settings (environment variables):
#   DEPLOY_HOST     ssh login, default fitelson@fitelson.org. "local" treats
#                   DEPLOY_DIR as a directory on this machine (for testing).
#   DEPLOY_DIR      live directory, default /home/fitelson/www/www/PrSAT/dist
#   DEPLOY_URL      live address, default https://fitelson.org/PrSAT/dist/
#                   (empty: skip step 4)
#   DEPLOY_RETRY_WAIT  seconds to wait before asking the live address a second
#                   time when the first answer is wrong, default 5
#   DEPLOY_SRC      built app, default dist
#   DEPLOY_DRY_RUN  1: print the plan and contact nothing
set -eu

HOST=${DEPLOY_HOST-fitelson@fitelson.org}
DIR=${DEPLOY_DIR-/home/fitelson/www/www/PrSAT/dist}
URL=${DEPLOY_URL-https://fitelson.org/PrSAT/dist/}
SRC=${DEPLOY_SRC-dist}
DRY=${DEPLOY_DRY_RUN-}
RETRY_WAIT=${DEPLOY_RETRY_WAIT-5}

die() { echo "deploy: $*" >&2; exit 1; }

# The directory name is pasted into commands run on the server, so keep it plain.
case $DIR in /*) ;; *) die "DEPLOY_DIR must be an absolute path: $DIR" ;; esac
case $DIR in *[!A-Za-z0-9._/-]*|*/|*..*) die "DEPLOY_DIR has characters this script does not handle: $DIR" ;; esac
[ -f "$SRC/index.html" ] || die "$SRC/index.html is missing; run 'npm run build' first"

# Run a script (read from standard input) on the server.
remote() { if [ "$HOST" = local ]; then sh; else ssh "$HOST" sh; fi; }

# Files to install, in order: everything else, then .htaccess, then index.html.
ALL=$(cd "$SRC" && find . -type f | sed 's#^\./##' | LC_ALL=C sort)
case $ALL in *[!A-Za-z0-9._/'
'-]*) die "a file name in $SRC has characters this script does not handle" ;; esac
# These two names would end the lists this script sends to the server, and the
# two .previous names are this script's own backups.
if printf '%s\n' "$ALL" | grep -q -x -e LIST -e EOF -e '.htaccess.previous' -e 'index.html.previous'; then
  die "$SRC has a file named LIST, EOF, .htaccess.previous or index.html.previous, which this script does not handle"
fi
REST=$(printf '%s\n' "$ALL" | grep -v -x -e 'index.html' -e '.htaccess' || true)
ORDER=$REST
if [ -f "$SRC/.htaccess" ]; then ORDER="$ORDER
.htaccess"; fi
ORDER="$ORDER
index.html"

# Every bundle and engine file that index.html names must be in the build.
NAMED=$(grep -o -E '(assets/[A-Za-z0-9._-]+|z3-built\.js\?v=[0-9a-f]+)' "$SRC/index.html" | LC_ALL=C sort -u)
[ -n "$NAMED" ] || die "$SRC/index.html names no bundle"
for n in $NAMED; do
  [ -f "$SRC/${n%%\?*}" ] || die "$SRC/index.html names $n, which is not in $SRC"
done

STAGE="$DIR.upload-$(date +%Y%m%d%H%M%S)-$$"

echo "Deploying $SRC/ to $HOST:$DIR"
if command -v git >/dev/null 2>&1 && git rev-parse --git-dir >/dev/null 2>&1; then
  echo "  commit: $(git rev-parse --short HEAD)"
  if [ -n "$(git status --porcelain 2>/dev/null)" ]; then
    echo "  WARNING: the working tree has uncommitted changes; what is uploaded may not match that commit."
  fi
fi
echo "  install order:"
printf '%s\n' "$ORDER" | sed 's/^/    /'

if [ -n "$DRY" ]; then
  echo "Dry run: nothing was uploaded. Staging directory would be $STAGE"
  exit 0
fi

STAGED=
cleanup() {
  if [ -n "$STAGED" ]; then
    echo "deploy: stopped before the live files were touched; removing $STAGE" >&2
    echo "rm -rf '$STAGE'" | remote || true
  fi
}
trap cleanup EXIT

# 1. Stage.
remote <<EOF
set -eu
[ -d '$DIR' ] || { echo "deploy: live directory $DIR does not exist" >&2; exit 1; }
mkdir '$STAGE'
EOF
STAGED=1
if [ "$HOST" = local ]; then
  cp -R "$SRC/." "$STAGE/"
else
  scp -r -q "$SRC/." "$HOST:$STAGE/"
fi

# 2. Verify the staged copy.
WANT=$(cd "$SRC" && printf '%s\n' "$ORDER" | while IFS= read -r f; do cksum "$f"; done)
GOT=$(remote <<EOF
set -eu
cd '$STAGE'
chmod -R u=rwX,go=rX .
while IFS= read -r f; do cksum "\$f"; done <<'LIST'
$ORDER
LIST
EOF
)
[ "$WANT" = "$GOT" ] || die "the staged files do not match $SRC/ (upload incomplete?)"
echo "  staged and verified $(printf '%s\n' "$ORDER" | wc -l | tr -d ' ') files"

# 3. Install, index.html last.
STAGED=
trap - EXIT
if ! remote <<EOF
set -eu
cd '$STAGE'
for f in .htaccess index.html; do
  if [ -f "$DIR/\$f" ]; then cp -p "$DIR/\$f" "$DIR/\$f.previous"; fi
done
while IFS= read -r f; do
  mkdir -p "$DIR/\$(dirname "\$f")"
  mv -f "\$f" "$DIR/\$f"
done <<'LIST'
$ORDER
LIST
cd '$DIR'
find '$STAGE' -depth -type d -exec rmdir {} \; 2>/dev/null || true
[ ! -e '$STAGE' ] || echo "  WARNING: staging directory $STAGE was not empty and is still there"
EOF
then
  echo "deploy: the install step FAILED part-way; the live directory may hold some new files." >&2
  echo "  index.html goes in last, so the live page is most likely still the old one, and its bundles" >&2
  echo "  have not been removed. The files not yet installed are in $STAGE on the server." >&2
  echo "  Find the cause, run the deploy again (it uploads everything afresh), then remove $STAGE." >&2
  exit 1
fi
echo "  installed; index.html went last"

# 5. Remove superseded bundles (run only after a passing or skipped live check).
prune() {
  remote <<EOF
set -eu
cd '$DIR'
find . -type f | sed 's#^\./##' | LC_ALL=C sort | while IFS= read -r f; do
  if grep -q -x -F -e "\$f" <<'LIST'
$ORDER
.htaccess.previous
index.html.previous
LIST
  then continue; fi
  case \$f in
    assets/index-*.js|assets/index-*.css|assets/index-*.js.map|assets/index-*.css.map)
      case \$f in */*/*) echo "  left alone (not part of this build): \$f" ;; *) rm -f "\$f"; echo "  removed superseded \$f" ;; esac ;;
    *) echo "  left alone (not part of this build): \$f" ;;
  esac
done
EOF
}

# 4. Ask the live site.
if [ "$HOST" = local ] || [ -z "$URL" ]; then
  prune
  echo "Done (no live check)."
  exit 0
fi
if ! command -v curl >/dev/null 2>&1; then
  prune
  echo "Done. curl is not installed, so the live site was not checked."
  exit 0
fi

page_is_new() {
  TMP=$(mktemp)
  if curl -fsS -o "$TMP" "$URL" 2>/dev/null && cmp -s "$TMP" "$SRC/index.html"; then rm -f "$TMP"; return 0; fi
  rm -f "$TMP"; return 1
}
# Sets FAIL when the page or a file it names is not served.
live_check() {
  FAIL=
  if page_is_new; then
    echo "  live check: $URL serves the new index.html"
  else
    echo "  $URL does not serve the new index.html; asking once more in $RETRY_WAIT s"
    sleep "$RETRY_WAIT"
    if page_is_new; then
      echo "  live check: $URL serves the new index.html"
    else
      FAIL=1; echo "  LIVE CHECK FAILED: $URL does not serve the new index.html"
    fi
  fi
  for n in $NAMED; do
    code=$(curl -s -o /dev/null -w '%{http_code}' "$URL$n" || true)
    if [ "$code" = 200 ]; then echo "  live check: $n is there"; else FAIL=1; echo "  LIVE CHECK FAILED: $URL$n answered $code"; fi
  done
}

live_check
if [ -n "$FAIL" ]; then
  # A wrong .htaccess is the one file that can stop the whole directory from
  # being served (a server error, or a redirect that loops), so put the
  # previous one back without waiting to be asked. The previous .htaccess
  # serves the new files correctly: it only lacks what the new one adds.
  RESTORED=$(remote <<EOF || true
cd '$DIR' || exit 1
if [ -f .htaccess.previous ] && [ -f .htaccess ] && ! cmp -s .htaccess.previous .htaccess; then
  cp -p .htaccess.previous .htaccess.restoring && mv -f .htaccess.restoring .htaccess && echo restored
fi
EOF
)
  if [ "$RESTORED" = restored ]; then
    echo "The live site is NOT serving this build. The previous .htaccess has been put back; asking again:" >&2
    live_check
    if [ -z "$FAIL" ]; then
      echo "With the previous .htaccess the live site serves this build, so the new .htaccess is the likely cause." >&2
      echo "  The site is up, without what the new .htaccess adds. The new file is $SRC/.htaccess (from public/.htaccess)." >&2
    else
      echo "The live site is still NOT serving this build, so the new .htaccess is not the only cause." >&2
      echo "  The previous .htaccess stays in place." >&2
    fi
  else
    echo "The live site is NOT serving this build. There was no different previous .htaccess to put back." >&2
    FAIL=1
  fi
  echo "  Superseded bundles were not removed. To put the previous page back as well:" >&2
  echo "    ssh $HOST \"cp -p '$DIR/index.html.previous' '$DIR/index.html'\"" >&2
  echo "  (not if this build changed the Z3 engine files: the previous page would then load the new engine;" >&2
  echo "  build and deploy the previous commit in that case)." >&2
  exit 1
fi

case $URL in https://*)
  code=$(curl -s -o /dev/null -w '%{http_code} %{redirect_url}' "http://${URL#https://}" || true)
  case $code in 30[1278]\ https://*) echo "  live check: plain http is sent to https" ;; *) echo "  note: plain http answered '$code' (expected a redirect to https; see public/.htaccess)" ;; esac
  code=$(curl -s -o /dev/null -w '%{http_code}' "${URL}assets/" || true)
  case $code in 403|404) echo "  live check: the assets directory is not listed" ;; *) echo "  note: ${URL}assets/ answered $code (expected 404; see public/.htaccess)" ;; esac
  ;;
esac
prune
echo "Done."
