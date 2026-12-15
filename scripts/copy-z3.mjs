// Prepare the browser loader from the pinned package. Fail visibly if a Z3
// upgrade changes the two Emscripten hooks below. The WASM stays unmodified.
import { copyFileSync, readFileSync, writeFileSync } from 'node:fs'

const build = 'node_modules/z3-solver/build/'
let js = readFileSync(build + 'z3-built.js', 'utf8')
function replaceOnce(from, to) {
  if (js.split(from).length !== 2) throw new Error('Recheck Z3 browser lifecycle hook: ' + from)
  js = js.replace(from, to)
}

// A pending waitAsync on the page roots the entire heap even after its
// workers have gone. Use Emscripten's postMessage path on the main thread.
// Workers keep their normal mailbox. Leave the browser's Atomics API alone.
replaceOnce("if (typeof Atomics.waitAsync === 'function') {",
            "if (!ENVIRONMENT_IS_WEB && typeof Atomics.waitAsync === 'function') {")

// The dependency watcher and pool can outlive a failed WASM download.
replaceOnce('moduleRtn = readyPromise;', `if (ENVIRONMENT_IS_WEB) {
  readyPromise.catch(() => {
    clearInterval(runDependencyWatcher);
    PThread.terminateAllThreads();
  });
}
moduleRtn = readyPromise;`)
writeFileSync('public/z3-built.js', js)
copyFileSync(build + 'z3-built.wasm', 'public/z3-built.wasm')
