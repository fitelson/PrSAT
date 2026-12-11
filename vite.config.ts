import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { defineConfig } from "vite";

// The Z3 engine files keep their names across upgrades, and fitelson.org never
// answers a revalidation with "not modified". Request them under a content hash
// so browsers can cache them for good (see public/.htaccess).
const z3_asset_version = createHash("sha256")
  .update(readFileSync("public/z3-built.js"))
  .update(readFileSync("public/z3-built.wasm"))
  .digest("hex").slice(0, 16);

export default defineConfig({
  base: './',
  define: { __Z3_ASSET_VERSION__: JSON.stringify(z3_asset_version) },
  plugins: [{
    name: "z3-asset-version",
    transformIndexHtml(html) {
      const versioned = html.replace('src="z3-built.js"', `src="z3-built.js?v=${z3_asset_version}"`);
      if (versioned === html) throw new Error("index.html no longer loads z3-built.js as expected.");
      return versioned;
    },
  }],
  server: {
    host: '127.0.0.1',
    port: 5173,
    strictPort: true,
    headers: {
      "Cross-Origin-Embedder-Policy": "require-corp",
      "Cross-Origin-Opener-Policy": "same-origin",
    },
  },
  preview: {
    host: '127.0.0.1',
    port: 4173,
    strictPort: true,
    headers: {
      "Cross-Origin-Embedder-Policy": "require-corp",
      "Cross-Origin-Opener-Policy": "same-origin",
    },
  },
});
