const fs = require("node:fs");
const path = require("node:path");
const [packet, output] = process.argv.slice(2);
if (!packet || !output) throw new Error("usage: node AUTHOR_REPRODUCE.cjs PACKET OUTPUT_JSON");
const recipe = JSON.parse(fs.readFileSync(path.join(packet, "AUTHOR_DATA_INPUT_RECIPE.json"), "utf8"));
const files = Object.fromEntries(recipe.inputs.map(r => [r.file, fs.readFileSync(path.join(packet, r.file), "utf8")]));
const H = new Function(files[recipe.hash_helpers] + ";return {fingerprint,canon,buildGitTree,utf8,sha1bytes,sha256bytes};")();
for (const r of recipe.inputs) {
  const p = H.fingerprint(files[r.file]);
  for (const k of ["bytes", "sha256", "git_blob_sha1", "mode"]) if (p[k] !== r[k]) throw new Error("input mismatch: " + r.file + ":" + k);
}
const verify = new Function(files[recipe.checker] + ";return " + recipe.entrypoint + ";")();
const result = verify(files, H);
fs.writeFileSync(output, JSON.stringify(result, null, 2) + "\n");
if (result.failed !== 0) process.exitCode = 1;
