import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";

const here = new URL("./", import.meta.url);
const read = n => readFileSync(new URL(n, here), "utf8");
const E = JSON.parse(read("INPUTS.json"));
const D = Function(read("streaming_digests.js") + "\nreturn makeStreamingDigests;")()();
const H = Function("D", read("hash_text.js") + "\nreturn hashText;")(D);
const B = {};
for (const r of E.baseline_text_references) {
  const t = execFileSync("git", ["show", r.commit + ":" + r.path], { encoding: "utf8", maxBuffer: 8 * 1024 * 1024 });
  const p = H(t);
  if (p.bytes !== r.bytes || p.git_blob !== r.git_blob || p.sha256 !== r.sha256) throw Error("Baseline input mismatch: " + r.path);
  B[r.relative_path] = t;
}
const programNames = ["build_routing.js", "check_routing.js", "assemble_routing.js", "streaming_digests.js", "hash_text.js", "reproduce.mjs", "INPUTS.json"];
const S = Object.fromEntries(programNames.map(n => ["routing_revision/" + n, read(n)]));
const assemble = Function(read("build_routing.js") + "\n" + read("check_routing.js") + "\n" + read("assemble_routing.js") + "\nreturn assembleRouting;")();
const result = assemble(B, E, H, S);
const publication = JSON.parse(read("../SOURCE_PUBLICATION.json"));
const core = publication.actual_core;
for (const [n, expected] of Object.entries(result.files)) {
  const actual = core
    ? execFileSync("git", ["show", core + ":" + E.prefix + "/" + n], { encoding: "utf8", maxBuffer: 8 * 1024 * 1024 })
    : read("../" + n);
  if (actual !== expected) throw Error("Generated core output mismatch: " + n);
}
console.log(JSON.stringify({ ...result.checks, generated_core_files_exact: Object.keys(result.files).length, baseline_input_files_exact: Object.keys(B).length, actual_core: core || null }, null, 2));
