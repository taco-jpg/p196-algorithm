import { readFileSync } from "node:fs";

const read = path => readFileSync(path, "utf8");
const { H } = new Function(read("hash_runtime.js") + ";return {H};")();
const manifest = JSON.parse(read("AUTHOR_INPUTS_MANIFEST.json"));
const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
const chunks = manifest.parts.map(part => {
  const text = read(part.path);
  if (!same(H(text), {bytes:part.bytes,sha256:part.sha256,git_blob:part.git_blob})) {
    throw new Error("Author input part mismatch: " + part.path);
  }
  return text;
});
const joined = chunks.join("");
if (!same(H(joined),manifest.whole)) throw new Error("Whole author input mismatch");
const I = JSON.parse(joined);
const { checkSource } = new Function(read("check_source.js") + ";return {checkSource};")();
if (read("sources/TwoFourteenFourteenSameHistoryClockFrontier.lean.txt") !== I.source) throw new Error("Current source differs from input");
if (read("sources/ImportedAudit.lean.txt") !== I.audit) throw new Error("Current audit differs from input");
if (!same(JSON.parse(read("API_BINDINGS.json")),I.api)) throw new Error("Current API binding differs from input");
const report = checkSource(I,H);
console.log(JSON.stringify({...report,reproduction:{input_parts:chunks.length,input:manifest.whole,whole_returned_runner:true,lean_processes:0}},null,2));
process.exitCode = report.checks_failed ? 1 : 0;
