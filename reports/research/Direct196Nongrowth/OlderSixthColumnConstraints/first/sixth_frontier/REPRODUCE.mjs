import fs from "node:fs";
import path from "node:path";
const root = path.resolve(process.argv[2] || ".");
const read = name => fs.readFileSync(path.join(root, name), "utf8");
const input = JSON.parse(read("INPUTS.json"));
const HASH = new Function(read("BYTE_HASH.js") +
  ";return{utf8,sha256,gitBlob}")();
for (const [file, body] of [
  ["FirstOlderForkSixthColumn.lean.txt", input.source],
  ["ImportedAudit.lean.txt", input.audit],
  ["ENDPOINTS.json", JSON.stringify(input.metadata, null, 2) + "\n"],
  ["ARGUMENT.md", input.note]
]) {
  if (read(file) !== body) throw Error("file/input mismatch: " + file);
}
const result = new Function("INPUT", "HASH", read("AUTHOR_DATA.js"))(input, HASH);
const actual = JSON.stringify(result, null, 2) + "\n";
if (actual !== read("AUTHOR_DATA_REPORT.json")) throw Error("report replay mismatch");
process.stdout.write(actual);
