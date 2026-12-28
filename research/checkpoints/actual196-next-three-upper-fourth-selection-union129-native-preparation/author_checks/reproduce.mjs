import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { createRequire } from "node:module";

const require = createRequire(import.meta.url);
const { H } = require("./hash_runtime.cjs");
const check = require("./check_source.cjs");
const here = path.dirname(fileURLToPath(import.meta.url));
const read = name => fs.readFileSync(path.join(here, name), "utf8");
const manifest = JSON.parse(read("INPUTS_MANIFEST.json"));
const equalPin = (actual, expected) => ["bytes", "sha256", "git_blob"].every(key => actual[key] === expected[key]);
const fragments = manifest.parts.map(part => {
  const text = read(part.path);
  if (!equalPin(H(text), part)) throw new Error("Input part pin mismatch: " + part.path);
  return text;
});
const completeText = fragments.join("");
if (!equalPin(H(completeText), manifest.whole)) throw new Error("Complete input pin mismatch");
const inputs = JSON.parse(completeText);
const result = check(inputs, H);
if (inputs.references.length !== manifest.reference_count || Object.keys(inputs.bodies).length !== manifest.unique_body_count)
  throw new Error("Complete input inventory mismatch");
console.log(JSON.stringify({
  schema: result.schema,
  source_commit: inputs.current.source_commit,
  binding_commit: inputs.current.binding_commit,
  input_parts: manifest.parts.length,
  complete_reference_count: inputs.references.length,
  complete_unique_body_count: Object.keys(inputs.bodies).length,
  checks_passed: result.checks_passed,
  checks_failed: result.checks_failed,
  candidate_program_invocations: 0,
  native_processes: 0,
  original_or_archive_acquisitions: 0,
  opaque_body_reads: 0
}, null, 2));
if (result.checks_failed !== 0) throw new Error("Current author reproduction failed");
export default result;
