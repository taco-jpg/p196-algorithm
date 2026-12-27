"use strict";
// Metadata-only adapter. Reads preserved text; never fetches or decodes objects.
const fs = require("fs");
const crypto = require("crypto");
const vm = require("vm");
const root = "/workspace/scratch/d13-packet-c0-first17-source02-original";
const basisPath = "/workspace/scratch/d13-packet-c0-first17-native/native/CONTEXT367_MIXED.json";
const prefix = "packet_f17s02:";
const read = name => fs.readFileSync(root + "/" + name, "utf8");
const parse = name => JSON.parse(read(name));
const pin = bytes => ({
  blob: crypto.createHash("sha1").update(Buffer.from("blob " + bytes.length + "\0")).update(bytes).digest("hex"),
  sha256: crypto.createHash("sha256").update(bytes).digest("hex"),
  bytes: bytes.length
});
const values = new Map();
const set = (k, v) => values.set(prefix + k, v);
const rows = parse("ORIGINAL_TREE_ROWS.json");
const identities = parse("METADATA_RAW_IDENTITIES.json");
for (const row of rows) {
  if (row.relative.endsWith(".olean.gz.b64")) continue;
  const bytes = fs.readFileSync(root + "/raw/" + row.blob + ".txt");
  const identity = pin(bytes);
  if (identity.blob !== row.blob || identity.bytes !== row.bytes ||
      identity.sha256 !== identities[row.relative].sha256) throw Error("Raw identity: " + row.relative);
  const text = bytes.toString("utf8");
  let value;
  try { value = JSON.parse(text); } catch { value = text; }
  set("META:" + row.blob, value);
  set("META:" + row.blob + "_text", text);
  set("META:" + row.blob + "_identity", identity);
}
const plan = parse("INTAKE_PLAN01.json");
const basisBytes = fs.readFileSync(basisPath);
const basisIdentity = pin(basisBytes);
for (const key of ["blob", "sha256", "bytes"]) {
  if (basisIdentity[key] !== plan.prior_context[key]) throw Error("Basis identity: " + key);
}
set("PLAN", plan);
set("BASIS", JSON.parse(basisBytes.toString("utf8")));
set("BASIS_identity", basisIdentity);
set("CALLER", parse("receipt/source_pins.json"));
set("CALLER_identity", identities["source_pins.json"]);
set("ORIGINAL_TREE_ROWS", rows);
const terminal = parse("TERMINAL_METADATA.json");
set("RUN_META", terminal.run);
set("JOBS_META", terminal.jobs);
set("RECEIPT_COMMIT", parse("RECEIPT_COMMIT.json"));
set("RECEIPT", "526b5428b2a7d78a02a973f7d582ebda72673b04");
const source = fs.readFileSync(root + "/METADATA_VALIDATOR.js");
const sourceIdentity = pin(source);
if (sourceIdentity.blob !== "84d934a0fd3ccd02eb594d53fe7d30b4a36a3dc6" ||
    sourceIdentity.sha256 !== "6c803a339a972279bd72f015545615ed45e785e465d432444bd2c237246a7485" ||
    sourceIdentity.bytes !== 11376) throw Error("Validator source identity");
const context = {};
vm.runInNewContext(source.toString("utf8"), context);
try {
  const result = context.validateFirst17Source02Original(k => values.get(k), prefix);
  result.metadata_only_driver = pin(fs.readFileSync(__filename));
  result.validator = sourceIdentity;
  result.original_carrier_requests_by_validation = 0;
  result.original_decode_invocations_by_validation = 0;
  const text = JSON.stringify(result, null, 2) + "\n";
  const output = root + "/METADATA_VALIDATION.json";
  if (fs.existsSync(output) && fs.readFileSync(output, "utf8") !== text) throw Error("Immutable validation output differs");
  fs.writeFileSync(output, text);
  console.log(JSON.stringify({status:result.status,checks:result.check_count,accepted:result.accepted_targets,audits:result.accepted_endpoint_audits,failed:result.failed_target,blocked:result.blocked_targets.length,pin:pin(Buffer.from(text))}));
} catch (error) {
  const text = JSON.stringify({status:"FAILED_METADATA_CHECK_NO_OBJECT_ACQUISITION",error:String(error),checks:error.checks||[]},null,2)+"\n";
  const output = root + "/METADATA_VALIDATION_REJECTED01.json";
  if (fs.existsSync(output)) throw error;
  fs.writeFileSync(output,text);
  console.log(text);
  process.exitCode=1;
}
