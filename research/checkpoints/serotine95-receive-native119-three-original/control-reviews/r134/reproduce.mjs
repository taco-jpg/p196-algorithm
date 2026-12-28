import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
const read = n => readFileSync(n, "utf8");
const inputs = JSON.parse(read("INPUTS.json"));
const D = Function(read("streaming_digests.js") + ";return makeStreamingDigests;")()();
const H = Function("D", read("hash_text.js") + ";return hashText;")(D);
const bodies = {};
for (const r of inputs.references) {
 const body = execFileSync("git", ["show", r.commit + ":" + r.path], { encoding: "utf8", maxBuffer: 16777216 });
 const pin = H(body);
 if (pin.bytes !== r.bytes || pin.sha256 !== r.sha256 || pin.git_blob !== r.git_blob) throw Error("Whole reference mismatch: " + r.id);
 bodies[r.id] = body;
}
const checks = Function(read("check_review.js") + ";return checkReview;")()(inputs, bodies, H);
const expected = JSON.parse(read("CHECKS.json"));
if (JSON.stringify(checks) !== JSON.stringify(expected)) throw Error("Current independent check result mismatch");
const report = JSON.parse(read("CONTROL_REVIEW.json"));
if (checks.checks_failed !== 0 || report.checks_passed !== checks.checks_passed || report.source_commit !== inputs.source_core) throw Error("Current control report mismatch");
for (const [field,name] of [["receiver_sha256","receive_originals.py"],["validator_sha256","validate_originals.py"],["workflow_sha256","workflow_candidate.yml.txt"],["prepared_plan_sha256","RECEIVE_PLAN.json"]]) {
 if (report[field] !== H(bodies["current:"+name]).sha256) throw Error("Report executable pin mismatch");
}
console.log(JSON.stringify({checks_passed:checks.checks_passed,checks_failed:checks.checks_failed,reference_count:inputs.references.length,reference_bytes:inputs.references.reduce((n,r)=>n+r.bytes,0),source_commit:report.source_commit,original_requests:0,opaque_reads:0,native_processes:0}));
