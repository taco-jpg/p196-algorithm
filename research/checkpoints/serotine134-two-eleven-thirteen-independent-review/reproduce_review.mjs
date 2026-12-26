import { readFileSync } from "node:fs";
const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
const json = name => JSON.parse(read(name));
const D = Function(read("DIGESTS.js")+";return makeStreamingDigests();")();
const H = Function("D",read("HASH_TEXT.js")+";return hashText;")(D);
const P = Function(read("LEAN_TEXT.js")+";return {declarations,explicitArguments,auditExamples};")();
const run = Function(read("verify_source_review.js")+";return reviewSource;")();
const check = Function(read("verify_report_contract.js")+";return checkReport;")();
const I = json("REVIEW_INPUTS.json"), R = json("COMBINED_REVIEW.json");
const S = run(I,H,P), C = check(R,I,S,H,P);
const equal = (x,y) => JSON.stringify(x)===JSON.stringify(y);
if (S.failed || C.failed || !equal(S,json("STATIC_CHECKS.json")) || !equal(C,json("REPORT_CONTRACT_CHECKS.json")) || !equal(R.report_contract_checks,C.checks)) throw new Error("Static source/report reproduction mismatch");
const manifest = json("INPUT_MANIFEST.json");
for (const f of manifest.files) { const got=H(read(f.path)); if (got.bytes!==f.bytes || got.sha256!==f.sha256 || got.git_blob!==f.git_blob) throw new Error("File identity mismatch: "+f.path); }
console.log(JSON.stringify({static_passed:S.passed,report_contract_passed:C.passed,failed:0,exact_reproduction:true,native_acceptance:false,lean_parse_verified:false}));
