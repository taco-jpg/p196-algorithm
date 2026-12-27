import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(here,n),"utf8");
const evaluate=n=>new Function("return ("+read(n)+")")();
const H=evaluate("hash_factory.js")(read("streaming_digests.js"),read("hash_text.js"));
const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const locations=JSON.parse(read("INPUT_LOCATIONS.json")),F={};
for(const r of locations.references){
 if(r.commit!==locations.author_final||r.path!==locations.author_prefix+"/"+r.name||r.path.includes("..")||r.path.startsWith("/"))throw Error("Unexpected immutable input address");
 const s=fs.readFileSync(path.resolve(here,"../../..",r.path),"utf8");
 if(!samePin(H(s),r))throw Error("Complete author input pin mismatch "+r.path);
 if(Object.hasOwn(F,r.name))throw Error("Duplicate input name");
 F[r.name]=s;
}
const manifest=JSON.parse(F["AUTHOR_INPUTS_MANIFEST.json"]);
const whole=manifest.parts.map(p=>{const s=F[p.path];if(typeof s!=="string"||!samePin(H(s),p))throw Error("Missing input part");return s;}).join("");
if(!samePin(H(whole),manifest.whole)||!samePin(H(whole),locations.input_whole))throw Error("Complete serialized input mismatch");
const I=JSON.parse(whole),M=JSON.parse(read("REVIEW_METADATA.json"));
const C=evaluate("check_review.js")(I,F,M,H);
if(JSON.stringify(C)!==JSON.stringify(JSON.parse(read("INDEPENDENT_CHECKS.json")))||C.checks_failed!==0)throw Error("Independent current result mismatch");
const R=JSON.parse(read("COMBINED_REVIEW.json")),A=JSON.parse(F["API_BINDINGS.json"]);
const K=evaluate("check_contract.js")(R,C,A,I,M,H);
if(JSON.stringify(K)!==JSON.stringify(JSON.parse(read("CONTRACT_CHECKS.json")))||K.checks_failed!==0)throw Error("Current report contract mismatch");
const author=evaluate("run_author_mjs.js")(F,"reproduce.mjs");
if(JSON.stringify(author)!==JSON.stringify(JSON.parse(read("AUTHOR_REPRODUCTION.json"))))throw Error("Separate author reproduction mismatch");
process.stdout.write(JSON.stringify({status:"PASS",independent_checks:C.checks_passed,contract_checks:K.checks_passed,failed:C.checks_failed+K.checks_failed,author_checks_separate:author.result.checks_passed,input_files:Object.keys(F).length,input_pin:H(whole),source_pin:H(I.files.candidate_source.content),audit_pin:H(I.files.candidate_audit.content),qualification:"Read-only complete UTF-8 reconstruction and static checks. No local Node invocation is implied by the separate in-memory adapter; no Lean, numeric orbit evaluator, old proof, original terminal, opaque payload or ref action."})+"\n");
