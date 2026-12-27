import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(here,n),"utf8");
const factory=new Function(read("evidence_utilities.js")+"\n"+read("review_refinement.js")+
";const U=makeEvidenceUtilities();return {check:x=>reviewRefinement(x,U),hash:t=>{const b=U.utf8encode(t);return {bytes:b.length,sha256:U.sha256(b),git_blob:defsGitBlob(b,U)};}};");
const impl=factory(),same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));
const whole=manifest.parts.map(p=>{const s=read(p.path);if(!same(impl.hash(s),p))throw Error("Part mismatch "+p.path);return s;}).join("");
if(!same(impl.hash(whole),manifest.whole))throw Error("Whole input mismatch");
const result=impl.check(JSON.parse(whole)),saved=JSON.parse(read("CHECKS.json")),report=JSON.parse(read("COMBINED_REVIEW.json"));
if(JSON.stringify(result)!==JSON.stringify(saved)||result.failed!==0||report.checks_passed!==result.passed)throw Error("Review reproduction mismatch");
process.stdout.write(JSON.stringify({status:"SOURCE_API_REVIEW_REPRODUCED",independent_checks:result.passed,failures:result.failed,native_executed:false})+"\n");
