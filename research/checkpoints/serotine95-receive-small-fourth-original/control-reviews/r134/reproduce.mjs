import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
const directory=process.argv[2]||".",own=n=>readFileSync(directory+"/"+n,"utf8");
const I=JSON.parse(own("INPUTS.json")),E=JSON.parse(own("CHECKS.json"));
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",own("hash_text.js")+";return hashText;")(D),B={};
for(const [name,r]of Object.entries(I.references)){
 B[name]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});
 const p=H(B[name]);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("input "+name);
}
const C=Function(own("check_review.js")+";return checkSmallFourthReceiver;")()(I,B,H);
if(JSON.stringify(C)!==JSON.stringify(E)||C.checks_failed)throw Error("review differs");
const R=JSON.parse(own("CONTROL_REVIEW.json"));
if(R.source_commit!==I.source_commit||R.status!=="PASS"||R.checks_passed!==C.checks_passed||R.checks_failed!==0)throw Error("report binding");
for(const [n,k]of [["receive_originals.py","receiver_sha256"],["validate_originals.py","validator_sha256"],["workflow_candidate.yml.txt","workflow_sha256"],["RECEIVE_PLAN.json","prepared_plan_sha256"]])if(H(B[n]).sha256!==R[k])throw Error("report pin");
console.log(JSON.stringify({checks_passed:C.checks_passed,checks_failed:C.checks_failed,whole_references:Object.keys(B).length,report_bindings:"PASS",receiver_executed:false}));
