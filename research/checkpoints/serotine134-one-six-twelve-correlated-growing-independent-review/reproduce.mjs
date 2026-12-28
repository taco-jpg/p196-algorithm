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
const C=Function(own("check_review.js")+";return checkFourthReview;")()(I,B,H);
if(JSON.stringify(C)!==JSON.stringify(E)||C.checks_failed)throw Error("review differs");
const R=JSON.parse(own("COMBINED_REVIEW.json")),A=JSON.parse(B.api);
for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])if(JSON.stringify(R[key])!==JSON.stringify(A[key]))throw Error("report map "+key);
if(R.reviewed_commit!==I.source_origin.commit||R.source_origin_commit!==I.source_origin.commit||R.audit_origin_commit!==I.audit_origin.commit||R.checks_passed!==C.checks_passed||R.checks_failed!==0||R.native_acceptance!==false)throw Error("report binding");
console.log(JSON.stringify({checks_passed:C.checks_passed,checks_failed:C.checks_failed,whole_references:Object.keys(B).length,full_types:2,report_maps:"PASS",native_acceptance:false}));
