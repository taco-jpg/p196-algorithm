import {readFile} from "node:fs/promises";
const read=path=>readFile(new URL(path,import.meta.url),"utf8");
const utility=await read("evidence_utilities.js");
const U=Function(utility+";return makeEvidenceUtilities();")();
const G=Function(utility+";return defsGitBlob;")();
const P=Function(await read("LEAN_TEXT.js")+";return {declarations,explicitArguments,auditExamples};")();
const pin=text=>{const b=U.utf8encode(text);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const assert=(ok,label)=>{if(!ok)throw Error(label);};
async function inputs(path){
 const m=JSON.parse(await read(path));let text="";
 for(const p of m.parts){const t=await read(p.path);assert(same(pin(t),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),"input part "+p.path);text+=t;}
 assert(same(pin(text),m.whole),"complete input "+path);
 return{value:JSON.parse(text),pin:m.whole,part_count:m.parts.length};
}
const initial=await inputs("REVIEW_INPUTS_MANIFEST.json");
const completed=await inputs("COMPLETION_INPUTS_MANIFEST.json");
const I=initial.value,C=completed.value,R=JSON.parse(await read("COMBINED_REVIEW.json"));
const S=Function(await read("review_source.js")+";return reviewThirteenSixteenNineThreePredecessor;")()(I,U,G,P);
assert(same(S,JSON.parse(await read("REVIEW_CHECKS.json")))&&S.checks_failed===0,"227 independent source checks");
const D=Function(await read("review_author_completion.js")+";return reviewRecoveredThreePredecessorCompletion;")()(C,I,U,G,P);
assert(same(D,JSON.parse(await read("AUTHOR_COMPLETION_REVIEW_CHECKS.json")))&&D.checks_failed===0,"262 fresh documentary checks");
const K=Function(await read("check_report.js")+";return checkThirteenSixteenNineThreePredecessorReport;")()(R,I,S,C,D);
assert(same(K,JSON.parse(await read("REPORT_CONTRACT_CHECKS.json")))&&K.checks_failed===0,"46 current report-contract checks");
const authorFiles={...I.author.documents,...C.files};
const author=Function(C.files["reproduce_author_packet.js"]+";return reproduceAuthorPacket;")()(path=>{
 if(typeof authorFiles[path]!=="string")throw Error("Missing complete author input "+path);
 return authorFiles[path];
});
assert(same(author,C.author_reproduction.result)&&author.checks_failed===0,"separate author287 reproduction");
const result={
 schema:"p196-three-predecessor-complete-independent-review-reproduction-v1",status:"PASS",
 independent_source:{passed:S.checks_passed,failed:S.checks_failed},
 independent_documentary:{passed:D.checks_passed,failed:D.checks_failed},
 report_contract:{passed:K.checks_passed,failed:K.checks_failed},
 separate_author:author,
 input_pin:initial.pin,completion_input_pin:completed.pin,
 source_origin:R.source_commit,author_final:C.final,
 lost_unpublished_results_counted:false,source_audit_unchanged:true,
 native_acceptance:false,operations:I.operations,original196_status:"UNDECIDED"
};
process.stdout.write(JSON.stringify(result,null,2)+"\n");
