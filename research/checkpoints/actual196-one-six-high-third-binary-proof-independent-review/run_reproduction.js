const {H}=require("./hash_runtime.js");
const {checkTask16BinaryRepair}=require("./check_source.js");
const {checkReportContract}=require("./check_report_contract.js");
function stableReview(x){return Array.isArray(x)?x.map(stableReview):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stableReview(x[k])])):x;}
function runReviewReproducer(manifest,files,report){
 const checks=[],eq=(a,b)=>JSON.stringify(stableReview(a))===JSON.stringify(stableReview(b)),check=(id,passed)=>checks.push({id,passed:!!passed});
 if(manifest.schema!=="p196-one-six-high-third-binary-repair-review-inputs-v1"||manifest.reference_count!==16||Object.keys(manifest.references).length!==16)throw Error("Exact16 complete ordinary references required");
 for(const[key,origin]of Object.entries(manifest.references)){
  if(typeof files[key]!=="string")throw Error("Missing complete ordinary input "+key);
  if(!/^[0-9a-f]{40}$/.test(origin.commit)||origin.path.startsWith("/")||origin.path.includes("\\")||origin.path.split("/").includes("..")||/\.(olean|tar|gz|zip|log)$/i.test(origin.path)||/(^|\/)(ORIGINAL_JOB|ORIGINAL_LOG|ORIGINAL_RECEIVER_LOG)/.test(origin.path))throw Error("Forbidden input boundary "+key);
  check("Whole referenced ordinary text "+key,eq(H(files[key]),{bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob}));
 }
 if(checks.some(c=>!c.passed))throw Error("Whole input pin failure");
 const result=checkTask16BinaryRepair({files,metadata:manifest.metadata}),meta=manifest.metadata,receipt=JSON.parse(files["author/PUBLICATION_READBACK.json"]);
 check("Actual author final and sole core parent",meta.author_final.sha==="a81c2031210b0e9d4c37b6f81a189bfe072d9862"&&meta.author_final.tree.sha==="dd6404c5d5fda64d48793542df88290de06e4935"&&eq(meta.author_final.parents.map(p=>p.sha),["31142d47cb053264f0baf435107dcfe16ec932f3"]));
 check("Author final adds only exact receipt",meta.author_diff.length===1&&meta.author_diff[0].status==="added"&&meta.author_diff[0].git_blob===manifest.references["author/PUBLICATION_READBACK.json"].git_blob);
 check("Author receipt binds actual core",receipt.source_core.sha===meta.source_commit.sha&&receipt.source_core.tree.sha===meta.source_commit.tree.sha&&receipt.parent===meta.source_commit.parents[0].sha);
 check("Author returned47 separately attributed",receipt.returned_reproducer.status==="PASS"&&receipt.returned_reproducer.checks_passed===47&&receipt.returned_reproducer.checks_failed===0);
 check("Exactly ten current source readbacks",Object.keys(meta.source_readbacks).length===10&&receipt.whole_readbacks.length===10);
 for(const[name,pin]of Object.entries(meta.source_readbacks)){
  const row=receipt.whole_readbacks.find(r=>r.path.endsWith("/"+name));
  check("Actual complete source leaf "+name,eq(H(files["current/"+name]),pin)&&row?.whole_read===true&&eq(pin,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}));
 }
 const reportChecks=checkReportContract(report,files),merged=[...result.checks,...checks,...reportChecks],failed=merged.filter(c=>!c.passed);
 return{schema:"p196-one-six-high-third-binary-repair-returned-review-v1",status:failed.length?"FAIL":"PASS",checks_passed:merged.length-failed.length,checks_failed:failed.length,source_checks:result.checks_passed,complete_input_checks:manifest.reference_count,actual_origin_checks:checks.length-manifest.reference_count,report_contract_checks:reportChecks.length,checks:merged,failures:failed,operations:manifest.operations,native_acceptance:false,original196_status:"UNDECIDED"};
}
module.exports={runReviewReproducer};
