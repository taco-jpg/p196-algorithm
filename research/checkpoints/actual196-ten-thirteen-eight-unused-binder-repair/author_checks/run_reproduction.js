const {H}=require("./hash_runtime.js");
const {checkTask30Binder}=require("./check_source.js");
function equalPin(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
function runTask30Reproduction(manifest,files){
 const extra=[],test=(id,p)=>extra.push({id,passed:!!p});let bytes=0;
 if(manifest.schema!=="p196-task30-unused-binder-complete-reference-inputs-v1"||Object.keys(manifest.references).length!==14)throw Error("Fourteen exact complete references required");
 for(const[key,o]of Object.entries(manifest.references)){
  if(typeof files[key]!=="string"||!o.commit.match(/^[0-9a-f]{40}$/)||o.path.startsWith("/")||o.path.includes("\\")||o.path.split("/").includes("..")||/\.(olean|tar|gz|zip|log)$/i.test(o.path)||/(^|\/)(ORIGINAL_JOB|ORIGINAL_LOG|ORIGINAL_RECEIVER_LOG)/.test(o.path))throw Error("Forbidden or incomplete input "+key);
  const p=H(files[key]);bytes+=p.bytes;test("Complete immutable reference "+key,equalPin(p,o));
 }
 if(extra.some(x=>!x.passed))throw Error("Complete input pin mismatch");
 test("Complete fourteen-reference byte total",manifest.reference_count===14&&bytes===172948&&bytes===manifest.complete_utf8_input_bytes);
 const source=checkTask30Binder({files,metadata:manifest.metadata});
 test("Exact fresh141 source checks",source.checks_passed===141&&source.checks_failed===0&&equalPin(H(JSON.stringify(source,null,2)+"\n"),manifest.expected_source_result_pin));
 const checks=[...source.checks,...extra],failures=checks.filter(x=>!x.passed);
 return{schema:"p196-task30-unused-binder-returned-author-v1",status:failures.length?"FAIL":"AUTHOR_PASS_CURRENT_GENUINE_AND_NATIVE_PENDING",checks_passed:checks.length-failures.length,checks_failed:failures.length,source_checks:141,complete_reference_checks:14,manifest_checks:2,checks,failures,historical_genuine:source.historical_genuine,boundary:manifest.boundary,native_acceptance:false,original196_status:"UNDECIDED"};
}
module.exports={runTask30Reproduction};
