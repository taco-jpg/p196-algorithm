const {H}=require("./hash_runtime.js");
const {checkTask32Repair}=require("./check_source.js");
function equalPin(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
function runTask32Reproduction(manifest,files){
 const extra=[],test=(id,p)=>extra.push({id,passed:!!p});let bytes=0;
 if(manifest.schema!=="p196-task32-measured-proof-complete-reference-inputs-v1"||Object.keys(manifest.references).length!==12)throw Error("Twelve exact complete references required");
 for(const[key,o]of Object.entries(manifest.references)){
  const diagnostic=key==="diagnostics/TASK32_DIAGNOSTICS.log"&&o.commit==="5c7810f318212de6b41be858fc4132f6d1aca79e"&&o.path==="research/checkpoints/serotine95-task16-binary-retry-native-result-52229843513/TASK32_DIAGNOSTICS.log"&&o.bytes===5427&&o.git_blob==="1b5e5c6358f777a4a706c37870731d82ad552043"&&o.sha256==="b2e75cce7bd9ec1f5977d7c88e86ef7d9d917530afdfaeaa009331109594490a";
  if(typeof files[key]!=="string"||!o.commit.match(/^[0-9a-f]{40}$/)||o.path.startsWith("/")||o.path.includes("\\")||o.path.split("/").includes("..")||/\.(olean|tar|gz|zip)$/i.test(o.path)||(/\.log$/i.test(o.path)&&!diagnostic)||/(^|\/)(ORIGINAL_JOB|ORIGINAL_LOG|ORIGINAL_RECEIVER_LOG|original_job_)/.test(o.path))throw Error("Forbidden or incomplete input "+key);
  const p=H(files[key]);bytes+=p.bytes;test("Complete immutable reference "+key,equalPin(p,o));
 }
 if(extra.some(x=>!x.passed))throw Error("Complete input pin mismatch");
 test("Complete twelve-reference byte total",manifest.reference_count===12&&bytes===93551&&bytes===manifest.complete_utf8_input_bytes);
 const source=checkTask32Repair({files,metadata:manifest.metadata});
 test("Exact fresh135 source checks",source.checks_passed===135&&source.checks_failed===0&&equalPin(H(JSON.stringify(source,null,2)+"\n"),manifest.expected_source_result_pin));
 const checks=[...source.checks,...extra],failures=checks.filter(x=>!x.passed);
 return{schema:"p196-task32-measured-proof-returned-author-v1",status:failures.length?"FAIL":"AUTHOR_PASS_CURRENT_GENUINE_AND_NATIVE_PENDING",checks_passed:checks.length-failures.length,checks_failed:failures.length,source_checks:135,complete_reference_checks:12,manifest_checks:2,checks,failures,
 historical_genuine:source.historical_genuine,boundary:manifest.boundary,native_acceptance:false,original196_status:"UNDECIDED"};
}
module.exports={runTask32Reproduction};
