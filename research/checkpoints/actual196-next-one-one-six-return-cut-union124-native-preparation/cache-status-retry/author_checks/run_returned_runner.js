const {H}=require("./hash_runtime.js");
const {checkCacheRetry,buildLedger}=require("./check_source.js");
function runReturned(files,manifest,expected,expectedLedger){
 const keys=Object.keys(manifest.references);
 if(keys.length!==manifest.reference_count||JSON.stringify(Object.keys(files).sort())!==JSON.stringify(keys.slice().sort()))throw Error("Exact input set");
 for(const key of keys){const p=H(files[key]),r=manifest.references[key];if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("Whole input pin "+key);}
 const result=checkCacheRetry(files),ledger=buildLedger(files);
 if(JSON.stringify(result)!==JSON.stringify(expected)||result.checks_failed!==0)throw Error("Returned checker mismatch");
 if(JSON.stringify(ledger)!==JSON.stringify(expectedLedger))throw Error("Returned guard ledger mismatch");
 return {schema:"p196-native123-cache-status-returned-author-reproduction-v1",status:"PASS",source_checks_passed:result.checks_passed,whole_reference_checks:keys.length,manifest_result_ledger_checks:4,checks_passed:result.checks_passed+keys.length+4,checks_failed:0,complete_input_bytes:manifest.complete_utf8_input_bytes,original_requests:0,opaque_body_reads:0,native_processes:0,accepted_replays:0,ref_mutations:0};
}
module.exports={runReturned};
