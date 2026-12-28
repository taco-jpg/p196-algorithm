const {H}=require('./hash_runtime.js');
const {checkProjectRetry}=require('./check_source.js');
function runReturned(manifest,files,expected,expectedData,expectedStatus){
 if(manifest.source_commit!=="100db472c581e41edc1a23532cfb64fbcde7970c")throw Error("Wrong actual source");
 if(Object.keys(files).length!==manifest.reference_count)throw Error("Unexpected complete input count");
 let bytes=0,verified=0;
 for(const[k,p]of Object.entries(manifest.references)){
  if(typeof files[k]!=="string")throw Error("Missing "+k);
  const h=H(files[k]);if(h.bytes!==p.bytes||h.sha256!==p.sha256||h.git_blob!==p.git_blob)throw Error("Whole reference "+k);
  bytes+=h.bytes;verified++;
 }
 if(bytes!==manifest.complete_utf8_input_bytes)throw Error("Input byte count");
 const r=checkProjectRetry(files),data=r.data_ledger,status=r.status_ledger;
 delete r.data_ledger;delete r.status_ledger;
 if(r.checks_failed!==0||JSON.stringify(r)!==JSON.stringify(expected))throw Error("Returned check mismatch");
 if(JSON.stringify(data)!==JSON.stringify(expectedData)||JSON.stringify(status)!==JSON.stringify(expectedStatus))throw Error("Returned interface ledger mismatch");
 return{status:"AUTHOR_SOURCE_DATA_PASS_NATIVE_PENDING",author_checks:r.checks_passed,whole_reference_checks:verified,contract_checks:4,checks_passed:r.checks_passed+verified+4,checks_failed:0,original_requests:0,native_processes:0};
}
module.exports={runReturned};
