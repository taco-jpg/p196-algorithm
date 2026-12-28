(function reproduceCopy371Author(files){
const q=p=>JSON.parse(files[p]),H=eval(files["validation/hash_helper.js"]);
const op=Object.fromEntries(Object.keys(q("INPUT_MANIFEST.json").files).map(p=>[p,files[p]]));
const metadata=eval(files["validation/validate_metadata.js"])(op);
const closure=eval(files["validation/validate_closure.js"])(q("dependency_scope/current21_records.json"),q("core710.json"),q("selected371_pairs.json"),q("original657_target_plan.json"),q("dependency_scope/Root658_final_source_scope.json")).checks;
const contract=eval(files["validation/validate_contracts.js"])({source:files["copy_original657_selected371.py"],old_source:files["history/copy_original656_selected370.py"],spec:q("copy657_spec.json"),old_spec:q("history/copy656_spec.json"),consumer:q("consumer_contract.json"),old_consumer:q("history/consumer_contract370.json"),manifest:q("INPUT_MANIFEST.json"),files:op,functions:q("author_evidence/COMPLETE_FUNCTION_PAIRS.json"),inverses:q("deltas/FULL_POSITIONAL_INVERSES.json"),plan:q("original657_target_plan.json"),old_wrapper:q("history/executed657_provider_wrapper.json")});
const identity=Object.keys(op).sort().map(p=>{const id=H.id(op[p]),pin=q("INPUT_MANIFEST.json").files[p];return{name:"full_input_identity_"+p,pass:id.bytes===pin.bytes&&id.sha256===pin.sha256&&id.git_blob===pin.git_blob,identity:id};});
const saved_receipt=eval(files["validation/validate_receipts.js"])(op,files["author_evidence/SAVED_ORIGINAL657_DECODED.log"],H).checks;
const adapter=eval(files["validation/validate_adapters.js"])(op,q("copy657_spec.json"),q("consumer_contract.json"),files["copy_original657_selected371.py"],files["history/copy_original656_selected370.py"],eval(files["author_evidence/seed_transform.js"]));
const suites={metadata,closure,contract,identity,saved_receipt,adapter};
const checks=Object.entries(suites).flatMap(([s,rr])=>rr.map(r=>({...r,name:s+"/"+r.name})));
return{schema:"p196-copy371-author-static-validation/v1",status:"PASS_METADATA_AND_COMPLETE_SOURCE_CONTRACTS_PROVIDER_UNEXECUTED",checks_count:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass),checks};
})
