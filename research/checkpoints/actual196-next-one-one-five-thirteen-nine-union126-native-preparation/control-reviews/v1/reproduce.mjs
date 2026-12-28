export function reproduce(files){
 function execute(text){const module={exports:{}};new Function("module",text)(module);return module.exports;}
 const H=execute(files["hash_runtime.cjs"]).H,manifest=JSON.parse(files["INPUTS.json"]),metadataText=files["ACTUAL_METADATA.json"],metadata=JSON.parse(metadataText);
 const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 if(!same(H(metadataText),manifest.actual_metadata))throw Error("Actual metadata pin mismatch");
 const bodies={};let references=0;
 for(const ref of manifest.references){const text=files.resolved[ref.id];if(typeof text!=="string"||!same(H(text),ref))throw Error("Incomplete ordinary reference "+ref.id);bodies[ref.id]={ref:ref.ref,path:ref.path,content:text,hash:{bytes:ref.bytes,sha256:ref.sha256,git_blob:ref.git_blob},complete:true};references++;}
 const input={core:manifest.core,binding:manifest.binding,data:manifest.data,baseline_commit:manifest.baseline_commit,prefix:manifest.prefix,authorFinal:manifest.authorFinal,metadata:metadata.metadata,originProofs:metadata.originProofs,coreFinalDiff:metadata.coreFinalDiff};
 for(const group of ["current","baseline","bound","authorReads"])input[group]=Object.fromEntries(Object.entries(manifest.locations[group]).map(([k,id])=>[k,bodies[id]]));
 input.descriptor=bodies[manifest.locations.descriptor];input.baselineControl=bodies[manifest.locations.baselineControl];
 const source=execute(files["check_current.cjs"]).run(input,H),report=JSON.parse(files["CONTROL_REVIEW.json"]),contract=JSON.parse(input.bound["CONTROL_REVIEW_CONTRACT.json"].content),rc=execute(files["check_report.cjs"]).run(report,contract,input);
 if(source.checks_failed||rc.checks_failed)throw Error("Current review reproduction failed");
 if(JSON.stringify(source)!==JSON.stringify(JSON.parse(files["CHECKS.json"])))throw Error("Saved current check record mismatch");
 return {schema:"p196-task42-v1-returned-review-reproduction-v1",current_checks:source.checks_passed,report_contract_checks:rc.checks_passed,whole_ordinary_reference_checks:references,metadata_pin_checks:1,checks_passed:source.checks_passed+rc.checks_passed+references+1,checks_failed:0,reference_bytes:manifest.whole_ordinary_bytes,original_requests:0,opaque_body_reads:0,native_processes:0,prior_suite_executions:0};
}
// CLI_ONLY
if(import.meta.url===`file://${process.argv[1]}`){
 const {readFileSync}=await import("node:fs");const {join}=await import("node:path");
 const directory=process.argv[2];if(!directory)throw Error("Supply a directory containing the review files and complete ordinary input-NNN.txt texts.");
 const names=["INPUTS.json","ACTUAL_METADATA.json","hash_runtime.cjs","check_current.cjs","check_report.cjs","CONTROL_REVIEW.json","CHECKS.json"],files=Object.fromEntries(names.map(n=>[n,readFileSync(join(directory,n),"utf8")]));
 const manifest=JSON.parse(files["INPUTS.json"]);files.resolved=Object.fromEntries(manifest.references.map(r=>[r.id,readFileSync(join(directory,r.id+".txt"),"utf8")]));
 process.stdout.write(JSON.stringify(reproduce(files),null,2)+"\n");
}
