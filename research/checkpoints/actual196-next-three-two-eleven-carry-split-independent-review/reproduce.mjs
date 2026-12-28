export async function reproduce(readText) {
 const manifest=JSON.parse(await readText("INPUTS.json"));
 const refs=Object.fromEntries(manifest.references.map(r=>[r.name,r]));
 function moduleFrom(text){const m={exports:{}};new Function("module",text)(m);return m.exports;}
 const {H}=moduleFrom(await readText("hash_runtime.cjs"));
 let referenceChecks=0;
 for(const r of manifest.references){
  const h=H(r.content);if(r.complete!==true||!["bytes","sha256","git_blob"].every(k=>h[k]===r.hash[k]))throw new Error("Complete reference pin failure: "+r.name);
  referenceChecks++;
 }
 const author=JSON.parse(refs[manifest.author_api_reference].content);
 const input={current_source_commit:manifest.current_source_commit,modules:manifest.module_bindings.map(b=>({
  module:b.module,before:refs[b.before],after:refs[b.after],audit:refs[b.audit],
  current_audit:refs[b.current_audit],prior_genuine:refs[b.prior_genuine],
  author_binding:author.modules.find(x=>x.module===b.module)
 }))};
 const source=moduleFrom(await readText("check_source.cjs")).run(input,H);
 const binding=moduleFrom(await readText("check_bindings.cjs")).run(JSON.parse(refs[manifest.actual_binding_reference].content),input,source.outputs,JSON.parse(await readText("ACTUAL_GIT_METADATA.json")));
 const reports={};for(const b of manifest.module_bindings){const p=b.module.split(".").pop()+"/COMBINED_REVIEW.json";reports[p]=JSON.parse(await readText(p));}
 const contract=moduleFrom(await readText("check_reports.cjs")).run(reports,input,source.outputs,H);
 const {outputs,...sourceSummary}=source;
 for(const [file,result]of [["SOURCE_API_CHECKS.json",sourceSummary],["BINDING_CHECKS.json",binding],["REPORT_CONTRACT_CHECKS.json",contract]]){
  if(JSON.stringify(result)!==JSON.stringify(JSON.parse(await readText(file))))throw new Error("Saved result differs: "+file);
  if(result.failed!==0)throw new Error("Independent check failed: "+file);
 }
 return {status:"PASS",passed:source.passed+binding.passed+contract.passed+referenceChecks,failed:0,
  source_checks:source.passed,binding_checks:binding.passed,report_contract_checks:contract.passed,
  full_reference_checks:referenceChecks,native_execution:false,actual_original_parser_invocations:0};
}
