export async function reproduce(readLocal,readReference) {
 const manifest=JSON.parse(await readLocal("INPUTS.json"));
 const hm={exports:{}};new Function("module",await readLocal("hash_runtime.cjs"))(hm);const H=hm.exports.H;
 const metaText=await readLocal(manifest.actual_git.path);
 for(const k of ["bytes","sha256","git_blob"])if(H(metaText)[k]!==manifest.actual_git[k])throw Error("Actual metadata pin");
 const references=[];
 for(const r of manifest.references){
  if(!/^[0-9a-f]{40}$/.test(r.ref)||/original_job_|\.(?:olean|log|zip|tar|gz)$/.test(r.path))throw Error("Nonordinary reference");
  const content=await readReference(r),hash=H(content);
  for(const k of ["bytes","sha256","git_blob"])if(hash[k]!==r[k])throw Error("Full reference pin "+r.key);
  references.push({key:r.key,ref:r.ref,path:r.path,content,hash,complete:true});
 }
 if(references.length!==manifest.reference_count||references.reduce((n,r)=>n+r.hash.bytes,0)!==manifest.reference_bytes)throw Error("Complete reference counts");
 const input={schema:"p196-reflected-carry-retry-independent-inputs-v1",source_commit:manifest.source_commit,binding_commit:manifest.binding_commit,baseline_commit:manifest.baseline_commit,prefix:manifest.prefix,author_final:manifest.author_final,references,actual_git:JSON.parse(metaText)};
 const cm={exports:{}};new Function("module",await readLocal("check_control.cjs"))(cm);
 const current=cm.exports.run(input,H),report=JSON.parse(await readLocal("CONTROL_REVIEW.json")),contract=cm.exports.checkReport(report,input,H,current);
 if(current.checks_failed||contract.checks_failed)throw Error(JSON.stringify({current,contract}));
 if(JSON.stringify(current)!==JSON.stringify(JSON.parse(await readLocal("CHECKS.json")))||JSON.stringify(contract)!==JSON.stringify(JSON.parse(await readLocal("REPORT_CONTRACT_CHECKS.json"))))throw Error("Returned current check differs");
 return {schema:"p196-reflected-carry-retry-returned-independent-reproduction-v1",status:"PASS",current_checks_passed:current.checks_passed,report_contract_checks_passed:contract.checks_passed,checks_passed:current.checks_passed+contract.checks_passed,checks_failed:0,reference_count:references.length,reference_bytes:manifest.reference_bytes,old_suites_replayed:0,native_processes:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0};
}
