export async function reproduce(readLocal,readReference){
 const manifest=JSON.parse(await readLocal("INPUTS.json")),hm={exports:{}};
 new Function("module",await readLocal("hash_runtime.cjs"))(hm);const H=hm.exports.H;
 const metadataRaw=await readLocal(manifest.actual_git_metadata.path),metadataHash=H(metadataRaw);
 for(const k of ["bytes","sha256","git_blob"])if(metadataHash[k]!==manifest.actual_git_metadata[k])throw Error("Actual metadata pin");
 const references=[],memo=new Map();
 for(const r of manifest.references){const key=r.ref+":"+r.path;let content=memo.get(key);if(content===undefined){content=await readReference(r);memo.set(key,content);}const hash=H(content);for(const k of ["bytes","sha256","git_blob"])if(hash[k]!==r[k])throw Error("Ordinary input pin "+r.key);references.push({key:r.key,ref:r.ref,path:r.path,content,hash,complete:true});}
 if(references.length!==manifest.reference_count||references.reduce((n,r)=>n+r.hash.bytes,0)!==manifest.reference_bytes)throw Error("Complete ordinary counts");
 const input={schema:"p196-next-three-fourth-four-v1-operational-review-inputs-v1",source_commit:manifest.source_commit,binding_commit:manifest.binding_commit,prefix:manifest.prefix,baseline_commit:manifest.baseline_commit,baseline_prefix:manifest.baseline_prefix,references,git_evidence:JSON.parse(metadataRaw)};
 const cm={exports:{}};new Function("module",await readLocal("check_control.cjs"))(cm);
 const current=cm.exports.run(input,H),report=JSON.parse(await readLocal("CONTROL_REVIEW.json")),contract=cm.exports.checkReport(report,input,H,current);
 if(current.checks_failed||contract.checks_failed)throw Error(JSON.stringify({current,contract}));
 if(JSON.stringify(current)!==JSON.stringify(JSON.parse(await readLocal("CHECKS.json")))||JSON.stringify(contract)!==JSON.stringify(JSON.parse(await readLocal("REPORT_CONTRACT_CHECKS.json"))))throw Error("Returned results differ");
 return {schema:"p196-next-three-fourth-four-returned-independent-reproduction-v1",status:"PASS",current_checks_passed:current.checks_passed,report_contract_checks_passed:contract.checks_passed,checks_passed:current.checks_passed+contract.checks_passed,checks_failed:0,complete_reference_count:references.length,complete_reference_bytes:manifest.reference_bytes,unique_ordinary_addresses:memo.size,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,prior_suite_replays:0,native_processes:0,ref_mutations:0};
}
