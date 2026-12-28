function reproduceTask47(packet) {
  const hashModule=Function("const module={exports:{}};"+packet.hashSource+";return module.exports;")();
  const H=hashModule.H,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
  const ck=(name,pass)=>{checks.push({name,pass:pass===true});if(pass!==true)throw Error(name);};
  const module=Function("const module={exports:{}};"+packet.checkerSource+";return module.exports;")();
  for(const r of packet.inputs.references)ck("whole supplied reference "+r.id,typeof packet.texts[r.id]==="string" && eq(H(packet.texts[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
  const result=module.checkTask47Review(packet.texts,packet.inputs,H);
  const contract=module.checkTask47Report(packet.report,result,packet.inputs,packet.texts,H);
  ck("whole independent source result reproduced",eq(result,packet.expectedResult));
  ck("whole strict report contract reproduced",eq(contract,packet.expectedContract));
  ck("all source and report checks pass",result.checks_failed===0 && contract.checks_failed===0);
  ck("exact current snapshot and author",packet.report.reviewed_commit===packet.inputs.reviewed_commit && packet.report.author_final===packet.inputs.author_final);
  ck("native remains pending",packet.report.native_acceptance===false && packet.report.status==="SOURCE_API_PASS_NATIVE_PENDING");
  return {schema:"p196-task47-returned-review-reproduction-v1",reviewed_commit:packet.inputs.reviewed_commit,
    source_checks_passed:result.checks_passed,report_contract_checks_passed:contract.checks_passed,
    complete_reference_checks:packet.inputs.references.length,reproduction_checks_passed:5,
    total_checks_passed:result.checks_passed+contract.checks_passed+checks.length,checks_failed:0,
    complete_reference_count:packet.inputs.reference_count,complete_reference_bytes:packet.inputs.complete_reference_bytes,
    returned_checks:checks,native_acceptance:false,scalar_census_executions:0,old_author_checker_executed:false,
    original_requests:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0};
}
if(typeof module!=="undefined")module.exports={reproduceTask47};
