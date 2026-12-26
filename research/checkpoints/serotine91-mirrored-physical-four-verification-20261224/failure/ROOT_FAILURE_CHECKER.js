function verifyPhysical4PreparationFailure(input) {
  const checks=[]; const check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
  const d=decodeOriginalMirroredPhysicalFour(input.raw_log), c=input.expected_control;
  const head="8544ecaa4ed544f06685dd38a61e143f915202a3", prefix="r91-mirrored-physical-four-prepare/packet/";
  const read=p=>JSON.parse(d.files[p].text), absent=p=>(d.statuses[p]?.status||d.statuses[p])==="ABSENT";
  check("original run/head/attempt",input.run.id===51956505636&&input.run.head_sha===head&&input.run.run_attempt===1);
  check("terminal failed original",input.run.status==="completed"&&input.run.conclusion==="failure");
  const job=input.jobs.find(j=>j.id===160639937086);check("exact failed original job",job&&job.status==="completed"&&job.conclusion==="failure");
  check("single original log and no archive request",input.intake.log_requests===1&&input.intake.archive_requests===0);
  check("raw log identity",sha256(utf8(input.raw_log))==="29a4691af157bfd2e0ef60fdcb962e87710970396033d8e47291e54b37227ebd");
  check("strict decoder285",d.checks===285);
  check("complete15 exact and62 absent",Object.keys(d.files).length===15&&Object.keys(d.statuses).length===62);
  check("all77 literal inventory statuses",d.footer.members.length===77&&new Set(d.footer.members.map(x=>x.path)).size===77);
  for(const [number,conclusion] of [[3,"failure"],[4,"skipped"],[5,"skipped"],[6,"success"],[7,"success"],[8,"success"]])
    check("provider step"+number+" "+conclusion,job.steps.find(s=>s.number===number)?.conclusion===conclusion);
  const prep=read("r91-mirrored-physical-four-prepare/preparation.json"),out=read("r91-mirrored-physical-four-job-outcomes.json");
  check("exact preparation failure",prep.status==="FAILED"&&prep.error==="ValueError('Exact prepared control differs')");
  check("preparation original identity",prep.source_commit===head&&prep.workflow_run==="51956505636");
  check("preparation no native",prep.native_processes===0&&prep.dependency_compilations===0&&prep.dependency_replays===0);
  check("seven approved old members copied",prep.copied_old_blobs.length===7);
  check("outcome original identity",out.source_commit===head&&out.workflow_run==="51956505636"&&out.workflow_attempt==="1");
  check("outcome prepare failure runtime/native skipped",out.outcomes.PREPARE_OUTCOME==="failure"&&out.outcomes.RUNTIME_OUTCOME==="skipped"&&out.outcomes.NATIVE_OUTCOME==="skipped");
  check("no acceptance or publishing by outcome recorder",out.canonical_acceptance_claimed===false&&out.publisher_executed===false&&out.native_processes_launched_by_this_recorder===0);
  for(const [path,f] of Object.entries(d.files)){
    check("actual bytes and SHA "+path,utf8(f.text).length===f.bytes&&sha256(utf8(f.text))===f.sha256);
    if(path.startsWith(prefix)){
      const rel=path.slice(prefix.length),e=c.files[rel];
      check("original prepared member equals expected pin "+rel,!!e&&e.bytes===f.bytes&&e.sha256===f.sha256);
    }
  }
  const contexts=read(prefix+"provenance/ACCEPTED_CONTEXT_VALIDATION.json"),copy=read(prefix+"provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json"),sources=read(prefix+"provenance/SOURCE_VALIDATION.json");
  check("original accepted context validation",contexts.status==="EXACT_ROOT_ACCEPTED_ORIGINAL_CONTEXTS_VALIDATED_NO_NATIVE"&&contexts.semantic_old_count===3);
  check("original accepted copy receipt",copy.status==="EXACT_3_ROOT_ACCEPTED_GIT_IMPORTS_COPIED_NO_NATIVE");
  check("all4 source/full8 audit authorities validated",sources.module_count===4&&sources.full_endpoint_count===8&&sources.independent_review_record_count===4);
  for(const [name,value]of [["contexts",contexts],["copy",copy],["sources",sources]])
    check("no native or old rebuilding "+name,value.native_processes===0&&value.dependency_compilations===0&&value.dependency_replays===0&&value.provider_proof_archives_downloaded===0);
  check("failed expected-control assertion did not install control",absent(prefix+"control.json"));
  for(let i=0;i<input.module_order.length;i++){
    const module=input.module_order[i],short=module.split(".").pop(),folder=String(i).padStart(2,"0")+"-"+short;
    check("no new object "+module,absent("r91-mirrored-physical-four-run/work/"+module.replaceAll(".","/")+".olean"));
    for(const stage of ["compile","replay","audit"])check("no "+stage+" receipt "+short,absent("r91-mirrored-physical-four-run/modules/"+folder+"/evidence/"+stage+".json"));
  }
  return {schema:1,status:"ORIGINAL_PREPARATION_FAILURE_PRESERVED_NO_NATIVE",original:{head,run:51956505636,job:160639937086,attempt:1},checks_count:checks.length,checks,all_checks_pass:true,decoder_checks:d.checks,exact_files:15,absent_files:62,original_log_requests:1,original_archive_requests:0,new_native_processes:0,new_acceptances:0,failed_stage:"prepare",actual_error:prep.error,actual_control_file:"ABSENT",reconstructed_control_qualification:"Any ordering model is a derived model, not original control bytes.",p196:"UNDECIDED"};
}