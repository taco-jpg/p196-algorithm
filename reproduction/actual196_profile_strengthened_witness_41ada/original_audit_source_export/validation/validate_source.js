function validateQueryExportSource(input,H) {
  let checks=0;const need=(v,m)=>{checks++;if(!v)throw Error(m);};
  const eq=(a,b,m)=>need(JSON.stringify(a)===JSON.stringify(b),m);
  const script=input.script,decoder=input.decoder,workflow=input.workflow,plan=input.plan;
  function inverse(current,d,parent){
    need(H(current).sha256===d.sha256,"derivation output");
    for(const e of [...d.edits].reverse()){
      if("offset" in e){need(current.slice(e.offset,e.offset+e.after.length)===e.after,"exact offset after "+e.label);current=current.slice(0,e.offset)+e.before+current.slice(e.offset+e.after.length);}
      else {need(H(current).sha256===e.sha256,"global after "+e.label);current=current.split(e.after).join(e.before);need(H(current).sha256===e.parent_sha256,"global before "+e.label);}
    }
    need(current===parent&&H(parent).sha256===d.parent_sha256,"exact full inverse");
  }
  inverse(script,input.scriptDerivation,input.parentScript);
  inverse(decoder,input.decoderDerivation,input.parentDecoder);
  inverse(workflow,input.workflowDerivation,input.parentWorkflow);
  function block(s,name){const a=s.indexOf("def "+name+"(");need(a>=0,"helper exists "+name);const tail=s.slice(a+1),m=/\n(?:def |class |if __name__)/.exec(tail);return m?s.slice(a,a+1+m.index+1):s.slice(a);}
  for(const name of ["need","sha","strict_json","fields","safe_name","immutable","emit","export_bytes"])
    need(block(script,name)===block(input.parentScript,name),"unchanged helper "+name);
  need(block(script,"get_json")===block(input.parentScript,"get_json").replace("'p196-saved-diagnostic-readonly-export'","'p196-joint-original-audit-source-readonly-export'"),"only GET user-agent edit");
  need(block(script,"download_original_artifact")===block(input.parentCarrier,"download_carrier").replace("def download_carrier(path):","def download_original_artifact(path):"),"unchanged original downloader mechanism");
  eq([input.scriptDerivation.edits.length,input.workflowDerivation.edits.length,input.decoderDerivation.edits.length],[4,6,9],"exact edit counts");
  need(decoder.slice(0,decoder.indexOf("function decodeJointOriginalQueryExport"))===input.parentDecoder.slice(0,input.parentDecoder.indexOf("function decodeSavedZipExport")),"unchanged byte SHA256 helper");
  for(const name of ["encode","decode"]){const start="  function "+name+"(";const a=decoder.indexOf(start),b=input.parentDecoder.indexOf(start);need(a>=0&&b>=0,"base64 helper present");const find=s=>{const rest=s.slice(1),m=/\n  (?:function |const files)/.exec(rest);return m?s.slice(0,m.index+1):s;};need(find(decoder.slice(a))===find(input.parentDecoder.slice(b)),"unchanged canonical base64 "+name);}
  need(script.includes("saved.read(info)")&&script.split("saved.read(info)").length===2,"one selected member body read");
  need(script.split("zipfile.ZipFile(").length===2,"one original central-directory reader");
  need(script.split("download_original_artifact(archive)").length===2,"one original archive download invocation");
  need(script.includes("x.filename == QUERY_MEMBER")&&script.includes("len(chosen) == 1")&&script.includes("chosen[0].file_size <= QUERY_MAX_BYTES"),"exact single bounded selector");
  need(script.includes("QUERY_MAX_BYTES = 16384"),"16KiB original query ceiling");
  for(const forbidden of ["subprocess","os.system(","eval(","exec(","extractall(","extract(","method='POST'","method='PUT'","method='PATCH'","method='DELETE'"])
    need(!script.includes(forbidden),"no forbidden operation "+forbidden);
  const expectedMember="workspace/scratch/41adaf5a294f/profile_strengthened_witness/first_compile/official_gate/transport_kernel_verification/ProfileStrengthenedWitness/attempt_0001/AxiomAudit.lean";
  eq(plan.selected_member,expectedMember,"original recorded audit path");
  need(script.includes("QUERY_MEMBER = '"+expectedMember+"'"),"source exact original member");
  need(!input.previouslyEmittedPaths.includes("/"+expectedMember),"query was not previously emitted");
  eq([plan.original_run,plan.original_job,plan.original_artifact,plan.original_artifact_bytes],[51787225792,160100051574,17849616904,12547862],"original identity");
  eq(plan.original_artifact_sha256,"4dc8c00202b2e14e395678de298f8a8068cdef4d2e0033151eee75cd349c9736","original archive SHA");
  eq(plan.original_source,"f3f66717aae37141cee925df8de89749df0bca59","original source");
  eq(plan.original_file_count,866,"exact original upload count");
  eq([plan.original_archive_download_limit,plan.central_directory_read_limit,plan.selected_member_limit,plan.previously_emitted_body_reads,plan.proof_calls,plan.git_write_calls],[1,1,1,0,0,0],"bounded source actions");
  eq([plan.script_sha256,plan.workflow_sha256,plan.decoder_sha256],[H(script).sha256,H(workflow).sha256,H(decoder).sha256],"frozen source pins");
  eq(plan.selected_member_hash,null,"unread original query hash not fabricated");
  eq(plan.automatic_retry,false,"no automatic retry");
  need(script.includes("not out.exists() and not out.is_symlink()"),"fresh export directory");
  need(script.includes("sys.flags.optimize == 0")&&workflow.includes("python -B -E "),"nonoptimized Python");
  need(script.includes("len(matches) == 1 and matches[0]['id'] == current_run"),"first exact source run guard");
  need(script.includes("[p['sha'] for p in current['parents']] == [review['reviewed_commit']]"),"reviewed single-parent guard");
  need(script.indexOf("download_original_artifact(archive)")>script.indexOf("'Original artifact provenance'"),"download after actual provenance checks");
  need(script.includes("fields(review, {**identity, **pins, 'status': REVIEW_STATUS}")&&script.includes("'independent_review_sha256': sha(review_raw)"),"review and dispatch source guards");
  eq(plan.fixed_provider_GET_roles,["export_source_commit","export_source_runs","original_run","original_artifact"],"exact four metadata GET roles");
  for(const label of plan.fixed_provider_GET_roles)need(script.includes("('"+label+"',"),"fixed role "+label);
  need(workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes("contents: write"),"read-only workflow");
  need(workflow.includes("cancel-in-progress: false")&&workflow.includes("timeout-minutes: 15"),"bounded noncanceling execution");
  need(workflow.includes("compression-level: 0")&&workflow.includes("retention-days: 30"),"raw original archive retention");
  need(!workflow.includes("workflow_dispatch")&&!workflow.includes("schedule:"),"only owned push activation");
  need(decoder.includes("/^(?:\\uFEFF)?\\d{4}")&&decoder.includes("position>lastRole"),"one optional BOM and fixed order");
  need(decoder.includes("v.bytes<=16384")&&decoder.includes("Object.keys(files).length<=7"),"bounded decoder");
  for(const bad of ["eval(","fetch(","XMLHttpRequest","subprocess","require("])need(!decoder.includes(bad),"pure decoder "+bad);
  eq(input.run.id,plan.original_run,"retained original run");eq(input.run.head_sha,plan.original_source,"retained original source");eq(input.run.conclusion,"success","original success");
  eq(input.jobs.jobs.length,1,"one original job");eq(input.jobs.jobs[0].id,plan.original_job,"original job");
  eq(input.artifacts.artifacts.length,1,"one original successful artifact");
  const art=input.artifacts.artifacts[0];eq([art.id,art.size_in_bytes,art.digest],[plan.original_artifact,plan.original_artifact_bytes,"sha256:"+plan.original_artifact_sha256],"original artifact metadata");
  for(const [name,row] of Object.entries(input.files)){need(H(row.raw).sha256===row.sha256&&H(row.raw).bytes===row.bytes,"source bytes "+name);}
  return {schema:"p196-joint-original-audit-query-export-static-validation-v1",status:"PASS_SOURCE_AND_ORIGINAL_IDENTITY_ONLY",checks,script_edits:4,workflow_edits:6,decoder_edits:9,unchanged_source_helpers:8,unchanged_get_body_except_user_agent:true,unchanged_download_body_except_name:true,original_body_reads:0,archive_reads:0,decoder_runs:0,source_execution:0,proof_calls:0};
}