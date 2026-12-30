function reviewRecovery60(input,P) {
  const rows=[];
  function check(id,ok,detail){rows.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
  function eq(id,a,b){check(id,P.equal(a,b));}
  function pin(id,raw,p){const got=P.textPin(raw);for(const k of ["git_blob","bytes","sha256"])eq(id+"."+k,got[k],p[k]);}
  const A=input.api.parsed,I=input.inverse.parsed,C=A.complete_controller.source,W=A.complete_workflow.source;
  for(const [k,a] of Object.entries(input.boundArtifacts)) {pin("artifact."+k,a.raw,a.identity);check("readback."+k,a.readback===true);}
  pin("api",input.api.raw,input.api.identity);pin("inverse",input.inverse.raw,input.inverse.identity);
  eq("inverse.pointer",A.whole_inverse_pin,input.inverse.identity);
  eq("controller.api_inverse",C,I.controller.successor_source);
  eq("workflow.api_inverse",W,I.workflow.successor_source);
  eq("controller.parent_fetched",I.controller.parent_source,input.parentController.raw);
  eq("workflow.parent_fetched",I.workflow.parent_source,input.parentWorkflow.raw);
  const allowedScript=[
    ["Original59","Original60"],["NATIVE59","NATIVE60"],["native59","native60"],["original59","original60"],
    ["52832473395","52850415918"],["163545394901","163606354547"],
    ["66f2aefce4885e0bd674a0f2b76a9b18b0fbd947","e22c7c7d3a259bc6d4c4abce3c01f8f06769abda"],
    ["18274729296","18283570121"],["26059654","30608067"],
    ["c6a98fdbccac1ffebc34acb5a0f21076d2336056a4a38bc61bde5dc58038bc6c","5ac2b652f4a34202085e54b1ff46eaa0a4a9406ebcab0e7e36f8455e510a5433"],
    ['"native_run_number": 59','"native_run_number": 60'],['run.get("run_number") == 59','run.get("run_number") == 60'],
    ["int(parts[1][7:]) < 74","int(parts[1][7:]) < 72"],["frozen74-subject","frozen72-subject"],
    ['PLAN_STATUS = "ROOT_FROZEN_NATIVE60_IMMUTABLE_EVIDENCE_RECOVERY"','PLAN_STATUS = "UNACTIVATED_NATIVE60_IMMUTABLE_EVIDENCE_RECOVERY"']
  ];
  for(const kind of ["controller","workflow"]){
    const n=I[kind];pin(kind+".parent",n.parent_source,n.parent);pin(kind+".successor",n.successor_source,n.successor);
    eq(kind+".operation_count",n.operations.length,kind==="controller"?30:8);
    let current=n.parent_source;
    for(let i=0;i<n.operations.length;i++){
      const o=n.operations[i],off=o.offset_utf16;
      eq(kind+".op."+i+".operation",o.operation,"replace_exact_text");
      eq(kind+".op."+i+".before",current.slice(off,off+o.before.length),o.before);
      eq(kind+".op."+i+".same_length",o.before.length,o.after.length);
      check(kind+".op."+i+".allowed",kind==="controller"?allowedScript.some(x=>x[0]===o.before&&x[1]===o.after):
        [["Original59","Original60"],["native59","native60"],["original59","original60"]].some(x=>x[0]===o.before&&x[1]===o.after));
      current=current.slice(0,off)+o.after+current.slice(off+o.before.length);
    }
    eq(kind+".whole_forward",current,n.successor_source);
    for(let i=n.operations.length-1;i>=0;i--){
      const o=n.operations[i],off=o.offset_utf16;
      eq(kind+".reverse."+i+".after",current.slice(off,off+o.after.length),o.after);
      current=current.slice(0,off)+o.before+current.slice(off+o.after.length);
    }
    eq(kind+".whole_inverse",current,n.parent_source);
  }
  function spans(s){const m=[...s.matchAll(/^def ([a-zA-Z_][a-zA-Z_0-9]*)\(/gm)];const end=s.indexOf('\nif __name__ == "__main__":');return m.map((x,i)=>({name:x[1],start:x.index,end:i+1<m.length?m[i+1].index:end}));}
  const ps=spans(I.controller.parent_source),ns=spans(C);
  eq("spans.count",ns.length,23);eq("spans.names",ns.map(x=>x.name),ps.map(x=>x.name));
  let unchanged=0;
  ns.forEach((s,i)=>{const t=I.function_table[i],p=ps[i],pr=I.controller.parent_source.slice(p.start,p.end),cr=C.slice(s.start,s.end);
    eq("span."+s.name+".name",s.name,t.name);
    eq("span."+s.name+".parent_offsets",[p.start,p.end],[t.parent_span.start_utf16,t.parent_span.end_utf16]);
    eq("span."+s.name+".successor_offsets",[s.start,s.end],[t.successor_span.start_utf16,t.successor_span.end_utf16]);
    pin("span."+s.name+".parent",pr,t.parent);pin("span."+s.name+".successor",cr,t.successor);
    eq("span."+s.name+".unchanged",pr===cr,t.literal_unchanged);if(pr===cr)unchanged++;
  });
  eq("spans.literal_unchanged",unchanged,16);eq("api.function_table",A.function_table,I.function_table);
  const pt=I.controller.parent_source.slice(I.controller.parent_source.indexOf('\nif __name__ == "__main__":')),ct=C.slice(C.indexOf('\nif __name__ == "__main__":'));
  eq("whole_failure_tail",ct,pt);pin("reported_entry_suffix",C.slice(C.length-I.unchanged_entry_tail.successor.bytes),I.unchanged_entry_tail.successor);
  pin("reported_parent_entry_suffix",I.controller.parent_source.slice(I.controller.parent_source.length-I.unchanged_entry_tail.parent.bytes),I.unchanged_entry_tail.parent);
  const fr=A.interface.root_freeze.allowed_controller_changes;
  eq("freeze.only_one",fr.length,1);const f=fr[0];
  eq("freeze.occurrence",C.split(f.before).length-1,1);
  const frozen=C.replace(f.before,f.after);
  pin("freeze.prediction",frozen,A.interface.root_freeze.predicted_frozen_controller);
  eq("freeze.inverse",frozen.replace(f.after,f.before),C);
  eq("freeze.not_author_published",A.interface.root_freeze.predicted_controller_published_by_author,false);
  eq("parent.closed_peer_prediction",input.parentPeer.parsed.root_freeze_only.predicted_frozen_controller,input.parentController.identity);


  const cfg=A.config,F=A.interface,T=A.activation_template,O=cfg.original;
  for(const k of ["config","interface","activation_template"])pin("embedded."+k,JSON.stringify(A[k],null,2)+"\n",A[k+"_pin"]);
  eq("config.script",cfg.script_pin,A.complete_controller.pin);eq("config.workflow",cfg.workflow_pin,A.complete_workflow.pin);
  eq("interface.controller",F.author_controller,A.complete_controller.pin);eq("interface.workflow",F.workflow,A.complete_workflow.pin);
  eq("interface.original",F.original,O);eq("template.original",T.original,O);eq("required_activation.original",F.required_activation.original,O);
  eq("config.original_selection",cfg.cohort.selection,input.selection.identity);
  eq("interface.original_selection",F.original_cohort.selection,input.selection.identity);
  eq("selection.count",input.selection.parsed.subjects.length,72);
  eq("selection.audit_count",input.selection.parsed.subjects.reduce((s,x)=>s+x.audits.length,0),449);
  input.selection.parsed.subjects.forEach((s,i)=>eq("selection.index."+i,s.index,i));
  eq("interface.subjects",F.original_cohort.subjects,72);eq("interface.audits",F.original_cohort.ordered_audits,449);
  const consts=[["REPO",cfg.repository],["BRANCH",cfg.original_branch],["RECOVERY_BRANCH",cfg.recovery_branch],["NATIVE_RUN",O.native_run_id],["NATIVE_JOB",O.native_job_id],["NATIVE_HEAD",O.native_head],["NATIVE_WORKFLOW_ID",O.native_workflow_id],["NATIVE_WORKFLOW_PATH",O.native_workflow_path],["NATIVE_ATTEMPT",O.native_attempt],["NATIVE_RUN_CONCLUSION",O.native_run_conclusion],["NATIVE_JOB_CONCLUSION",O.native_job_conclusion],["ARTIFACT_ID",O.artifact_id],["ARTIFACT_NAME",O.artifact_name],["ARTIFACT_BYTES",O.artifact_bytes],["ARTIFACT_SHA256",O.artifact_sha256]];
  for(const [k,v] of consts)check("constant."+k,C.includes(k+" = "+JSON.stringify(v)+"\n"));
  for(const [name,k] of [["run","run"],["artifacts","artifacts"],["log_failure_and_capture_qualification","log"]]){
    const src=input[k];eq("metadata."+name+".value",A.original_metadata[name].value,src.parsed);
    eq("metadata."+name+".pin",A.original_metadata[name].pin,src.identity);
  }
  const R=input.run.parsed,art=input.artifacts.parsed.artifacts[0],L=input.log.parsed;
  for(const [k,v] of Object.entries({id:O.native_run_id,head_sha:O.native_head,head_branch:"main",run_number:60,run_attempt:1,status:"completed",conclusion:"failure",workflow_id:O.native_workflow_id,path:O.native_workflow_path,event:"push"}))eq("raw_run."+k,R[k],v);
  eq("raw_run.repository",R.repository.full_name,cfg.repository);eq("raw_run.head_repository",R.head_repository.full_name,cfg.repository);
  eq("artifact.count",input.artifacts.parsed.artifacts.length,1);
  for(const [k,v] of Object.entries({id:O.artifact_id,name:O.artifact_name,size_in_bytes:O.artifact_bytes,digest:"sha256:"+O.artifact_sha256,expired:false}))eq("raw_artifact."+k,art[k],v);
  for(const [k,v] of Object.entries({id:O.native_run_id,head_sha:O.native_head,head_branch:"main",repository_id:R.repository.id,head_repository_id:R.head_repository.id}))eq("raw_artifact.owner."+k,art.workflow_run[k],v);
  eq("log.run",L.original.run_id,O.native_run_id);eq("log.job",L.original.job_id,O.native_job_id);eq("log.no_retry",L.original.retry,false);
  eq("log.failed_transport",L.original.status,"FAILED_TRANSPORT_ZERO_BYTES");eq("log.error",L.original.error,"Transport closed");
  eq("metadata.run_reads",L.metadata_qualification.run_metadata_fetch_count,2);eq("metadata.artifact_reads",L.metadata_qualification.artifacts_metadata_fetch_count,2);
  eq("capture.disclosed",cfg.original_evidence.capture_qualification,L.metadata_qualification);
  eq("job.raw_absence_qualified",A.original_metadata.job_qualification.status,"ROOT_REPORTED_TERMINAL_JOB_NO_PARSED_RAW_JOB_RESPONSE_SUPPLIED_TO_AUTHOR");
  eq("job.identity",A.original_metadata.job_qualification.job_id,O.native_job_id);
  eq("template.disabled",T.status,"UNACTIVATED_TEMPLATE_ROOT_REVIEW_REQUIRED");eq("template.not_authorized",T.root_authorized_evidence_only,false);
  eq("template.no_blob_authorization",T.root_authorized_immutable_blobs,false);eq("template.no_parent",T.expected_stage_parent,null);
  eq("template.no_source_authorization",T.source_compilation_authorized,false);
  eq("publication.interface",cfg.publication,F.required_activation.publication);eq("publication.template",cfg.publication,T.publication);
  eq("publication.endpoint",cfg.publication.endpoint,"/repos/taco-jpg/p196-algorithm/git/blobs");
  for(const k of ["automatic_retry","git_ref_updates","issue_or_comment_writes","source_or_provider_execution"])eq("publication."+k,cfg.publication[k],false);
  eq("limits.shared",cfg.limits,F.unchanged_limits);
  for(const [k,v] of Object.entries({workflow_minutes:25,download_timeout_seconds:60,metadata_download_max_bytes:4194304,max_zip_entries:10000,max_member_bytes:134217728,max_uncompressed_bytes:1073741824,max_log_bytes:2750000,metadata_log_reserve_bytes:256000,max_selected_range_bytes:1000000,max_blob_bytes:67108864,max_blob_posts:1024,max_published_raw_bytes:268435456,minimum_post_interval_seconds:1}))eq("limits."+k,cfg.limits[k],v);


  const markers={
    disabled:'require(PLAN_STATUS == "ROOT_FROZEN_NATIVE60_IMMUTABLE_EVIDENCE_RECOVERY"',
    clean:'readonly_git(["status", "--porcelain"]) == ""',
    single_parent:'readonly_git(["show", "-s", "--format=%P", head]).split() == [parent]',
    activation_only:'== [ACTIVATION_PATH], "Only the dedicated recovery selector may change"',
    exact_original:'activation.get("original") == expected',
    script_hash:'check_pin((ROOT / SCRIPT_PATH).read_bytes(), activation["script_pin"]',
    workflow_hash:'check_pin((ROOT / EXPORT_WORKFLOW_PATH).read_bytes(), activation["workflow_pin"]',
    fixed_selector:'selector == {"kind": "publish_immutable"}',
    blob_auth:'activation.get("root_authorized_immutable_blobs") is True',
    run_endpoint:'"/actions/runs/" + str(NATIVE_RUN)',
    job_endpoint:'"/actions/jobs/" + str(NATIVE_JOB)',
    artifact_endpoint:'"/actions/artifacts/" + str(ARTIFACT_ID)',
    job_bind:'job.get("id") == NATIVE_JOB and job.get("run_id") == NATIVE_RUN',
    job_head:'job.get("head_sha") == NATIVE_HEAD and job.get("status") == "completed"',
    job_name:'job.get("conclusion") == NATIVE_JOB_CONCLUSION and job.get("name") == "originals"',
    artifact_digest:'artifact.get("digest") == "sha256:" + ARTIFACT_SHA256',
    no_expired:'artifact.get("expired") is False',
    owner_repository:'owner.get("repository_id") == run["repository"]["id"]',
    exact_zip:'require(downloaded == {"bytes": ARTIFACT_BYTES, "sha256": ARTIFACT_SHA256}',
    source_bound:'0 <= int(parts[1][7:]) < 72',
    no_synthesized_batch:'"original_batch_synthesized": False',
    missing_not_zero:'"missing_records_are_not_zero_execution_evidence": True',
    outputs_unassessed:'"source_dispositions": "NOT_ASSESSED"',
    no_math_adoption:'"status": "EVIDENCE_ONLY_NO_MATHEMATICAL_ADOPTION"',
    raw_pin:'check_pin(data, row, "Indexed immutable evidence " + row["path"])',
    fixed_log_reserve:'budget = MAX_LOG_BYTES - 256000',
    all_zip_preserved:'"all_original_bytes_preserved_in_published_zip": True'
  };
  for(const [k,v] of Object.entries(markers))check("code_guard."+k,C.includes(v));
  check("code.no_log_endpoint",!C.includes('"/logs"')&&!C.includes('"/logs/"'));
  eq("code.metadata_calls",C.match(/= api_json\(/g)?.length,3);
  eq("code.archive_calls",C.match(/download\("\/repos\//g)?.length,1);
  check("code.no_compiler_subprocess",!/\b(Popen|lean|lake|elan)\s*\(/.test(C));
  const wfMarkers=["branches: [main]","if: github.run_attempt == 1","runs-on: ubuntu-24.04","timeout-minutes: 25","fetch-depth: 2","persist-credentials: false","if: always()","include-hidden-files: true","retention-days: 30","cancel-in-progress: false",cfg.paths.activation,"run: python3 "+cfg.paths.script];
  wfMarkers.forEach((v,i)=>check("workflow.guard."+i,W.includes(v)));
  const M=input.map.parsed,S=input.stage.parsed;
  eq("map.count",M.entries.length,25);eq("stage.count",S.entries.length,28);
  eq("stage.count_field",S.count,28);
  eq("stage.prefix_map",S.entries.slice(0,M.entries.length),M.entries);
  eq("stage.no_activation",S.activation_file_absent,true);
  eq("stage.predicted_freeze",S.root_frozen_override,F.root_freeze.predicted_frozen_controller);
  eq("stage.unique_paths",new Set(S.entries.map(x=>x.path)).size,S.entries.length);
  for(const [i,e] of S.entries.entries()){
    check("stage."+i+".no_activation",!e.path.endsWith("/ACTIVATE.json"));
    eq("stage."+i+".type",e.type,"blob");eq("stage."+i+".mode",e.mode,"100644");
    check("stage."+i+".git_shape",/^[0-9a-f]{40}$/.test(e.sha));
    check("stage."+i+".sha_shape",/^[0-9a-f]{64}$/.test(e.sha256));
    check("stage."+i+".bytes",Number.isInteger(e.bytes)&&e.bytes>=0);
  }
  const byPath=new Map(S.entries.map(x=>[x.path,x]));
  for(const [path,p] of [[cfg.paths.script,A.complete_controller.pin],[cfg.paths.workflow,A.complete_workflow.pin],[F.paths.config,A.config_pin],[F.paths.activation_template,A.activation_template_pin]]){
    const row=byPath.get(path);check("stage.bound."+path,!!row);
    if(row)eq("stage.pin."+path,{git_blob:row.sha,bytes:row.bytes,sha256:row.sha256},p);
  }
  eq("index.controller",input.index.parsed.controller,A.complete_controller.pin);
  eq("index.workflow",input.index.parsed.workflow,A.complete_workflow.pin);
  eq("index.api",input.index.parsed.complete_api,input.api.identity);
  eq("scope.unknown",A.source_dispositions,"UNKNOWN");
  eq("scope.receipts_required",cfg.cohort.source_dispositions,"UNKNOWN_UNTIL_EXACT_ORIGINAL_RECEIPTS");
  return {schema:"P196_NATIVE60_RECOVERY_INDEPENDENT_STATIC_CHECKS_V1",scope:"Text/JSON/hash/inverse checks only; reviewed code was not executed.",checks:rows,count:rows.length,findings:rows.filter(x=>!x.pass),function_spans:ns.length,unchanged_spans:unchanged,source_cohort:72,ordered_audits:449};
}

