function reviewNative59Recovery(c,H) {
  const rows=[];
  const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  const check=(id,ok,detail)=>rows.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});
  const eq=(id,a,b)=>check(id,stable(a)===stable(b));
  const pin=(id,raw,p)=>{check(id+".git_format",/^[0-9a-f]{40}$/.test(p.git_blob));eq(id+".bytes",H.utf8ByteLength(raw),p.bytes);eq(id+".sha256",H.sha256Text(raw),p.sha256);};
  for(const [key,a] of Object.entries(c.artifacts)){pin("artifact."+key,a.raw,a.identity);check("artifact."+key+".readback",a.readback===true);}
  const api=c.artifacts.api.parsed, cfg=c.artifacts.config.parsed, intf=c.artifacts.interface.parsed, inv=c.artifacts.inverse.parsed, index=c.artifacts.index.parsed,map=c.artifacts.map.parsed;
  const src=c.artifacts.script.raw,wf=c.artifacts.workflow.raw,old=c.artifacts.parent_script.raw,oldWf=c.artifacts.parent_workflow.raw;
  eq("api.script.raw",api.complete_controller.source,src);eq("api.script.pin",api.complete_controller.pin,c.artifacts.script.identity);
  eq("api.workflow.raw",api.complete_workflow.source,wf);eq("api.workflow.pin",api.complete_workflow.pin,c.artifacts.workflow.identity);
  eq("api.config",api.config,cfg);eq("api.interface",api.interface,intf);eq("api.inverse.pin",api.whole_inverse_pin,c.artifacts.inverse.identity);
  eq("api.function_table",api.function_table,inv.function_table);
  eq("index.script",index.controller,c.artifacts.script.identity);eq("index.workflow",index.workflow,c.artifacts.workflow.identity);
  eq("index.config",index.config,c.artifacts.config.identity);eq("index.interface",index.interface,c.artifacts.interface.identity);eq("index.api",index.complete_api,c.artifacts.api.identity);
  eq("index.inverse",index.whole_inverse,c.artifacts.inverse.identity);
  const pairs=new Set([
    ["Original58","Original59"],["original58","original59"],["NATIVE58","NATIVE59"],["native58","native59"],
    ["52810526673","52832473395"],["163470809633","163545394901"],["19c1bd28a148c2634ac955411ffa39fc975f2010","66f2aefce4885e0bd674a0f2b76a9b18b0fbd947"],
    ["18266920541","18274729296"],["26487971","26059654"],["c032cb6951dc41db93c5fd9bdb9a1e202c84d91c4654d4067ec44f82f621421f","c6a98fdbccac1ffebc34acb5a0f21076d2336056a4a38bc61bde5dc58038bc6c"],
    ['"native_run_number": 58','"native_run_number": 59'],['run.get("run_number") == 58','run.get("run_number") == 59'],
    ["int(parts[1][7:]) < 73","int(parts[1][7:]) < 74"],["frozen73-subject","frozen74-subject"],
    ['PLAN_STATUS = "ROOT_FROZEN_NATIVE59_IMMUTABLE_EVIDENCE_RECOVERY"','PLAN_STATUS = "UNACTIVATED_NATIVE59_IMMUTABLE_EVIDENCE_RECOVERY"']
  ].map(stable));
  for(const [name,before,after,n] of [["controller",old,src,30],["workflow",oldWf,wf,8]]){
    const p=inv[name];eq(name+".inverse.before",p.before,before);eq(name+".inverse.after",p.after,after);eq(name+".operation_count",p.operations.length,n);eq(name+".declared_count",p.operation_count,n);
    pin(name+".inverse.parent",before,p.parent);pin(name+".inverse.successor",after,p.successor);
    let f=before;
    for(let i=0;i<p.operations.length;i++){const o=p.operations[i];eq(name+".forward."+i+".match",f.slice(o.offset_utf16,o.offset_utf16+o.before.length),o.before);check(name+".operation."+i+".allowed",pairs.has(stable([o.before,o.after])));f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);}
    eq(name+".forward.whole",f,after);
    let r=after;
    for(let i=p.operations.length-1;i>=0;i--){const o=p.operations[i];eq(name+".reverse."+i+".match",r.slice(o.offset_utf16,o.offset_utf16+o.after.length),o.after);r=r.slice(0,o.offset_utf16)+o.before+r.slice(o.offset_utf16+o.after.length);}
    eq(name+".reverse.whole",r,before);
  }
  const spans=s=>{const m=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return m.map((a,i)=>({name:a[1],raw:s.slice(a.index,i+1<m.length?m[i+1].index:s.indexOf("\nif __name__",a.index))}));};
  const oldFns=spans(old),newFns=spans(src);
  eq("functions.count",newFns.length,23);eq("functions.names",newFns.map(f=>f.name),oldFns.map(f=>f.name));eq("functions.table_names",newFns.map(f=>f.name),api.function_table.map(f=>f.name));
  const norm=s=>s.replaceAll("Original58","Original59").replaceAll("original58","original59").replaceAll("NATIVE58","NATIVE59").replaceAll("native58","native59").replaceAll('"native_run_number": 58','"native_run_number": 59').replaceAll('run.get("run_number") == 58','run.get("run_number") == 59').replaceAll("int(parts[1][7:]) < 73","int(parts[1][7:]) < 74").replaceAll("frozen73-subject","frozen74-subject");
  for(let i=0;i<newFns.length;i++){const a=oldFns[i],b=newFns[i],t=api.function_table[i];pin("function."+b.name+".parent",a.raw,t.parent);pin("function."+b.name+".current",b.raw,t.successor);eq("function."+b.name+".literal_unchanged",a.raw===b.raw,t.literal_unchanged);eq("function."+b.name+".only_allowed_literals",norm(a.raw),b.raw);}
  eq("functions.unchanged_count",newFns.filter((b,i)=>b.raw===oldFns[i].raw).length,16);
  eq("failure_tail.unchanged",src.slice(src.indexOf("\nif __name__")),old.slice(old.indexOf("\nif __name__")));
  const f=name=>newFns.find(x=>x.name===name).raw;
  const expected={native_run_id:52832473395,native_job_id:163545394901,native_head:"66f2aefce4885e0bd674a0f2b76a9b18b0fbd947",native_attempt:1,artifact_id:18274729296,artifact_bytes:26059654,artifact_sha256:"c6a98fdbccac1ffebc34acb5a0f21076d2336056a4a38bc61bde5dc58038bc6c",native_run_number:59,native_workflow_id:472486473,native_workflow_path:".github/workflows/research-494839-native311-once.yml",native_job_name:"originals",native_run_conclusion:"failure",native_job_conclusion:"failure",artifact_name:"p196-494839-native311-52832473395-1"};
  eq("config.original",cfg.original,expected);eq("interface.original",intf.original,expected);eq("index.original",index.original,expected);eq("template.original",api.activation_template.original,expected);
  const globals={NATIVE_RUN:expected.native_run_id,NATIVE_JOB:expected.native_job_id,NATIVE_HEAD:expected.native_head,NATIVE_ATTEMPT:1,NATIVE_WORKFLOW_ID:472486473,NATIVE_WORKFLOW_PATH:expected.native_workflow_path,NATIVE_RUN_CONCLUSION:"failure",NATIVE_JOB_CONCLUSION:"failure",ARTIFACT_ID:expected.artifact_id,ARTIFACT_NAME:expected.artifact_name,ARTIFACT_BYTES:expected.artifact_bytes,ARTIFACT_SHA256:expected.artifact_sha256,REPO:"taco-jpg/p196-algorithm",BRANCH:"main",RECOVERY_BRANCH:"main"};
  for(const [k,v]of Object.entries(globals)){const m=src.match(new RegExp("^"+k+" = (.+)$","m"));check("source.constant."+k,!!m&&m[1]===JSON.stringify(v));}
  eq("config.cohort",cfg.cohort.count,74);eq("config.selection.pin",cfg.cohort.selection,c.selection.identity);check("config.selection.subjects74",Array.isArray(c.selection.parsed.subjects)&&c.selection.parsed.subjects.length===74);
  for(const [k,v]of Object.entries(api.original_metadata)){const a=c.artifacts[k];eq("metadata."+k+".embedded",v.raw,a.raw);eq("metadata."+k+".pin",v.pin,a.identity);eq("config.evidence."+k,cfg.original_evidence[k],a.identity);}
  const run=c.artifacts.native59_run.parsed,jobs=c.artifacts.native59_jobs.parsed.jobs,arts=c.artifacts.native59_artifacts.parsed.artifacts,tr=c.artifacts.native59_terminal_record.parsed;
  for(const [k,v]of Object.entries({id:expected.native_run_id,run_number:59,run_attempt:1,status:"completed",conclusion:"failure",head_sha:expected.native_head,head_branch:"main",workflow_id:472486473,path:expected.native_workflow_path,event:"push"}))eq("run."+k,run[k],v);
  eq("run.repo",run.repository.full_name,"taco-jpg/p196-algorithm");eq("run.head_repo",run.head_repository.full_name,"taco-jpg/p196-algorithm");
  eq("jobs.count",jobs.length,1);for(const [k,v]of Object.entries({id:expected.native_job_id,run_id:expected.native_run_id,status:"completed",conclusion:"failure",name:"originals"}))eq("job."+k,jobs[0][k],v);
  check("job.normalized_not_individual_raw",!("head_sha" in jobs[0])&&Array.isArray(jobs[0].steps));
  eq("artifact.count",arts.length,1);for(const [k,v]of Object.entries({id:expected.artifact_id,name:expected.artifact_name,size_in_bytes:expected.artifact_bytes,digest:"sha256:"+expected.artifact_sha256,expired:false}))eq("artifact.original."+k,arts[0][k],v);
  for(const [k,v]of Object.entries({id:expected.native_run_id,head_sha:expected.native_head,head_branch:"main",repository_id:run.repository.id,head_repository_id:run.head_repository.id}))eq("artifact.owner."+k,arts[0].workflow_run[k],v);
  eq("terminal.run",tr.run_id,expected.native_run_id);eq("terminal.job",tr.job_id,expected.native_job_id);eq("terminal.head",tr.head,expected.native_head);eq("terminal.attempt",tr.attempt,1);eq("terminal.log_attempts",tr.original_job_log_attempts,1);eq("terminal.log_bytes",tr.returned_log_bytes,0);eq("terminal.accepted_updates",tr.accepted_updates,0);eq("terminal.source_retries",tr.source_retries,0);check("terminal.unknown",tr.source_dispositions.startsWith("UNKNOWN"));check("terminal.log_error",c.artifacts.native59_log_error.raw.includes("Transport closed"));
  const pr=c.artifacts.parent_run.parsed,ps=c.artifacts.parent_summary.parsed,pa=c.artifacts.parent_activation.parsed;
  eq("parent.actual_success",pr.status,"completed");eq("parent.actual_conclusion",pr.conclusion,"success");eq("parent.actual_run",pr.id,52813915371);eq("parent.actual_head",pr.head_sha,"c65dfba49eb7110fe4aa1e569f8d7122824aec1a");eq("parent.actual_attempt",pr.run_attempt,1);
  eq("parent.activation.script",pa.script_pin,c.artifacts.parent_script.identity);eq("parent.activation.workflow",pa.workflow_pin,c.artifacts.parent_workflow.identity);eq("parent.activation.peer",pa.independent_peer,c.artifacts.parent_peer.identity.git_blob);
  eq("parent.summary.exact_bytes",ps.status,"EXACT_ORIGINAL_BYTES_PRESERVED");eq("parent.summary.no_compiler",ps.compiler_or_provider_invocations,0);eq("parent.summary.no_ref",ps.repository_ref_writes,0);eq("parent.summary.no_adoption",ps.source_dispositions,"NOT_ASSESSED");
  const t=api.activation_template;
  eq("template.status",t.status,"UNACTIVATED_TEMPLATE_ROOT_REVIEW_REQUIRED");eq("template.authorized",t.root_authorized_evidence_only,false);eq("template.blobs_authorized",t.root_authorized_immutable_blobs,false);eq("template.parent",t.expected_stage_parent,null);eq("template.source_authority",t.source_compilation_authorized,false);eq("template.selector",t.selector,{kind:"publish_immutable"});eq("template.script",t.script_pin,c.artifacts.script.identity);eq("template.workflow",t.workflow_pin,c.artifacts.workflow.identity);
  eq("config.preparation_only",cfg.preparation_only,true);eq("config.no_activation",cfg.activation_file_created,false);
  const freeze=intf.root_freeze.allowed_controller_changes;eq("freeze.operation_count",freeze.length,1);const o=freeze[0];eq("freeze.before_occurrences",src.split(o.before).length-1,1);eq("freeze.explicit_occurrences",o.occurrences,1);const frozen=src.replace(o.before,o.after);pin("freeze.predicted",frozen,intf.root_freeze.predicted_frozen_controller);eq("freeze.predicted_not_published",intf.root_freeze.predicted_controller_published_by_author,false);eq("freeze.no_workflow_change",intf.root_freeze.workflow_change_required,false);
  const guarded={
    validate_preparation:['PLAN_STATUS == "ROOT_FROZEN_NATIVE59_IMMUTABLE_EVIDENCE_RECOVERY"'],
    validate_activation:['GITHUB_RUN_ATTEMPT") == "1"','GITHUB_EVENT_NAME") == "push"','readonly_git(["status", "--porcelain"]) == ""','== [ACTIVATION_PATH]','selector == {"kind": "publish_immutable"}','activation.get("root_authorized_immutable_blobs") is True','activation.get("publication") == publication_policy()','check_pin((ROOT / SCRIPT_PATH).read_bytes()'],
    verify_native_metadata:['run.get("run_number") == 59','job.get("head_sha") == NATIVE_HEAD','artifact.get("digest") == "sha256:" + ARTIFACT_SHA256','artifact.get("expired") is False'],
    publish_evidence:['int(parts[1][7:]) < 74','len(unique) + 1 <= MAX_BLOB_POSTS','"original_batch_synthesized": False','"source_dispositions": "NOT_ASSESSED"'],
    emit_selected:['budget = MAX_LOG_BYTES - 256000','selected[0]["path"] == "FILE_INDEX.json"'],
    main:['emit_selected({"kind": "metadata_receipts"}, index)','publish_evidence(index)','ARTIFACT_BYTES','ARTIFACT_SHA256']
  };
  for(const[n,tokens]of Object.entries(guarded))for(let i=0;i<tokens.length;i++)check("guard."+n+"."+i,f(n).includes(tokens[i]));
  eq("policy.current_config",cfg.publication,pa.publication);eq("policy.interface",intf.required_activation.publication,cfg.publication);eq("policy.activation_template",t.publication,cfg.publication);
  check("metadata_before_publication",f("main").indexOf('emit_selected({"kind": "metadata_receipts"}, index)')<f("main").indexOf("publish_evidence(index)"));
  check("source_no_new_process",src.match(/subprocess\.(?:run|Popen|call|check_call|check_output)\(/g)?.length===old.match(/subprocess\.(?:run|Popen|call|check_call|check_output)\(/g)?.length);
  eq("limits.config_interface",cfg.limits,intf.unchanged_limits);
  for(const literal of ["MAX_ENTRIES = 10000","MAX_MEMBER_BYTES = 128 * 1024 * 1024","MAX_TOTAL_BYTES = 1024 * 1024 * 1024","MAX_LOG_BYTES = 2750000","MAX_SELECTED_RAW_BYTES = 1000000","MAX_BLOB_POSTS = 1024","MAX_BLOB_BYTES = 64 * 1024 * 1024","MAX_PUBLISHED_RAW_BYTES = 256 * 1024 * 1024","BLOB_POST_MIN_INTERVAL_SECONDS = 1.0"])check("limit."+literal,src.includes(literal)&&old.includes(literal));
  for(const literal of ["timeout-minutes: 25","if: github.run_attempt == 1","cancel-in-progress: false","fetch-depth: 2","persist-credentials: false","include-hidden-files: true","retention-days: 30","if: always()"])check("workflow."+literal,wf.includes(literal)&&oldWf.includes(literal));
  check("workflow.dedicated_trigger",wf.includes("- "+intf.paths.activation_runtime));check("workflow.exact_script",wf.includes("run: python3 "+intf.paths.controller));
  eq("map.count",map.entries.length,21);eq("map.declared_count",map.count,21);eq("map.paths_unique",new Set(map.entries.map(x=>x.path)).size,map.entries.length);check("map.no_activation",map.entries.every(x=>!x.path.endsWith("/ACTIVATE.json")));
  for(const [i,e]of map.entries.entries()){eq("map."+i+".git_alias",e.sha,e.git_blob);eq("map."+i+".mode",e.mode,"100644");eq("map."+i+".type",e.type,"blob");check("map."+i+".digest_shape",/^[0-9a-f]{40}$/.test(e.git_blob)&&/^[0-9a-f]{64}$/.test(e.sha256)&&Number.isInteger(e.bytes));}
  for(const [label,a]of Object.entries(c.artifacts)){if(["api","index","script","workflow","config","interface","inverse","parent_script","parent_workflow","parent_run","parent_summary","parent_activation","native59_run","native59_jobs","native59_artifacts","native59_log_error","native59_terminal_record"].includes(label)){const found=map.entries.find(e=>e.git_blob===a.identity.git_blob);check("map.includes."+label,!!found);if(found){eq("map.pin."+label,{git_blob:found.git_blob,bytes:found.bytes,sha256:found.sha256},a.identity);}}}
  return {schema:"P196_NATIVE59_RECOVERY_INDEPENDENT_STATIC_CHECKS_V1",status:rows.every(r=>r.ok)?"PASS_STATIC_ONLY":"FINDINGS",checks:rows,summary:{comparisons:rows.length,passed:rows.filter(r=>r.ok).length,failed:rows.filter(r=>!r.ok).length},findings:rows.filter(r=>!r.ok),reviewed_program_execution:false};
}
