function verifyCurrentFixedData(files,H){
 const rec=[];const check=(name,v)=>rec.push({name,pass:!!v});
 const p=JSON.parse(files["SCOPE_BINDINGS.json"]),d=JSON.parse(files["EXACT_DATA_DELTA.json"]);
 const specs=JSON.parse(files["FIXED_ORIGINAL_ARTIFACTS.json"]),spec=specs[p.scope];
 const w=files["DATA_EXPORTER.py"],y=files["WORKFLOW.yml.txt"],t=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
 const oldW=files["reference/DATA236_EXPORTER.py"],oldY=files["reference/DATA236_WORKFLOW.yml.txt"];
 const oldT=JSON.parse(files["reference/DATA236_ACTIVATION.TEMPLATE.json"]);
 const eq=(a,b)=>H.canon(a)===H.canon(b);
 for(const [label,current,old,part] of [["worker",w,oldW,d.worker],["workflow",y,oldY,d.workflow]]){
  check(label+" whole current identity",eq(H.fingerprint(current),part.after));
  check(label+" whole preimage identity",eq(H.fingerprint(old),part.before));
  let f=old,b=current;
  for(const g of part.groups){const n=f.split(g.before).length-1;check(label+" forward group "+g.id,n===g.occurrences);f=f.split(g.before).join(g.after);}
  check(label+" exact complete forward",f===current);
  for(const g of [...part.groups].reverse()){const n=b.split(g.after).length-1;check(label+" inverse group "+g.id,n===g.occurrences);b=b.split(g.after).join(g.before);}
  check(label+" exact complete inverse",b===old);
 }
 const tf=JSON.parse(files["reference/DATA236_ACTIVATION.TEMPLATE.json"]);
 for(const o of d.template.operations){check("template preimage "+o.key,eq(tf[o.key],o.before));tf[o.key]=o.after;}
 check("template complete forward",eq(tf,t));
 const ti=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);for(const o of [...d.template.operations].reverse())ti[o.key]=o.before;
 check("template complete inverse",eq(ti,oldT));
 check("template raw pin",eq(H.fingerprint(files["ACTIVATION.TEMPLATE.json"]),d.template.after));
 check("helper unchanged whole identity",eq(H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]),d.helper.pin)&&d.helper.changes===0);
 check("helper exact approved fbce",H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa");
 check("single fixed scope",Object.keys(specs).length===1&&Object.keys(specs)[0]===p.scope);
 const s=w.slice(w.indexOf("SPECS = ")+8,w.indexOf("\nHELPER_SHA256"));
 check("worker exact data specs",eq(JSON.parse(s),specs));
 check("template exact data specs",eq(t.exact_original_specs,specs));
 for(const k of ["run_id","job_id","head","artifact_id","artifact_bytes","artifact_sha256","workflow_path"])check("fixed original "+k,spec[k]===p[k]);
 check("exact original runner digest",spec.runner_sha256===p.runner_pin.sha256&&H.fingerprint(files["reference/ORIGINAL_NATIVE_RUNNER.py.txt"]).sha256===spec.runner_sha256);
 check("one exact original target",eq(spec.targets,[p.module])&&spec.conclusion==="failure");
 const activation=JSON.parse(files["reference/ORIGINAL_NATIVE_ACTIVATION.json"]);
 check("original activation runner join",activation.approved_runner_sha256===spec.runner_sha256);
 check("original activation workflow join",activation.approved_workflow_sha256===H.fingerprint(files["reference/ORIGINAL_NATIVE_WORKFLOW.yml.txt"]).sha256);
 const b=JSON.parse(files["reference/DATA236_ACTUAL_BOUND_AND_DONE.json"]);
 check("actual successful baseline bound",b.BOUND.scope==="236"&&b.BOUND.native_run_id===52566220200&&b.DONE.scope==="236"&&b.DONE.component_admission===false);
 const intake=JSON.parse(files["reference/DATA236_ACTUAL_ROOT_INTAKE.json"]);
 check("actual DATA236 success identity",intake.data_recovery.run===52570983906&&intake.data_recovery.head==="39283f591f32acaf7da9aebf9c9d0554e05ab0c5"&&intake.data_recovery.native_calls===0&&intake.data_recovery.provider_calls===0);
 const ba=JSON.parse(files["reference/DATA236_ACTUAL_ACTIVATION.json"]);
 check("executed baseline code pin",ba.approved_controller_sha256===H.fingerprint(oldW).sha256&&ba.approved_workflow_sha256===H.fingerprint(oldY).sha256);
 const r=JSON.parse(files["reference/DATA236_GENUINE_CURRENT_REVIEW.json"]);
 check("genuine baseline authority retained",r.comparisons===74&&r.failed===0&&r.assessments.length===14);
 check("fresh template disabled",t.enabled===false&&t.status==="DISABLED_PENDING_GENUINE_DATA_REVIEW_CURRENT_CLAIM_AND_DEDUP");
 check("no fresh task or grant",["activation_id","approved_preparation_commit","current_data_review_pin","task","approved_task_id","deduplication"].every(k=>t[k]===null));
 check("current797 retained",t.required_actual_actor.owner==="bowen"&&t.required_actual_actor.agentNumber===797&&w.includes('task["agentNumber"] == 797 and task["owner"] == "bowen"'));
 check("zero native provider ref writes",t.native_runs===0&&t.provider_runs===0&&t.git_writes===0);
 check("template current worker workflow hashes",t.approved_controller_sha256===H.fingerprint(w).sha256&&t.approved_workflow_sha256===H.fingerprint(y).sha256);
 check("workflow exact worker pin twice",y.split(H.fingerprint(w).sha256).length-1===2);
 check("workflow exact new root twice",y.split(p.proposed_root).length-1===2);
 check("workflow exact new own path",y.includes('fetch("'+p.proposed_workflow+'",50000)'));
 check("scope and matrix agree",eq(t.scopes,[p.scope])&&y.includes('scope: ["'+p.scope+'"]')&&w.includes('ACTIVATION["scopes"] == ["'+p.scope+'"]'));
 check("original failed stage code",w.includes('matching[0]["returncode"] == '+p.returncode+', "ORIGINAL_FAILED_LOG_STAGE")'));
 const row=spec.extra_public_log;
 check("raw log path and size",row.path==="logs/01_"+p.module+"_compile.log"&&row.expected_bytes===p.log_bytes);
 check("receipt log hash remains mandatory",w.includes('identity[key] == matching[0]["log"][key]')&&w.includes('for key in ("bytes", "sha256")'));
 check("whole raw member remains export",w.includes('"base64": base64.b64encode(extra).decode("ascii")'));
 const accounting=JSON.parse(files["ACCOUNTING_BOUNDARY.json"]);
 check("unknown original whole cost retained",accounting.whole_original_native_cost_seconds===null&&accounting.leaf_seconds_included_not_added===p.leaf_seconds&&accounting.current_operative_ledger===null);
 check("historical total remains unknown",accounting.exact_total_seconds===null&&accounting.old70705==="INTERRUPTED_UNKNOWN"&&accounting.unknown_remainder==="UNQUANTIFIED");
 const native=files["reference/ORIGINAL_NATIVE_RUNNER.py.txt"],at=native.indexOf("def emit_leaf_failure_excerpt("),end=native.indexOf("\ndef ",at+1);
 check("complete actual hook function bound",native.slice(at,end)===files["reference/ORIGINAL_NATIVE_FAILURE_HOOK_FUNCTION.py.txt"]);
 if(p.log_bytes===0){
  check("exact empty actual log condition",w.includes('row["expected_bytes"] == 0 and extra == b""'));
  check("empty read and excerpt",row.source_log_bytes_read===0&&row.rendered_prefix_characters===0&&row.known_rendered_hook_prefix==="");
  check("no original hook body fabricated",!("failure/ACTUAL_RENDERED_FAILURE_HOOK.json" in files)&&p.hook_pin===null);
 }else{
  const raw=files["failure/ACTUAL_RENDERED_FAILURE_HOOK.json"],hook=JSON.parse(raw);
  check("whole original rendered hook pin",eq(H.fingerprint(raw),p.hook_pin));
  check("exact rendered hook text",row.known_rendered_hook_prefix===hook.log_excerpt);
  check("actual hook stage join",hook.label==="01_"+p.module+"_compile"&&hook.returncode===p.returncode&&hook.stage_elapsed_seconds===p.leaf_seconds);
  check("actual read and full length",row.source_log_bytes_read===16384&&hook.source_log_bytes_read===16384&&hook.source_log_bytes_total===p.log_bytes&&hook.excerpt_truncated===true);
  check("Unicode character and UTF8 byte distinction",[...hook.log_excerpt].length===p.rendered_characters&&H.fingerprint(hook.log_excerpt).bytes===p.rendered_utf8_bytes);
  check("exact Python character count guard",w.includes('row["rendered_prefix_characters"] == '+p.rendered_characters+' and'));
  const a=native.indexOf('            safe_lines = []',at),z=native.indexOf('            total = row.get',a);
  const nativeRender=native.slice(a,z).split("\n").map(l=>l.trim()).join("\n");
  const wa=w.indexOf('        safe_lines = []'),wz=w.indexOf('        require(safe_text',wa);
  const workerRender=w.slice(wa,wz).split("\n").map(l=>l.trim()).join("\n");
  check("actual original renderer exact after indentation",nativeRender===workerRender);
 }
 check("only fixed return/source bindings changed",d.worker.groups.every(g=>["fixed_original_artifact_and_exact_rendered_hook","module_description","data_scope_protocol_tags","one_fixed_activation_scope","isolated_data_output_path","actual_failed_compile_returncode","actual_raw_log_and_rendered_hook_boundary"].includes(g.id)));
 check("original artifact API ZIP safety unchanged through inverse",d.worker.whole_inverse===true&&d.workflow.whole_inverse===true&&w.includes('with AUTH.open(request, timeout=30)')&&w.includes('"ZIP_REGULAR_UNIQUE"')&&w.includes('"ZIP_RAW_LIMIT"'));
 check("read-only workflow permissions retained",y.includes("permissions:\n  contents: read\n  actions: read\n")&&!y.includes("write:"));
 check("all file names portable",Object.keys(files).every(k=>/^[A-Za-z0-9_./-]+$/.test(k)&&!k.startsWith("/")&&!k.split("/").includes("..")));
 return {schema:"p196-current-fixed-DATA-adapter-author-observations-v1",status:rec.every(x=>x.pass)?"PASS_CURRENT_DISABLED_PREPARATION":"FAILED_CURRENT_DATA_OBSERVATION",checks:rec.length,passed:rec.filter(x=>x.pass).length,failed:rec.filter(x=>!x.pass).length,records:rec,execution:{python:false,helper:false,controller:false,native:false,provider:false,artifact_api:false,old_suites:false}};
}
