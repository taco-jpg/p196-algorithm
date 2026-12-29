
function review238(files,index,descriptor,H) {
  const out=[]; const add=(id,ok,detail)=>out.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinEq=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
  const parse=p=>JSON.parse(files[p]);
  const count=(s,t)=>s.split(t).length-1;
  const pythonData=(source,name)=>{
    const line=source.split("\n").find(x=>x.startsWith(name+" = "));
    if(!line)throw Error("Missing static assignment "+name);
    return JSON.parse(line.slice(name.length+3).replace(/("(?:\\.|[^"\\])*")|\b(True|False|None)\b/g,(m,q,k)=>q||({True:"true",False:"false",None:"null"}[k])));
  };
  const runner=files["HOSTED_RUNNER.py"],wf=files["HOSTED_WORKFLOW.yml.txt"];
  const old=files["reference/baseline231diag_transport02/HOSTED_RUNNER.py"],oldwf=files["reference/baseline231diag_transport02/HOSTED_WORKFLOW.yml.txt"];
  const delta=parse("EXACT_CONTROLLER_DELTA.json"),resource=parse("SOURCE_STAGE_RESOURCE_DELTA.json"),metadata=parse("EXACT_METADATA_DELTA.json");
  add("custody/member_count",index.members.length===131&&Object.keys(files).length===131);
  for(const row of index.members)add("custody/"+row.path,pinEq(H.fingerprint(files[row.path]),row),{origin:row.origin});
  add("custody/total_bytes",index.members.reduce((s,x)=>s+x.bytes,0)===4337336);
  for(const [label,s,b,groups]of [["runner",runner,old,delta.runner_groups],["workflow",wf,oldwf,delta.workflow_groups]]) {
    let forward=b,reverse=s;
    for(const [i,g]of groups.entries()){
      const n=count(forward,g.before);
      add("delta/"+label+"/forward/"+i,n===g.occurrences,{name:g.name,occurrences:n});
      forward=forward.split(g.before).join(g.after);
    }
    for(const [i,g]of [...groups].reverse().entries()){
      const n=count(reverse,g.after);
      add("delta/"+label+"/inverse/"+i,n===g.occurrences,{name:g.name,occurrences:n});
      reverse=reverse.split(g.after).join(g.before);
    }
    add("delta/"+label+"/whole_forward",forward===s);
    add("delta/"+label+"/whole_inverse",reverse===b);
  }
  add("delta/exact_group_scope",delta.runner_groups.filter(x=>x.kind==="scope").length===7&&delta.runner_groups.filter(x=>x.kind==="resource_only").length===6&&delta.workflow_groups.length===4);
  add("delta/resource_groups_exact",eq(resource.runner_groups,delta.runner_groups.filter(x=>x.kind==="resource_only")));
  const get=(o,p)=>p.reduce((x,k)=>x===undefined?undefined:x[k],o);
  const has=(o,p)=>p.length===0||Object.prototype.hasOwnProperty.call(get(o,p.slice(0,-1))||{},p.at(-1));
  const clone=x=>JSON.parse(JSON.stringify(x));
  const set=(o,p,present,value)=>{if(p.length===0)return present?clone(value):undefined;const par=get(o,p.slice(0,-1));if(present)par[p.at(-1)]=clone(value);else delete par[p.at(-1)];return o;};
  const reorder=(o,groups,side)=>{for(const g of [...groups].sort((a,b)=>b.path.length-a.path.length)){const keys=g[side];if(keys===null||keys===undefined)continue;const v=get(o,g.path);if(!v||Array.isArray(v)||typeof v!=="object")throw Error("Order target missing "+JSON.stringify(g.path));if(!eq([...Object.keys(v)].sort(),[...keys].sort()))throw Error("Order keys differ");const n=Object.fromEntries(keys.map(k=>[k,v[k]]));o=set(o,g.path,true,n);}return o;};
  for(const doc of metadata.documents){
    const before=parse(doc.before_path),after=parse(doc.path);
    add("metadata/"+doc.path+"/pins",pinEq(H.fingerprint(files[doc.before_path]),doc.before)&&pinEq(H.fingerprint(files[doc.path]),doc.after));
    let fwd=clone(before),rev=clone(after);
    for(const [i,op]of doc.operations.entries()){
      add("metadata/"+doc.path+"/value/"+i,has(before,op.path)===op.before_present&&has(after,op.path)===op.after_present&&(!op.before_present||eq(get(before,op.path),op.before))&&(!op.after_present||eq(get(after,op.path),op.after)),{path:op.path});
      fwd=set(fwd,op.path,op.after_present,op.after);
    }
    for(const op of [...doc.operations].reverse())rev=set(rev,op.path,op.before_present,op.before);
    fwd=reorder(fwd,doc.order_groups,"after");rev=reorder(rev,doc.order_groups,"before");
    add("metadata/"+doc.path+"/whole_forward",JSON.stringify(fwd,null,2)+"\n"===files[doc.path]);
    add("metadata/"+doc.path+"/whole_inverse",JSON.stringify(rev,null,2)+"\n"===files[doc.before_path]);
  }
  add("metadata/exact_counts",metadata.documents.length===10&&metadata.documents.reduce((n,d)=>n+d.operations.length,0)===340&&metadata.documents.reduce((n,d)=>n+d.order_groups.length,0)===16);
  const targets=pythonData(runner,"TARGETS"),selected=pythonData(runner,"SELECTED_PROVIDERS"),policy=pythonData(runner,"DIAGNOSTIC_POLICY"),records=pythonData(runner,"DIAGNOSTIC_MARKER_RECORDS");
  const target=targets[0],closed=parse("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldclosed=parse("reference/baseline231diag_transport02/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ids=parse("ACCEPTED_OBJECT_IDENTITIES_52.json"),graph=parse("SOURCE_IMPORT_CLOSURE.json"),inputs=parse("INPUT_BINDINGS.json"),activation=parse("ACTIVATION.TEMPLATE.json");
  add("target/one_exact_module",targets.length===1&&target.module==="OneEightLow111TwelveMiddleSuccessor");
  add("target/preserved_source_and_full_audit",pinEq(H.fingerprint(files["source/"+target.module+".lean.txt"]),descriptor.source_instrumentation.marked)&&pinEq(H.fingerprint(files["source/"+target.module+"Audit.lean.txt"]),descriptor.source_instrumentation.full_literal_reference));
  add("target/target_pins",eq(target.source_pin,[35915,descriptor.source_instrumentation.marked.sha256])&&target.source_git_sha1===descriptor.source_instrumentation.marked.git_blob_sha1&&eq(target.audit_pin,[19772,descriptor.source_instrumentation.full_literal_reference.sha256])&&target.audit_git_sha1===descriptor.source_instrumentation.full_literal_reference.git_blob_sha1);
  add("target/sole_import",eq(target.source_imports,["OneEightLow111SmallSurvivorSuccessor"]));
  add("providers/identity52",ids.objects.length===52&&new Set(ids.objects.map(x=>x.module)).size===52);
  add("providers/selected36",selected.length===36&&new Set(selected).size===36&&eq(selected,closed.objects.map(x=>x.module)));
  add("providers/all_rows_and_graph_unchanged",eq(closed.objects,oldclosed.objects)&&eq(closed.accepted_imports,oldclosed.accepted_imports));
  add("providers/counts",closed.objects.length===36&&closed.objects.reduce((n,x)=>n+x.parts.length,0)===72);
  const seen=new Set();const visit=n=>{if(n==="Std"||seen.has(n))return;seen.add(n);for(const d of closed.accepted_imports[n]||[])visit(d);};
  target.source_imports.forEach(visit);
  add("providers/minimal_exact_reachable",eq([...seen].sort(),[...selected].sort()));
  add("providers/graph_selected",graph.selected_total===36&&graph.total_object_bytes===81937768&&graph.encoded_parts===72&&eq(graph.direct_imports,target.source_imports)&&eq(graph.topological_order,selected));
  add("providers/foundation_runtime_reused",parse("STANDARD_LIBRARY_PINS.json").files.length===1471&&files["STANDARD_LIBRARY_PINS.json"]===files["reference/baseline231diag_transport02/STANDARD_LIBRARY_PINS.json"]);
  add("providers/complete_disabled",closed.complete===true&&closed.activation_enabled===false&&eq(closed.unresolved,[])&&eq(closed.target_order,[target.module]));
  for(const name of ["historical","selected","carriers","restored","finalized","authority"])add("counts/"+name,inputs.count_joins[name]===(name==="historical"?52:36));
  for(const [name,p]of Object.entries(inputs.pins)){const path=inputs.pin_paths[name];if(p===null){add("inputs/"+name+"/null",path===null||typeof path==="string"||path===undefined);continue;}add("inputs/"+name,typeof path==="string"&&files[path]!==undefined&&pinEq(H.fingerprint(files[path]),p),{path});}
  const source=files["source/"+target.module+".lean.txt"],audit=files["source/"+target.module+"Audit.lean.txt"],original=files["reference/diagnostic_source_packet/original/"+target.module+".lean.txt"];
  const commands=s=>s.split("\n").filter(l=>/^#(?:check|print axioms|eval)\b/.test(l));
  add("queries/marked_exact_commands",eq(commands(source),target.source_commands));
  add("queries/audit_reference_exact_commands",eq(commands(audit),target.audit_commands));
  add("queries/original_four_unchanged",eq(commands(original),target.source_commands.filter(x=>!x.startsWith("#eval")))&&target.source_queries.length===4&&target.audit_queries.length===4&&target.literal_declarations===2);
  add("queries/no_replay_or_full_audit",target.default_replay_mode==="UNRUN"&&target.literal_audit_mode==="PRESERVED_REFERENCE_ONLY_UNRUN"&&target.diagnostic_mode==="SOURCE_COMPILE_ONLY_ZERO_ADMISSION");
  const recipe=parse("reference/diagnostic_source_packet/MARKER_INSERTION_RECIPE.json");
  let built=original;for(const edit of [...recipe.edits].sort((a,b)=>b.original_offset-a.original_offset))built=built.slice(0,edit.original_offset)+edit.text+built.slice(edit.original_offset);
  add("markers/whole_forward_source",built===source);
  let stripped=source;
  for(const edit of [...recipe.edits].reverse()){add("markers/exact_insertion/"+edit.sequence,count(stripped,edit.text)===1);stripped=stripped.replace(edit.text,"");}
  add("markers/whole_inverse_source",stripped===original&&H.fingerprint(stripped).git_blob_sha1===target.original_source_git_sha1);
  add("markers/41_and19",recipe.edits.length===41&&recipe.declarations.length===19&&records.length===41&&policy.marker_records===41);
  for(const [i,edit]of recipe.edits.entries()){
    const expected=JSON.stringify({sequence:i,phase:edit.phase,declaration:edit.declaration});
    add("markers/record/"+i,edit.sequence===i&&records[i]===expected&&edit.text.includes("handle.putStrLn "+JSON.stringify(expected))&&count(edit.text,"handle.flush")===1&&edit.text.includes('IO.FS.withFile "'+policy.marker_file+'" IO.FS.Mode.append'));
  }
  for(const d of recipe.declarations)add("markers/declaration/"+d.name,pinEq(H.fingerprint(original.slice(d.start,d.end)),d.whole_original_block));
  add("markers/complete_bound",H.fingerprint(records.join("\n")+"\n").bytes===3369&&policy.marker_max_bytes===8192&&recipe.maximum_capture_bytes===8192);
  add("markers/lean_options_unchanged",!source.includes("set_option diagnostics")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 8000000"));
  add("policy/all_disabled",policy.compile_only===true&&policy.maximum_leaf_processes===1&&policy.component_admission===false&&policy.marked_object_reuse===false&&policy.default_replay===false&&policy.full_literal_audit===false);
  add("policy/file_and_input_joins",eq(policy,parse("DIAGNOSTIC_POLICY.json"))&&eq(policy,activation.diagnostic_policy)&&eq(policy,inputs.diagnostic_policy));
  add("resource/source_cpu_wall120",eq(pythonData(runner,"DIAGNOSTIC_SOURCE_LIMITS"),{cpu_seconds:120,wall_seconds:120})&&eq(activation.source_stage_limits,{cpu_seconds:120,wall_seconds:120})&&eq(inputs.source_stage_limits,{cpu_seconds:120,wall_seconds:120}));
  add("resource/source_role_selection",runner.includes('stage_limits = ({**LIMITS, **DIAGNOSTIC_SOURCE_LIMITS} if role == "leaf" else LIMITS)')&&runner.includes('wall_ns = min(stage_limits["wall_seconds"] * 10**9, available)'));
  add("resource/os_cpu_limit",runner.includes('resource.setrlimit(resource.RLIMIT_CPU, (stage_limits["cpu_seconds"], stage_limits["cpu_seconds"]))'));
  add("resource/measured_rejections",runner.includes('row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > stage_limits["cpu_seconds"]')&&runner.includes('row["measured_wall_overrun"] = row["wait_elapsed_ns"] > wall_ns'));
  add("resource/receipt_effective_limits",runner.includes('"effective_limits": {**stage_limits, "wall_seconds": seconds(wall_ns)},'));
  add("resource/tooling_and_outer_preserved",resource.tooling_limits.cpu_seconds===600&&resource.tooling_limits.wall_seconds===600&&resource.wrapper_budget_seconds===750&&resource.final_reserve_seconds===30&&wf.includes("timeout-minutes: 14")&&wf.includes("timeout-minutes: 13"));
  add("resource/activation_exact_guard",runner.includes('require(activation.get("source_stage_limits") == DIAGNOSTIC_SOURCE_LIMITS,'));
  add("native/one_leaf_only",count(runner,'self.stage("01_" + module + "_diagnostic_compile", "leaf", "compile"')===1&&count(runner,'self.stage(')===3);
  add("native/strict_source_same_flags",runner.includes('strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]')&&runner.includes('common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]'));
  add("native/marked_object_separated",runner.includes('diagnostic_objects.mkdir(exist_ok=False)')&&runner.includes('target = diagnostic_objects / (module + ".marked.olean")')&&runner.includes('self.report["generated_objects_preserved"] = []'));
  add("native/no_component_admission",runner.includes('self.report["component_verified_prefix"] = []')&&runner.includes('self.report["accepted_modules"] = []')&&runner.includes('self.report["canonical_pool_admission"] = False'));
  add("native/preservation_mandatory",runner.includes('self.capture_diagnostic_marker(source_root)')&&wf.includes("if: always()")&&wf.includes("if-no-files-found: error"));
  const method=(s,n)=>{const a=s.indexOf("    def "+n+"(");if(a<0)return null;let b=s.indexOf("\n    def ",a+1),c=s.indexOf("\ndef ",a+1);if(b<0||c>=0&&c<b)b=c;return s.slice(a,b<0?s.length:b);};
  for(const n of ["download","native_environment","restore_providers","capture_diagnostic_marker","execute","finalize"])add("unchanged_method/"+n,method(runner,n)===method(old,n));
  add("authority/disabled_template",activation.enabled===false&&activation.activation_id===null&&activation.approved_task_id===null&&activation.task===null&&activation.current_control_review_pin===null&&activation.prior_accounting.prior_consumed_seconds===null&&activation.prior_accounting.all_column50_seconds===null&&activation.prior_accounting.all_column50_known_lower_bound_seconds===null&&activation.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&activation.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED"&&activation.prior_accounting.historical_evidence.length>0);
  add("authority/fresh_agent_guard",runner.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&runner.includes('task["taskId"] == activation["approved_task_id"]')&&runner.includes('task["status"] == "active"'));
  add("authority/lease_and_dedup",runner.includes('int(time.time() * 1000) < task["expiresAt"]')&&runner.includes('dedup["no_other_selected_target_launch_active"] is True'));
  add("authority/no_live_activation_in_packet",!Object.prototype.hasOwnProperty.call(files,"ACTIVATION.json"));
  add("workflow/fixed_scope_no_permissions",wf.includes('permissions: {}')&&wf.includes("cancel-in-progress: false")&&count(wf,descriptor.proposed_root)===2&&count(wf,H.fingerprint(runner).sha256)===2);
  add("workflow/exact_target_runner_binding",activation.approved_runner_sha256===H.fingerprint(runner).sha256&&activation.approved_workflow_sha256===H.fingerprint(wf).sha256);
  const accounting=parse("CURRENT_PREPARATION_ACCOUNTING.json"),failure=parse("ORIGINAL238_FAILURE_OBSERVATION.json");
  add("accounting/unknown_preserved",accounting.exact_total_seconds===null&&accounting.old70705==="INTERRUPTED_UNKNOWN"&&accounting.unknown_remainder==="UNQUANTIFIED"&&accounting.fresh_activation_ledger===null);
  add("accounting/original238_pending",failure.full_native_receipt===null&&failure.whole_wrapper_cost_seconds===null&&failure.raw_log_exact_blob===null&&failure.leaf_added_as_whole_cost===false&&failure.reported_leaf_wait_seconds==="600.030204201");
  add("accounting/no_inferred_hotspot",failure.failed_declaration===null&&failure.cause===null);
  add("author/history_preserved",parse("AUTHOR_OBSERVATIONS.json").observations.length===3&&files["history/PREFREEZE_GLOBAL_LIMIT_DRAFT.json"]!==undefined&&files["history/INITIAL_CONTROL_COMPARISONS.json"]!==undefined);
  return {checks:out,failed:out.filter(x=>!x.pass),current_count:out.length,source_math_repeated:0,author_suites_repeated:0,native_execution:0,parsed_native_receipts:0};
}
