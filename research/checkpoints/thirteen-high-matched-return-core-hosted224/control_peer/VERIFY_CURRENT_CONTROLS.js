function reviewCurrent224(files,H,U,carrier,readback,intake) {
  const checks=[],inverseDetails=[],engineBindings=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(name,pass,details)=>{checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});return !!pass;};
  const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const clone=x=>JSON.parse(JSON.stringify(x));
  const raw=p=>{if(typeof files[p]!=="string")throw Error("Missing complete body: "+p);return files[p];};
  const js=p=>{if(/LEAN_VERIFICATION|NATIVE_RECEIPT/.test(p))throw Error("Raw native receipt must remain opaque");return JSON.parse(raw(p));};
  const pin=p=>H.fingerprint(raw(p));
  const samePin=(got,want)=>["bytes","sha256","git_blob_sha1"].every(k=>got[k]===want[k]);
  const fixed=(path,git,bytes,sha)=>ck("fixed whole binding: "+path,
    samePin(pin(path),{git_blob_sha1:git,bytes,sha256:sha}));
  const base="reference/baseline222/";
  const r=raw("HOSTED_RUNNER.py"),old=raw(base+"HOSTED_RUNNER.py");
  const w=raw("HOSTED_WORKFLOW.yml.txt"),ow=raw(base+"HOSTED_WORKFLOW.yml.txt");
  const d=js("EXACT_CONTROL_DELTA.json"),ld=js("LATE_ACCOUNTING_DELTA.json");
  const input=js("INPUT_BINDINGS.json"),act=js("ACTIVATION.TEMPLATE.json");
  const ids=js("ACCEPTED_OBJECT_IDENTITIES_50.json"),oldids=js(base+"ACCEPTED_OBJECT_IDENTITIES_49.json");
  const manifest=js("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldmanifest=js(base+"CLOSED_ACCEPTED_OBJECT_MANIFEST.json");
  const graph=js("SOURCE_IMPORT_CLOSURE.json"),oldgraph=js(base+"SOURCE_IMPORT_CLOSURE.json");
  const history=js("PRESERVED_HISTORY.json"),oldhistory=js(base+"PRESERVED_HISTORY.json");
  const observation=js("CURRENT_ACCOUNTING_OBSERVATION.json"),late=js("LATE_ROOT_ACCOUNTING_EVENT.json");
  const admission=js("accepted222/ROOT_COMPONENT_ADMISSION.json"),transport=js("accepted222/OBJECT_TRANSPORT.json");
  const baselinePeer=js(base+"INDEPENDENT_CONTROL_REVIEW.json"),sourcePeer=js("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json");
  const targetModule="OneEightLow111ThirteenHighMatchedReturn",provider222="OneEightLow111FifteenThirteenMatchedAdvance";
  const sourcePath="source/"+targetModule+".lean.txt",auditPath="source/"+targetModule+"Audit.lean.txt";
  ck("complete candidate carrier has exactly81 saved texts",Object.keys(files).length===81&&carrier.body_count===81&&eq(Object.keys(files),Object.keys(carrier.files)));
  ck("retained whole intake covers exact81 texts",intake.length===81&&intake.every(x=>x.pass&&x.saved_whole)&&eq(intake.map(x=>x.path),Object.keys(files)));
  for(const row of intake){
    ck("retained whole binding and external readback: "+row.path,
      samePin(row,carrier.manifest[row.path])&&readback.rows.some(y=>y.path===row.path&&samePin(row,y)&&y.whole_carrier_member_match===true));
  }
  fixed("HOSTED_RUNNER.py","399159726b254baf1b7e0e80ee0838f4d30b2b39",75147,"d8b14d926ac256ee9316a2d2f44fee4b32d6bff2ca82d5eabf2a4eed9f1c4734");
  fixed("HOSTED_WORKFLOW.yml.txt","7af6fabfacc11457fe6b81308b8af74b75bb061f",5114,"ea8d855b044932db299c6922708de626d335e92aafcb0ef515895d0afe6295ec");
  fixed(base+"HOSTED_RUNNER.py","6a68a836be566409cd9184f6a9ca99ecfa597b23",74145,"25ada727d231e7507e4b4a93c2c1c27560d91ac7482c0ba9779bd2ce6e6bea18");
  fixed(base+"HOSTED_WORKFLOW.yml.txt","7bf48b0dc4914ed635b3b0260dff60d34bfbe6e5",5139,"ea0bb0ae4a0a0220626635ba1b2cbfba59ac0081306394c0369d0cd5bc94c6d2");
  fixed(sourcePath,"334d1b41c01f8a74e0338d3b1cc1803709f0cec9",15148,"53eef652c9200bcb20276e26380c5d7de38a0e0022fdc04738c8c3823a57470b");
  fixed(auditPath,"489ef412f42a67c1e1b40b21eb53017dc1a12001",10533,"d7ffb0c15312a1e04d20dfd4832583f89071795ffb8e7eb432299b4773c1390f");
  fixed("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json","61ab0ed3161109baf9b6db4177fbdbc7fde962b8",8166,"868061d29d3be3709b56f0789ce899abaf2ff92a0299c122fb33af99c9091d41");
  fixed(base+"INDEPENDENT_CONTROL_REVIEW.json","8b77d2f34a01ae6ede8af079ebc43185ccf37fc3",9409,"690348c1717d722b5a8328f244d724cdf595b8fb9f4b8321c1424a9498377986");
  fixed("accepted222/ROOT_COMPONENT_ADMISSION.json","d183552e4fb8c1f66340332e659fc5e23c4b8335",12785,"979290e0e5c9a498b882ae892478c33872872061693ab42c23914eee826bf69d");
  fixed("accepted222/LEAN_VERIFICATION.redacted.json","b819820b39c6fa40743b66da8bbea4af58c9a18f",337385,"cfd220c96ffe314eee7b40ef97b92c4d08d68011eedb65aa2edba21ba44654f4");
  fixed(base+"ACTUAL_ACTIVATION.json","2a20e9046fb3b55fda672c0278592acc5120da39",43761,"3eecef0f0452fd68d8f6315a8621fe3d1d8618cc10f9d8ca8eb31398240978a4");
  for(const [key,path] of Object.entries(input.pin_paths))ck("input pin resolves whole body: "+key,samePin(pin(path),input.pins[key]));
  function textDelta(before,after,ops,label){
    let v=before;const forward=[];
    for(const op of ops){const n=v.split(op.before).length-1;forward.push({label:op.label,expected:op.count,actual:n});ck(label+" exact forward preimage "+op.label,n===op.count);v=v.split(op.before).join(op.after);}
    ck(label+" whole forward result",v===after);
    v=after;const inverse=[];
    for(const op of [...ops].reverse()){const n=v.split(op.after).length-1;inverse.push({label:op.label,expected:op.count,actual:n});ck(label+" exact inverse preimage "+op.label,n===op.count);v=v.split(op.after).join(op.before);}
    ck(label+" whole inverse result",v===before);
    inverseDetails.push({kind:"whole_text",label,groups:ops.length,forward,inverse,baseline:H.fingerprint(before),current:H.fingerprint(after),whole_forward:true,whole_inverse:v===before});
  }
  ck("exact16 runner and7 workflow groups",d.runner_operations.length===16&&d.workflow_operations.length===7);
  textDelta(old,r,d.runner_operations,"runner224");
  textDelta(ow,w,d.workflow_operations,"workflow224");
  function metadataApply(initial,delta,reverse){
    let value=JSON.parse(initial);const evidence=[];
    const get=p=>p.reduce((x,k)=>x[k],value);
    const put=(p,v)=>{if(!p.length)value=v;else get(p.slice(0,-1))[p.at(-1)]=v;};
    for(const op of reverse?[...delta.operations].reverse():delta.operations){
      const p=op.path,at=p.length?get(p.slice(0,-1)):null,key=p.at(-1);
      let valid=false;
      if(op.kind==="replace"){
        valid=eq(get(p),reverse?op.after:op.before);
        if(valid)put(p,clone(reverse?op.before:op.after));
      }else if(op.kind==="append"){
        const arr=get(p);
        valid=Array.isArray(arr)&&arr.length===(reverse?op.after_length:op.before_length);
        if(valid&&reverse)valid=eq(arr.slice(op.before_length),op.after);
        if(valid){if(reverse)arr.splice(op.before_length);else arr.push(...clone(op.after));}
      }else if(op.kind==="add"||op.kind==="remove"){
        const adding=(op.kind==="add")!==reverse;
        if(adding){valid=!own(at,key);if(valid)at[key]=clone(reverse?op.before:op.after);}
        else{valid=own(at,key)&&eq(at[key],reverse?op.after:op.before);if(valid)delete at[key];}
      }
      evidence.push({kind:op.kind,path:p,preimage_match:valid});
      if(!valid)throw Error("Metadata preimage mismatch "+JSON.stringify(p));
    }
    for(const order of [...delta.key_orders].sort((a,b)=>b.path.length-a.path.length)){
      const at=get(order.path),ks=reverse?order.before:order.after;
      if(Object.keys(at).length!==ks.length||ks.some(k=>!own(at,k)))throw Error("Metadata key order mismatch");
      put(order.path,Object.fromEntries(ks.map(k=>[k,at[k]])));
    }
    return {raw:JSON.stringify(value,null,2)+"\n",evidence};
  }
  function metadataGroup(delta,label){
    const before=raw(delta.baseline_path),after=raw(delta.current_path);
    ck(label+" exact pinned endpoints",samePin(H.fingerprint(before),delta.before)&&samePin(H.fingerprint(after),delta.after));
    const fwd=metadataApply(before,delta,false),rev=metadataApply(after,delta,true);
    ck(label+" every forward preimage",fwd.evidence.every(x=>x.preimage_match));
    ck(label+" every inverse preimage",rev.evidence.every(x=>x.preimage_match));
    ck(label+" exact whole forward",fwd.raw===after);
    ck(label+" exact whole inverse",rev.raw===before);
    inverseDetails.push({kind:"metadata",label,baseline_path:delta.baseline_path,current_path:delta.current_path,operation_count:delta.operations.length,forward:fwd.evidence,inverse:rev.evidence,whole_forward:fwd.raw===after,whole_inverse:rev.raw===before});
  }
  ck("six original metadata delta groups",d.metadata.length===6&&eq(d.metadata.map(x=>x.operations.length),[6,15,9,31,40,156]));
  d.metadata.forEach((x,n)=>metadataGroup(x,"metadata"+(n+1)));
  ck("four late accounting groups",ld.changed_metadata.length===4&&eq(ld.changed_metadata.map(x=>x.operations.length),[5,4,6,11]));
  ld.changed_metadata.forEach((x,n)=>metadataGroup(x,"late_accounting"+(n+1)));
  function functionSpan(source,name,indent,from=0,to=source.length){
    const area=source.slice(from,to),lines=area.split("\n"),prefix=" ".repeat(indent)+"def "+name+"(";
    const starts=lines.map((line,n)=>line.startsWith(prefix)?n:-1).filter(x=>x>=0);
    if(starts.length!==1)throw Error("Nonunique exact function "+name);
    const a=starts[0];let b=a+1;
    while(b<lines.length){const line=lines[b];if(line.trim()&&line.search(/\S/)<=indent)break;b++;}
    return lines.slice(a,b).join("\n");
  }
  const classStart=r.indexOf("class Run:"),classEnd=r.indexOf("\ndef validate_activation");
  const oldClassStart=old.indexOf("class Run:"),oldClassEnd=old.indexOf("\ndef validate_activation");
  for(const name of ["save","remaining","check_lease","download","native_environment","stop_group","stage","fetch_source","execute"]){
    const a=functionSpan(r,name,4,classStart,classEnd),b=functionSpan(old,name,4,oldClassStart,oldClassEnd);
    ck("unchanged whole Run."+name,a===b);engineBindings.push({name:"Run."+name,current:H.fingerprint(a),baseline:H.fingerprint(b),exact:a===b});
  }
  for(const name of ["parse_queries","emit_leaf_failure_excerpt","emit_public_admitted_evidence"]){
    const a=functionSpan(r,name,0),b=functionSpan(old,name,0);
    ck("unchanged whole "+name,a===b);engineBindings.push({name,current:H.fingerprint(a),baseline:H.fingerprint(b),exact:a===b});
  }
  ck("failure hook remains exact complete approved body",r.includes(raw("reference/SHARED_LEAF_FAILURE_EXCERPT.py").trimEnd()));
  ck("public exporter remains exact complete approved body",r.includes(raw("PUBLIC_EVIDENCE_EXPORT.py").trimEnd()));
  const limits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
  ck("all current and baseline resource envelopes exact",eq(act.limits,limits)&&eq(input.resources,limits)&&eq(js(base+"ACTIVATION.TEMPLATE.json").limits,limits));
  ck("750 total with30 finalization reserve unchanged",r.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&r.includes("FINAL_RESERVE_NS = 30 * 10**9")&&act.runner_budget_seconds===750&&input.runner_budget_seconds===750&&input.final_reserve_seconds===30);
  ck("strict compile and full audit retain no implicit/async/linter relaxation",r.includes('strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]')&&r.includes('common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]'));
  ck("measured elapsed and actual CPU overrun remain rejection predicates",r.includes('row["measured_wall_overrun"] = row["wait_elapsed_ns"] > wall_ns')&&r.includes('row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > 600')&&r.includes('for key in ("timed_out", "measured_wall_overrun", "measured_cpu_overrun", "output_limit_exceeded"):'));
  ck("allowed axioms unchanged",r.includes('ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}'));
  ck("complete ordered query matching remains mandatory",r.includes('require(observed == expected, "Ordered full-query output mismatch: " + repr(observed))')&&r.includes('require(set(values) <= ALLOWED_AXIOMS, "Unapproved axiom in actual output")'));
  ck("same-object checks after replay and audit retained",r.includes('require(fingerprint(target) == pin, "New object changed after default replay")')&&r.includes('require(fingerprint(target) == pin, "New object changed after full literal audit")'));
  ck("serial first failure and final integrity admission retained",r.includes('component["status"] = "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED"')&&r.includes('self.report["accepted_modules"] = list(prefix) if final_ok else []')&&r.includes('"THREEPASS_REJECTED_FINAL_INPUT_BINDINGS"'));
  ck("read-only provider restore never starts provider stages",!r.includes('self.stage(base + "_provider')&&!r.includes('self.stage("provider')&&r.includes('"provider_compile_count": 0, "provider_replay_count": 0,')&&r.includes('"provider_compile_or_replay": False'));
  ck("workflow exact14min job13min gate and always evidence artifact",w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13")&&w.includes("if: always()")&&w.includes("permissions: {}")&&w.includes("cancel-in-progress: false"));
  ck("workflow pinned runner and custody used exactly twice",w.split(pin("HOSTED_RUNNER.py").sha256).length-1===2&&w.includes("len(custody)==49950")&&w.includes(pin("ACCEPTED_OBJECT_IDENTITIES_50.json").sha256));
  ck("exact runner/helper/main shapes controlled by whole inverse",d.native_stage_parser_runtime_resource_helper_changes===false,d.native_stage_parser_runtime_resource_helper_changes);
  const selected=JSON.parse(r.match(/SELECTED_PROVIDERS = (\[[\s\S]*?\])\nTARGETS =/)[1]);
  const targets=JSON.parse(r.match(/TARGETS = (\[[\s\S]*?\])\nSTANDARD_PINS/)[1]);
  ck("single exact224 target and no original26 wrapper",targets.length===1&&targets[0].module===targetModule&&input.source_scope.wrapper_selected===false&&input.source_scope.generic_only===true);
  ck("source and full audit frozen pins and literal count",samePin(pin(sourcePath),{bytes:targets[0].source_pin[0],sha256:targets[0].source_pin[1],git_blob_sha1:targets[0].source_git_sha1})&&samePin(pin(auditPath),{bytes:targets[0].audit_pin[0],sha256:targets[0].audit_pin[1],git_blob_sha1:targets[0].audit_git_sha1})&&targets[0].literal_declarations===2);
  const inv=js("QUERY_INVENTORY.json");
  for(const [kind,path] of [["source",sourcePath],["audit",auditPath]]){
    const text=raw(path),commands=text.split("\n").filter(x=>x.trimStart().startsWith("#"));
    const imports=[...text.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    const ns=[...text.matchAll(/^namespace ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
    const queryNames=commands.map(x=>{const a=x.match(/^#(check|print axioms) (.+)$/);if(!a)throw Error("Unexpected source query");return[a[1]==="check"?"check":"axioms",ns[0]+"."+a[2]];});
    ck(kind+" exact four commands and imports",commands.length===4&&eq(commands,targets[0][kind+"_commands"])&&eq(imports,targets[0][kind+"_imports"])&&eq(queryNames,targets[0][kind+"_queries"]));
    ck(kind+" inventory aliases and full ordered names",eq(commands,inv[kind+"_commands"])&&eq(queryNames,inv[kind+"_queries"]));
    const ds=U.decls(text).filter(x=>x.kind==="theorem"&&!x.private);
    ck(kind+" public declaration arities13/18",eq(ds.map(x=>U.telescope(x.header).args.length),[13,18]));
  }
  ck("only admitted222 direct source import",eq(targets[0].source_imports,[provider222])&&eq(targets[0].audit_imports,[targetModule]));
  ck("source authority genuine125/15 bound without repetition",sourcePeer.status==="PASS_GENUINE_INDEPENDENT_SOURCE_REVIEW"&&sourcePeer.independent_comparisons===125&&sourcePeer.manual_assessments.length===15&&samePin(sourcePeer.candidate.source,pin(sourcePath))&&samePin(sourcePeer.candidate.audit,pin(auditPath)));
  ck("target source authority main and descriptor bound",targets[0].source_review_blob===pin("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json").git_blob_sha1&&targets[0].source_peer_descriptor===pin("reference/source_peer/PEER_COMPLETE.json").git_blob_sha1&&targets[0].source_peer_readback===pin("reference/source_peer/PEER_READBACK.json").git_blob_sha1);
  ck("baseline genuine current control authority reused",baselinePeer.status==="PASS_CURRENT_DISABLED_CONTROLS_FRESH_ROOT_ACTIVATION_REQUIRED"&&input.reused_control_baseline.peer_comparisons===566&&input.reused_control_baseline.peer_assessments===10);
  ck("baseline exact actual222 admission and native gate sequence",admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&admission.module===provider222&&admission.native.run_id===52503097449&&eq(admission.actual_gate_commands.map(x=>[x.kind,x.returncode]),[["compile",0],["default_replay",0],["full_literal_audit",0]]));
  ck("baseline consumed activation matches actual222 run head",js(base+"ACTUAL_ACTIVATION.json").enabled===true&&js(base+"ACTUAL_ACTIVATION.json").task.agentNumber===516&&admission.native.head==="b8e8219079d1c6f20bd2855070ee3d89dce6c500");
  ck("all50 identities unique",ids.objects.length===50&&new Set(ids.objects.map(x=>x.module)).size===50);
  ck("all48 carriers and fixed selection unique",manifest.objects.length===48&&selected.length===48&&new Set(selected).size===48);
  for(let n=0;n<49;n++)ck("prior identity row exact "+oldids.objects[n].module,eq(ids.objects[n],oldids.objects[n]));
  for(let n=0;n<47;n++)ck("prior carrier row exact "+oldmanifest.objects[n].module,eq(manifest.objects[n],oldmanifest.objects[n]));
  for(const [name,imports] of Object.entries(oldgraph.accepted_imports))ck("prior graph row exact "+name,eq(graph.accepted_imports[name],imports)&&eq(manifest.accepted_imports[name],imports));
  ck("only new222 identity and carrier appended",ids.objects.at(-1).module===provider222&&manifest.objects.at(-1).module===provider222&&selected.at(-1)===provider222);
  ck("all closure graphs equal and exactly selected48",eq(graph.accepted_imports,manifest.accepted_imports)&&eq(selected,graph.topological_order)&&eq(selected,input.provider_selection.selected48)&&eq([...Object.keys(graph.accepted_imports)].sort(),[...selected].sort()));
  const reached=new Set(),active=new Set();
  function visit(n){if(n==="Std")return;if(active.has(n))throw Error("Cyclic graph");if(reached.has(n))return;if(!own(graph.accepted_imports,n))throw Error("Unresolved import "+n);active.add(n);for(const x of graph.accepted_imports[n])visit(x);active.delete(n);reached.add(n);}
  targets[0].source_imports.forEach(visit);
  ck("exact minimal target-reachable48 provider cone",reached.size===48&&selected.every(x=>reached.has(x)));
  const rank=Object.fromEntries(selected.map((x,n)=>[x,n]));
  ck("all48 topological entries ordered",selected.every(n=>graph.accepted_imports[n].every(x=>x==="Std"||rank[x]<rank[n])));
  ck("target never supplied as an admitted provider",!selected.includes(targetModule)&&!ids.objects.some(x=>x.module===targetModule));
  const byId=Object.fromEntries(ids.objects.map(x=>[x.module,x]));
  for(const row of manifest.objects)ck("selected original object identity retained "+row.module,
    byId[row.module].binding_match===true&&byId[row.module].symlink===false&&samePin(byId[row.module],row.expected_object)&&byId[row.module].permissions===row.expected_object.permissions);
  ck("99 exact parts and92236968 raw object bytes",manifest.objects.reduce((n,x)=>n+x.parts.length,0)===99&&selected.reduce((n,x)=>n+byId[x].bytes,0)===92236968&&graph.encoded_parts===99&&graph.total_object_bytes===92236968);
  const newId=ids.objects.at(-1),newCarrier=manifest.objects.at(-1);
  ck("new222 original object equals admission and transport",samePin(newId,admission.actual_generated_object)&&samePin(newId,transport.original_object)&&eq(newCarrier.expected_object,{module:provider222,...admission.actual_generated_object})&&transport.original_native_run_id===52503097449&&transport.verified_roundtrip===true);
  ck("new222 no fresh physical presence asserted",newId.exists===null&&newId.resolved_path===null&&newId.unchanged_during_read===null&&input.provider_selection.current_physical_presence_claimed===false);
  ck("new222 four encoded parts retain exact transport order",newCarrier.encoding==="base64"&&newCarrier.parts.length===4&&eq(newCarrier.parts.map(({commit,...x})=>x),transport.parts)&&newCarrier.parts.every(x=>x.commit==="e644df5aa1f5fc0542142c1ee1bcdc069cd9be09"));
  ck("new222 admission and opaque raw receipt exactly bound",samePin(newCarrier.admission,pin("accepted222/ROOT_COMPONENT_ADMISSION.json"))&&samePin(newCarrier.admission.actual_receipt,pin("accepted222/LEAN_VERIFICATION.redacted.json"))&&samePin(newCarrier.provenance.transport,pin("accepted222/OBJECT_TRANSPORT.json")));
  ck("new222 source and audit equal admitted originals",pin("accepted222/source/OneEightLow111FifteenThirteenMatchedAdvance.lean.txt").git_blob_sha1===admission.exact_source&&pin("accepted222/source/OneEightLow111FifteenThirteenMatchedAdvanceAudit.lean.txt").git_blob_sha1===admission.exact_audit);
  ck("new222 actual direct imports retained",eq([...raw("accepted222/source/OneEightLow111FifteenThirteenMatchedAdvance.lean.txt").matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),graph.accepted_imports[provider222]));
  const joins=js("COUNT_JOIN_EVIDENCE.json");
  ck("six live joins exactly50/48/48/48/48/48",eq(joins.counts,{historical:50,selected:48,carriers:48,restored:48,finalized:48,authority:48}));
  for(const g of joins.gates)ck("count gate actual line "+g.name,r.split("\n")[g.line-1]===g.text&&g.text.includes(g.selector)&&r.includes(g.text));
  ck("disabled current797 exact owner guard",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797 and')&&!r.includes('task["owner"] == "bowen" and task["agentNumber"] == 516 and')&&act.required_actual_actor.owner==="bowen"&&act.required_actual_actor.agentNumber===797);
  ck("fresh task/fence/expiry and approval all unset",act.enabled===false&&act.activation_id===null&&act.approved_preparation_commit===null&&act.current_control_review_pin===null&&act.approved_task_id===null&&act.task===null&&act.required_actual_actor.task===null&&act.required_actual_actor.fence===null&&act.required_actual_actor.expiresAt===null&&Object.values(input.authority).every(x=>x===null));
  ck("same current fence/status/task/expiry validations retained",r.includes('task["taskId"] == activation["approved_task_id"] and task["status"] == "active" and')&&r.includes('task["resultEventId"] is None')&&r.includes('isinstance(task["fence"], int) and not isinstance(task["fence"], bool) and task["fence"] >= 1')&&r.includes('int(time.time() * 1000) < task["expiresAt"]')&&r.includes('int(time.time() * 1000) < self.activation["task"]["expiresAt"]'));
  ck("fresh deduplication flags remain unset",act.deduplication.selected_target_scope_checked===false&&act.deduplication.no_other_selected_target_launch_active===false&&act.deduplication.no_observed_selected_target_acceptance===false&&act.deduplication.old70705_unknown_not_reinterpreted===true);
  ck("all recorded preparation execution remains0",Object.values(input.execution).every(x=>x===0));
  ck("operative accounting remains unresolved with permanent unknown",act.prior_accounting.prior_consumed_seconds===null&&act.prior_accounting.all_column50_seconds===null&&act.prior_accounting.all_column50_known_lower_bound_seconds===null&&act.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&act.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
  ck("current5553 lower bound is observation only",observation.known_lower_bound_seconds==="5553.3050077439926"&&observation.exact_total_seconds===null&&observation.old70705==="INTERRUPTED_UNKNOWN"&&observation.unknown_remainder==="UNQUANTIFIED"&&observation.fresh_activation_ledger===null&&eq(observation,input.accounting)&&eq(observation,history.latest_observation)&&eq(observation,act.latest_root_accounting_observation));
  const scale=13;
  const decimal=s=>{const [a,b=""]=s.split(".");if(b.length>scale)throw Error("Unexpected decimal precision");return BigInt(a)*10n**BigInt(scale)+BigInt(b.padEnd(scale,"0"));};
  ck("late225/226 exact decimal sum once",decimal(late.actual_added_seconds)===decimal("18.644550882")+decimal("25.799398720")&&decimal(late.new_known_lower_bound_seconds)===decimal(late.prior_known_lower_bound_seconds)+decimal(late.actual_added_seconds)&&late.already_counted_once===true);
  for(const e of late.components){
    const path="reference/history/ROOT_COMPONENT_ADMISSION_"+e.scope+".json",a=js(path);
    ck("whole actual closed admission and cost "+e.scope,samePin(pin(path),e.admission)&&a.cost.actual_whole_wrapper_seconds===e.seconds&&e.seconds===e.actual_added_seconds&&a.native.run_id===e.run_id&&e.already_counted_once===true&&e.math_object_selected_for224===false);
  }
  ck("all prior history events retained exact",eq(history.events.slice(0,oldhistory.events.length),oldhistory.events)&&history.original153_unchanged===true&&history.raw_native_receipts_reserialized===false);
  ck("prior activation evidence retained exact",eq(act.prior_accounting.historical_evidence.slice(0,js(base+"ACTIVATION.TEMPLATE.json").prior_accounting.historical_evidence.length),js(base+"ACTIVATION.TEMPLATE.json").prior_accounting.historical_evidence));
  ck("late event appended once to each current ledger view",history.events.filter(x=>eq(x,late)).length===1&&act.prior_accounting.historical_evidence.filter(x=>eq(x,late)).length===1&&eq(observation.late_closed_event,late));
  ck("old215 count failure and lost unpublished224 remain explicit",history.original215_count_failure_retained===true&&js("RUNTIME_RESET_RECOVERY.json").lost_partial_bodies_reconstructed_or_claimed_exact===false&&js("RUNTIME_RESET_RECOVERY.json").native_started===false);
  ck("author reserve-selector correction retained without candidate edits",raw("AUTHOR_DATA_OBSERVER_HISTORY.json").includes("FINAL_RESERVE_NS = 30 * 10**9")&&js("AUTHOR_DATA_REPORT.json").candidate_control_source_changes_for_observer===0&&js("AUTHOR_DATA_REPORT.json").total_unique_comparisons===407);
  ck("source review and author407 are not current reviewer authority",input.reused_source_peer.rerun===false&&js("AUTHOR_DATA_REPORT.json").independent_control_peer_pending===true&&act.current_control_review_pin===null);
  ck("charge scope and optional transport are not claimed zero",r.includes('"From bootstrap monotonic start to this observation; final JSON write and artifact upload excluded"')&&r.includes("Optional post-finalization transport; original receipt and charge scope unchanged."));
  return {schema:"p196-cap-independent-current224-control-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,inverseDetails,engineBindings,counts:{candidate_texts:81,runner_groups:16,workflow_groups:7,metadata_groups:6,metadata_operations:257,late_metadata_groups:4,late_metadata_operations:26,providers:48,identities:50,encoded_parts:99,total_provider_bytes:92236968,source_queries:4,audit_queries:4,full_literals:2},execution:{current_data_only:1,author407:0,source_peer125:0,baseline_peer566:0,controller:0,helper:0,native:0,provider:0,physical_probe:0,raw_native_receipt_parse:0}};
}
