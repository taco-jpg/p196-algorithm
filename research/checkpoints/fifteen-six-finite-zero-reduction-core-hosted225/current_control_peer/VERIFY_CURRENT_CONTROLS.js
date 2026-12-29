function verifySole225CurrentControls(files, carrier, descriptor, readback, H) {
  const checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const fp=s=>H.fingerprint(s);
  const pickPin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode||"100644"});
  const parse=p=>{if(/LEAN_VERIFICATION/.test(p))throw Error("Raw native receipt parsing forbidden");return JSON.parse(files[p]);};
  const runner=files["HOSTED_RUNNER.py"],oldRunner=files["reference/baseline223/HOSTED_RUNNER.py"];
  const workflow=files["HOSTED_WORKFLOW.yml.txt"],oldWorkflow=files["reference/baseline223/HOSTED_WORKFLOW.yml.txt"];
  const delta=parse("EXACT_CONTROLLER_DELTA.json");
  const input=parse("INPUT_BINDINGS.json"),template=parse("ACTIVATION.TEMPLATE.json");
  const identities=parse("ACCEPTED_OBJECT_IDENTITIES_52.json"),oldIdentities=parse("reference/baseline223/ACCEPTED_OBJECT_IDENTITIES_50.json");
  const closed=parse("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldClosed=parse("reference/baseline223/CLOSED_ACCEPTED_OBJECT_MANIFEST.json");
  const graph=parse("SOURCE_IMPORT_CLOSURE.json"),oldGraph=parse("reference/baseline223/SOURCE_IMPORT_CLOSURE.json");
  const count=s=>s.split("\n").length;
  const imports=s=>[...s.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]);
  const queryCommands=s=>[...s.matchAll(/^#(?:check|print axioms)\s+\S+$/gm)].map(m=>m[0]);
  const queryEvents=s=>{const ns=/^namespace\s+(\S+)$/m.exec(s)[1];return queryCommands(s).map(line=>{const match=/^#(check|print axioms)\s+(\S+)$/.exec(line);return[match[1]==="check"?"check":"axioms",ns+"."+match[2]];});};
  const currentPaths=Object.keys(files);
  check("exact69 current bodies",currentPaths.length===69&&eq(currentPaths.sort(),Object.keys(carrier.manifest).sort()));
  for(const path of currentPaths){
    const current=fp(files[path]);
    check("whole current body "+path,eq(current,pickPin(carrier.manifest[path])),current);
    const found=readback.rows.filter(x=>x.path===path);
    check("complete published member readback "+path,found.length===1&&(found[0].whole_readback===true||(found[0].existing_immutable_body===true&&found[0].whole_current_carrier_binding===true))&&eq(current,pickPin(found[0])));
  }
  for(const [path,pin] of Object.entries(descriptor.operative))check("descriptor operative pin "+path,eq(fp(files[path]),pickPin(pin)));
  check("executed223 exact runner",fp(oldRunner).git_blob_sha1==="d9cd8a455ee43463473f9e0655d5d429edcc7f70");
  check("executed223 exact workflow",fp(oldWorkflow).git_blob_sha1==="bea3b1231fe1a2bae2f4c136e94d798c07d62f5f");
  check("current225 exact runner",fp(runner).git_blob_sha1==="d4b8f7603303e39eecd51f563da3a0edaa954ea5");
  check("current225 exact workflow",fp(workflow).git_blob_sha1==="1f78f312d3e79b380ef0fec0c283eb5410d4f6d1");
  const inverseEvidence=[];
  function exactReplacements(before,after,operations,label){
    let forward=before;
    for(let i=0;i<operations.length;i++){
      const o=operations[i],hits=forward.split(o.before).length-1;
      check(label+" forward occurrence "+o.label,hits===o.count);
      if(hits!==o.count)throw Error("Forward occurrence "+label+"/"+o.label);
      forward=forward.split(o.before).join(o.after);
    }
    check(label+" whole forward exact",forward===after);
    let reverse=after;
    for(const o of [...operations].reverse()){
      const hits=reverse.split(o.after).length-1;
      check(label+" inverse occurrence "+o.label,hits===o.count);
      if(hits!==o.count)throw Error("Inverse occurrence "+label+"/"+o.label);
      reverse=reverse.split(o.after).join(o.before);
    }
    check(label+" whole inverse exact",reverse===before);
    inverseEvidence.push({label,operations:operations.length,before:fp(before),after:fp(after),whole_forward:forward===after,whole_inverse:reverse===before});
  }
  check("exact16 runner delta groups",delta.runner_operations.length===16);
  check("exact7 workflow delta groups",delta.workflow_operations.length===7);
  exactReplacements(oldRunner,runner,delta.runner_operations,"runner");
  exactReplacements(oldWorkflow,workflow,delta.workflow_operations,"workflow");
  function applyMetadata(raw,d,reverse){
    let root=JSON.parse(raw);
    const get=path=>path.reduce((v,k)=>v[k],root);
    const copy=v=>JSON.parse(JSON.stringify(v));
    const set=(path,v)=>{if(!path.length)root=v;else get(path.slice(0,-1))[path[path.length-1]]=v;};
    const ops=reverse?[...d.operations].reverse():d.operations;
    for(const o of ops){
      const got=get(o.path);
      if(o.kind==="replace"){
        const previous=reverse?o.after:o.before,next=reverse?o.before:o.after;
        if(!eq(got,previous))throw Error("Metadata replacement preimage "+JSON.stringify(o.path));
        set(o.path,copy(next));
      }else if(o.kind==="append"){
        if(!Array.isArray(got)||got.length!==(reverse?o.after_length:o.before_length))throw Error("Metadata append length");
        if(reverse){if(!eq(got.slice(o.before_length),o.after))throw Error("Metadata append tail");got.splice(o.before_length);}
        else got.push(...copy(o.after));
      }else{
        const parent=get(o.path.slice(0,-1)),key=o.path[o.path.length-1],adding=(o.kind==="add")!==reverse;
        if(adding){if(Object.hasOwn(parent,key))throw Error("Metadata existing add key");parent[key]=copy(reverse?o.before:o.after);}
        else{if(!eq(parent[key],reverse?o.after:o.before))throw Error("Metadata remove preimage");delete parent[key];}
      }
    }
    for(const order of [...d.key_orders].sort((a,b)=>b.path.length-a.path.length)){
      const value=get(order.path),keys=reverse?order.before:order.after;
      if(Object.keys(value).length!==keys.length||keys.some(k=>!Object.hasOwn(value,k)))throw Error("Metadata key order");
      set(order.path,Object.fromEntries(keys.map(k=>[k,value[k]])));
    }
    return JSON.stringify(root,null,2)+"\n";
  }
  check("exact9 metadata delta groups",delta.metadata_operations.length===9);
  check("exact409 metadata operations",delta.metadata_operations.reduce((n,x)=>n+x.operations.length,0)===409);
  for(const d of delta.metadata_operations){
    const before=files[d.before_path],after=files[d.path];
    check("metadata preimage full pin "+d.path,eq(fp(before),d.before));
    check("metadata successor full pin "+d.path,eq(fp(after),d.after));
    const forward=applyMetadata(before,d,false),reverse=applyMetadata(after,d,true);
    check("metadata whole forward "+d.path,forward===after);
    check("metadata whole inverse "+d.path,reverse===before);
    inverseEvidence.push({label:d.path,operations:d.operations.length,before:fp(before),after:fp(after),whole_forward:forward===after,whole_inverse:reverse===before});
  }
  const parseAssignment=(text,name)=>{
    const start=text.indexOf(name+" = ");if(start<0)throw Error("Missing data assignment "+name);
    let at=start+name.length+3;while(/\s/.test(text[at]))at++;
    const begin=at,stack=[],quote=null;
    let quoted=false,escaped=false;
    for(;at<text.length;at++){
      const c=text[at];
      if(quoted){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;continue;}
      if(c==='"'){quoted=true;continue;}
      if(c==="["||c==="{")stack.push(c);else if(c==="]"||c==="}"){stack.pop();if(!stack.length)return JSON.parse(text.slice(begin,at+1));}
    }throw Error("Unclosed data assignment "+name);
  };
  const selected=parseAssignment(runner,"SELECTED_PROVIDERS"),oldSelected=parseAssignment(oldRunner,"SELECTED_PROVIDERS");
  const targets=parseAssignment(runner,"TARGETS"),oldTargets=parseAssignment(oldRunner,"TARGETS");
  check("sole exact target",targets.length===1&&targets[0].module==="OneEightLow111FifteenSixFiniteZeroReduction");
  check("exact target data across controller bindings",eq(targets,input.ordered_targets)&&eq(targets,descriptor.targets));
  check("old223 target excluded from target work",oldTargets[0].module==="OneEightLow111TripleNineFiniteRun"&&!targets.some(x=>x.module===oldTargets[0].module));
  check("exact36 selected providers",selected.length===36&&new Set(selected).size===36);
  check("old34 provider selection unchanged",eq(selected.slice(0,34),oldSelected));
  check("only221 and223 appended",eq(selected.slice(34),["OneEightLow111FifteenSixReduction","OneEightLow111TripleNineFiniteRun"]));
  check("all52 identities retained",identities.objects.length===52&&new Set(identities.objects.map(x=>x.module)).size===52);
  for(let n=0;n<50;n++)check("unchanged historical identity "+oldIdentities.objects[n].module,eq(identities.objects[n],oldIdentities.objects[n]));
  check("all36 carrier rows selected",closed.objects.length===36&&eq(closed.objects.map(x=>x.module),selected));
  for(let n=0;n<34;n++)check("unchanged prior carrier "+oldClosed.objects[n].module,eq(closed.objects[n],oldClosed.objects[n]));
  check("52 identity whole pin in closed manifest",closed.physical_custody_sha256===fp(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256);
  check("closed target order exact",eq(closed.target_order,targets.map(x=>x.module)));
  check("complete disabled closure",closed.complete===true&&closed.activation_enabled===false&&eq(closed.unresolved,[]));
  const byIdentity=Object.fromEntries(identities.objects.map(x=>[x.module,x]));
  for(const row of closed.objects){
    const old=byIdentity[row.module],raw=row.expected_object;
    check("selected exact admitted raw identity "+row.module,old&&old.binding_match===true&&old.symlink===false&&["bytes","sha256","git_blob_sha1"].every(k=>old[k]===raw[k]));
    check("selected object bounded and originally permissioned "+row.module,old.bytes>0&&old.bytes<=67108864&&old.permissions===420);
    check("selected retained admission "+row.module,typeof row.admission==="object"&&Object.keys(row.admission).length>0);
    for(let j=0;j<row.parts.length;j++){
      const p=row.parts[j];
      check("pinned encoded carrier "+row.module+"/"+(j+1),/^[a-f0-9]{40}$/.test(p.commit)&&/^[a-f0-9]{40}$/.test(p.git_blob_sha1)&&/^[a-f0-9]{64}$/.test(p.sha256)&&p.bytes>0&&p.bytes<=134217728&&/^[A-Za-z0-9_./-]+$/.test(p.path)&&!p.path.startsWith("/")&&!p.path.split("/").includes(".."));
    }
  }
  check("exact66 encoded parts",closed.objects.reduce((n,x)=>n+x.parts.length,0)===66);
  check("exact79280168 selected raw bytes",closed.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===79280168);

  check("same accepted import graph in both manifests",eq(graph.accepted_imports,closed.accepted_imports));
  check("topological selection exact",eq(graph.topological_order,selected));
  check("minimal source direct imports",eq(graph.direct_imports,targets[0].source_imports));
  for(const [module,deps] of Object.entries(oldGraph.accepted_imports))check("unchanged accepted dependency edge "+module,eq(graph.accepted_imports[module],deps));
  for(const n of [221,223]){
    const module=n===221?"OneEightLow111FifteenSixReduction":"OneEightLow111TripleNineFiniteRun";
    const source=files["accepted"+n+"/source/"+module+".lean.txt"];
    check("new provider actual source import edge "+n,eq(graph.accepted_imports[module],imports(source)));
  }
  let acyclic=true;const visiting=new Set(),visited=new Set();
  function visit(name){
    if(name==="Std")return;
    if(visiting.has(name)){acyclic=false;return;}
    if(visited.has(name))return;
    const deps=graph.accepted_imports[name];if(!Array.isArray(deps))throw Error("Missing exact dependency "+name);
    visiting.add(name);for(const dep of deps)visit(dep);visiting.delete(name);visited.add(name);
  }
  for(const dep of targets[0].source_imports)visit(dep);
  check("acyclic gap-free complete36 reachable closure",acyclic&&visited.size===36&&selected.every(n=>visited.has(n)));
  const pos=new Map(selected.map((x,i)=>[x,i]));
  for(const n of selected)check("provider topological order "+n,graph.accepted_imports[n].every(x=>x==="Std"||pos.get(x)<pos.get(n)));
  check("no new target used as accepted provider",!selected.includes(targets[0].module)&&!identities.objects.some(x=>x.module===targets[0].module));
  const sourcePath="source/OneEightLow111FifteenSixFiniteZeroReduction.lean.txt";
  const auditPath="source/OneEightLow111FifteenSixFiniteZeroReductionAudit.lean.txt";
  const source=files[sourcePath],audit=files[auditPath],target=targets[0];
  check("complete unchanged225 source",fp(source).git_blob_sha1==="eafec4b7ab1ac6832338f1ef6ce59ed361f901e6"&&eq([fp(source).bytes,fp(source).sha256],target.source_pin)&&fp(source).git_blob_sha1===target.source_git_sha1);
  check("complete unchanged225 full literal audit",fp(audit).git_blob_sha1==="9e0bfce7ea25132c960e441ca4e5b30a0345425b"&&eq([fp(audit).bytes,fp(audit).sha256],target.audit_pin)&&fp(audit).git_blob_sha1===target.audit_git_sha1);
  check("source exact direct imports",eq(imports(source),target.source_imports));
  check("audit exact direct import",eq(imports(audit),target.audit_imports));
  check("source exact2 command inventory",eq(queryCommands(source),target.source_commands)&&target.source_commands.length===2);
  check("source exact2 qualified outputs",eq(queryEvents(source),target.source_queries));
  check("audit exact2 command inventory",eq(queryCommands(audit),target.audit_commands)&&target.audit_commands.length===2);
  check("audit exact2 qualified outputs",eq(queryEvents(audit),target.audit_queries));
  const inventory=parse("QUERY_INVENTORY.json");
  for(const k of ["source_commands","audit_commands","source_queries","audit_queries"])check("inventory bound to target "+k,eq(inventory[k],target[k]));
  check("source original18 scope",eq(inventory.public_arities,[18])&&eq(inventory.full_literal_arities,[18])&&inventory.literal_declarations===1&&target.literal_declarations===1);
  check("only4 outputs and no wrapper",inventory.total_outputs===4&&inventory.source_checks===1&&inventory.source_axioms===1&&inventory.audit_checks===1&&inventory.audit_axioms===1&&inventory.wrapper_selected===false&&input.source_scope.wrapper_selected===false);
  check("accepted223 examples not rebuilt",inventory.accepted223_examples_recompiled===false&&input.source_scope.accepted223_examples_recompiled===false);
  const sourcePeer=parse("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json");
  check("genuine225 source authority whole pin",fp(files["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1==="5786e4f00eddd5fab152221d6e6294e954139011");
  check("genuine225 source137 comparisons retained",sourcePeer.status==="PASS_SOURCE_ONLY_NATIVE_PENDING"&&sourcePeer.independent_current_comparisons.passed===137&&sourcePeer.independent_current_comparisons.failed===0);
  check("source peer descriptor retained",fp(files["reference/source_peer/PEER_COMPLETE.json"]).git_blob_sha1==="88d031d1ba82066958eb124262d03c183bad1a13");
  check("source peer readback retained",fp(files["reference/source_peer/PEER_READBACK.json"]).git_blob_sha1==="125d9aaf043a9911cf4115a3ada8c796f3e32ea5");
  const baselinePeer=parse("reference/baseline223/INDEPENDENT_CONTROL_REVIEW.json");
  check("genuine actual223 control peer whole pin",fp(files["reference/baseline223/INDEPENDENT_CONTROL_REVIEW.json"]).git_blob_sha1==="68b6cb46140a22324358bc485ce0ce3d54668234");
  check("actual223 current control558 evidence reused",baselinePeer.status==="PASS_CURRENT_DISABLED_CONTROLS_ROOT_FRESH_AUTHORITY_REQUIRED"&&baselinePeer.independent_comparisons.passed===558&&baselinePeer.independent_comparisons.failed===0);
  for(const [key,path] of Object.entries(input.pin_paths)){
    check("current input exact pin "+key,typeof files[path]==="string"&&eq(fp(files[path]),pickPin(input.pins[key])));
  }
  for(const n of [221,223]){
    const prefix="accepted"+n+"/",admission=parse(prefix+"ROOT_COMPONENT_ADMISSION.json");
    const transport=parse(prefix+"OBJECT_TRANSPORT.json"),row=closed.objects.find(x=>x.module===admission.module);
    const id=byIdentity[admission.module];
    check("real provider"+n+" admission complete three gates",admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&admission.actual_gate_commands.length===3&&admission.actual_gate_commands.every(x=>x.returncode===0));
    check("provider"+n+" exact original admitted object",["bytes","sha256","git_blob_sha1","permissions"].every(k=>admission.actual_generated_object[k]===id[k]&&transport.original_object[k]===id[k]));
    check("provider"+n+" actual source unchanged",admission.exact_source===fp(files[prefix+"source/"+admission.module+".lean.txt"]).git_blob_sha1);
    check("provider"+n+" actual full audit unchanged",admission.exact_audit===fp(files[prefix+"source/"+admission.module+"Audit.lean.txt"]).git_blob_sha1);
    check("provider"+n+" whole admission pointer exact",eq(pickPin(row.admission),fp(files[prefix+"ROOT_COMPONENT_ADMISSION.json"])));
    check("provider"+n+" opaque raw native receipt exact",eq(pickPin(row.admission.actual_receipt),fp(files[prefix+"LEAN_VERIFICATION.redacted.json"])));
    check("provider"+n+" complete transport manifest exact",eq(pickPin(row.provenance.transport),fp(files[prefix+"OBJECT_TRANSPORT.json"])));
    check("provider"+n+" actual transport object matches closed manifest",["bytes","sha256","git_blob_sha1","permissions"].every(k=>row.expected_object[k]===transport.original_object[k]));
    check("provider"+n+" carrier count and run identity",row.parts.length===transport.parts.length&&transport.original_native_run_id===admission.native.run_id&&row.provenance.native_run_id===admission.native.run_id);
    for(let j=0;j<row.parts.length;j++){
      const {commit,...part}=row.parts[j];
      check("provider"+n+" exact original encoded part "+(j+1),eq(part,transport.parts[j])&&commit===row.admission.commit);
    }
    check("provider"+n+" no new restore/native inference",row.provenance.original48_member===false&&id.exists===null&&id.unchanged_during_read===null);
  }
  const oldActivation=parse("reference/baseline223/ACTUAL_ACTIVATION.json");
  check("actual223 historical activation retained",fp(files["reference/baseline223/ACTUAL_ACTIVATION.json"]).git_blob_sha1==="09a471daea333b5d99fa05057254d7cadd8a6b97");
  check("historical516 activation exact accepted baseline",oldActivation.enabled===true&&oldActivation.task.agentNumber===516&&oldActivation.approved_runner_sha256===fp(oldRunner).sha256&&oldActivation.approved_workflow_sha256===fp(oldWorkflow).sha256);
  const actor=parse("ROOT_CURRENT_ACTOR_REQUIREMENT.json");
  check("only exact current797 ownership required",actor.owner==="bowen"&&actor.current_actual_owner===797&&actor.historical_owner===516&&actor.task===null&&actor.native_authority===false);
  check("runner exact797 current guard",runner.includes('task["owner"] == "bowen" and task["agentNumber"] == 797 and')&&!runner.includes('task["agentNumber"] == 516'));
  const actorDelta=delta.runner_operations.filter(x=>x.label==="actual_successor797_guard");
  check("one precise current guard replacement",actorDelta.length===1&&actorDelta[0].count===1&&actorDelta[0].before==='task["owner"] == "bowen" and task["agentNumber"] == 516 and'&&actorDelta[0].after==='task["owner"] == "bowen" and task["agentNumber"] == 797 and');
  for(const [name,value] of [["input",input.required_actual_actor],["template",template.required_actual_actor],["descriptor",descriptor.required_current_actor]]){
    check(name+" exact797 and unset fresh fields",value.owner==="bowen"&&value.agentNumber===797&&(value.task===null||value.actual_task===null)&&value.fence===null&&value.expiresAt===null);
  }
  check("disabled fresh template",template.enabled===false&&template.activation_id===null&&template.approved_preparation_commit===null&&template.approved_task_id===null&&template.task===null&&template.current_control_review_pin===null);
  check("all operative fresh authority fields null",Object.values(input.authority).every(x=>x===null)&&Object.values(descriptor.authority).every(x=>x===null));
  check("fresh dedup remains required",template.deduplication.no_other_selected_target_launch_active===false&&template.deduplication.no_observed_selected_target_acceptance===false&&template.deduplication.selected_target_scope_checked===false&&template.deduplication.old70705_unknown_not_reinterpreted===true);
  check("current exact runner/workflow in template",template.approved_runner_sha256===fp(runner).sha256&&template.approved_workflow_sha256===fp(workflow).sha256);
  check("current closed and identity template bindings",eq(template.closed_manifest_pin,[fp(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fp(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256])&&template.physical_custody_sha256===fp(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256);

  const counts=parse("COUNT_JOIN_EVIDENCE.json"),wanted={historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36};
  check("all6 live counts current",eq(counts.counts,wanted)&&eq(input.count_joins,wanted));
  check("count evidence totals bound",counts.encoded_parts===66&&counts.total_object_bytes===79280168);
  const runnerLines=runner.split("\n");
  for(const gate of counts.gates)check("live current count gate "+gate.name,gate.count===wanted[gate.name]&&runnerLines[gate.line-1]===gate.text&&runner.includes(gate.selector));
  check("activation provider mode exact36 no repeats",eq(template.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:36,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
  const stableFunctions=["parse_queries","save","remaining","check_lease","download","native_environment","stop_group","stage","fetch_source","execute","emit_leaf_failure_excerpt","emit_public_admitted_evidence"];
  function functionBody(text,name){
    if(!["parse_queries","emit_leaf_failure_excerpt","emit_public_admitted_evidence"].includes(name)){const a=text.indexOf("class Run:");const b=text.indexOf("\ndef validate_activation(",a);text=text.slice(a,b);}
    const starts=[...text.matchAll(/^( *)def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)];
    const matches=starts.filter(m=>m[2]===name);if(matches.length!==1)throw Error("Unique Python function "+name);
    const begin=matches[0],indent=begin[1].length;let end=text.length;
    for(const m of starts)if(m.index>begin.index&&m[1].length<=indent){end=m.index;break;}
    for(const m of text.matchAll(/^(?:class |if __name__)/gm))if(m.index>begin.index&&m.index<end)end=m.index;
    return text.slice(begin.index,end).trimEnd();
  }
  const functionBindings=[];
  for(const name of stableFunctions){const old=functionBody(oldRunner,name),current=functionBody(runner,name);check("whole unchanged execution function "+name,old===current);functionBindings.push({name,...fp(current),whole_equal:old===current});}
  check("approved failure hook exact original",fp(files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7"&&runner.includes(files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"].trim()));
  check("approved evidence helper exact included",runner.includes(files["PUBLIC_EVIDENCE_EXPORT.py"].trim()));
  const oldTemplate=parse("reference/baseline223/ACTIVATION.TEMPLATE.json"),oldInput=parse("reference/baseline223/INPUT_BINDINGS.json");
  check("approved evidence helper full metadata unchanged",eq(template.approved_public_evidence_helper,oldTemplate.approved_public_evidence_helper));
  check("runtime full declared profile unchanged",eq(input.runtime,oldInput.runtime));
  check("all resource limits unchanged",eq(input.resources,oldInput.resources)&&eq(template.limits,oldTemplate.limits)&&eq(input.resources,template.limits));
  check("bounded600 envelope remains exact",input.resources.cpu_seconds===600&&input.resources.wall_seconds===600&&input.resources.cpu_count===1&&input.resources.memory_bytes===8589934592&&input.resources.stack_bytes===67108864&&input.resources.output_file_bytes===67108864);
  check("whole wrapper budget and final reserve unchanged",input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14&&template.runner_budget_seconds===750&&workflow.includes("timeout-minutes: 14"));
  check("standard1471 full map exact",fp(files["STANDARD_LIBRARY_PINS.json"]).git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"&&parse("STANDARD_LIBRARY_PINS.json").files.length===1471);
  check("expected1476 runtime scope",input.runtime.standard_objects===1471&&input.runtime.native_runtime_records===5&&input.runtime.provider_stage_reruns===0);

  const tokens=[
    'require(int(time.time() * 1000) < self.activation["task"]["expiresAt"]',
    'isinstance(task["fence"], int) and not isinstance(task["fence"], bool) and task["fence"] >= 1',
    'task["taskId"] == activation["approved_task_id"] and task["status"] == "active"',
    'task["resultEventId"] is None',
    'require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1"',
    'resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
    'row["measured_wall_overrun"] = row["wait_elapsed_ns"] > wall_ns',
    'row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > 600',
    'for key in ("timed_out", "measured_wall_overrun", "measured_cpu_overrun", "output_limit_exceeded")',
    'require(observed == expected, "Ordered full-query output mismatch: "',
    'require(set(values) <= ALLOWED_AXIOMS, "Unapproved axiom in actual output")',
    'strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]',
    'self.stage(base + "_compile", "leaf", "compile"',
    'self.stage(base + "_default_same_object_replay", "leaf", "default_replay"',
    'self.stage(base + "_full_literal_audit", "leaf", "full_literal_audit"',
    '[str(checker), module], source_root, env,',
    'require(fingerprint(target) == pin, "New object changed after default replay")',
    'require(fingerprint(target) == pin, "New object changed after full literal audit")',
    'component["status"] = "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED"',
    'self.report["accepted_modules"] = list(prefix) if final_ok else []',
    'self.report["canonical_pool_admission"] = False',
    'failure["status"] = "FAILED_PREACTIVATION_NO_NATIVE"',
    'exact_write(evidence / "control/ACTIVATION_CONSUMED.json",',
    'complete = run.finalize()'
  ];
  for(const token of tokens)check("unchanged critical runtime gate "+token,runner.includes(token)&&oldRunner.includes(token));
  check("provider verification limited to restoration",runner.includes('"provider_compile_or_replay": False')&&!/self\.stage\([^\n]+,\s*"provider"/.test(runner));
  check("source set copied read-only",runner.includes("os.chmod(destination, 0o444)")||runner.includes("os.chmod(destination,0o444)"));
  check("workflow exact runner hash twice",workflow.split(fp(runner).sha256).length-1===2);
  check("workflow exact current custody52 pin",workflow.includes('len(custody)==53450 and hashlib.sha256(custody).hexdigest()=="'+fp(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256+'"'));
  check("workflow fresh path and activation route",workflow.includes("research/checkpoints/fifteen-six-finite-zero-reduction-core-hosted225/ACTIVATION.json")&&workflow.includes("root.mkdir(exist_ok=False)")&&workflow.includes("permissions: {}")&&workflow.includes("cancel-in-progress: false"));
  check("mandatory whole artifact upload retained",workflow.includes("if: always()")&&workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&workflow.includes("if-no-files-found: error"));

  const history=parse("PRESERVED_HISTORY.json"),oldHistory=parse("reference/baseline223/PRESERVED_HISTORY.json"),account=parse("CURRENT_ACCOUNTING_OBSERVATION.json");
  check("all old cost events unchanged",eq(history.events.slice(0,oldHistory.events.length),oldHistory.events));
  check("one actual223 event appended",history.events.length===oldHistory.events.length+1&&history.events.at(-1).kind==="actual223_admitted_executed_control_baseline_and_reused_provider");
  const last=history.events.at(-1),admitted223=parse("accepted223/ROOT_COMPONENT_ADMISSION.json");
  check("actual223 charge and scope retained once",last.actual_added_seconds==="35.858915028"&&last.actual_added_seconds===admitted223.cost.actual_whole_wrapper_seconds&&last.already_counted_once===true&&last.leaf_seconds_not_added_separately===true);
  const scaled=s=>{const [a,b=""]=s.split(".");return BigInt(a)*10n**13n+BigInt(b.padEnd(13,"0"));};
  check("exact current lower-bound addition",scaled("5473.0021431139926")+scaled("35.858915028")===scaled("5508.8610581419926"));
  check("all current accounting observations consistent",eq(account,input.accounting)&&eq(account,template.latest_root_accounting_observation)&&eq(account,history.latest_observation)&&account.known_lower_bound_seconds==="5508.8610581419926");
  check("unknown70705 and exact null permanent",account.exact_total_seconds===null&&account.old70705==="INTERRUPTED_UNKNOWN"&&account.unknown_remainder==="UNQUANTIFIED"&&template.prior_accounting.prior_consumed_seconds===null&&template.prior_accounting.all_column50_seconds===null);
  check("operative late ledger unset",account.fresh_activation_ledger===null&&template.prior_accounting.all_column50_known_lower_bound_seconds===null);
  check("current historical evidence complete",eq(template.prior_accounting.historical_evidence,history.events));
  check("original153 unchanged",history.original153_unchanged===true);
  check("raw native receipt bytes never parsed or reserialized",account.raw_native_receipts_JS_parsed_or_reserialized===false&&history.raw_native_receipts_reserialized===false);
  const recovery=parse("RUNTIME_RESET_RECOVERY.json");
  check("lost first225 body custody explicitly unavailable",recovery.old_unpublished_candidate.body_custody.includes("Unavailable after reset")&&recovery.old_unpublished_candidate.body_custody.includes("not reconstructed"));
  check("fresh rebuild not claimed old-byte equality",recovery.current_rebuild.includes("not claimed byte-identical"));
  check("reset does not reset costs",recovery.costs_reset===false&&recovery.known_lower_bound==="5508.8610581419926"&&recovery.exact_total===null&&recovery.old70705==="INTERRUPTED_UNKNOWN");
  check("preparation no native or operational authority",Object.values(input.execution).every(x=>x===0)&&Object.values(descriptor.execution).every(x=>x===0)&&readback.native_authority===false);
  return{schema:"p196-cap225-current-independent-control-data-v1",checks,count:checks.length,failed:checks.filter(x=>!x.pass),inverse_evidence:inverseEvidence,unchanged_function_bindings:functionBindings,current_scope:{target:target.module,providers:36,historical_identities:52,parts:66,raw_provider_bytes:79280168,source_outputs:2,audit_outputs:2,public_arity:18,current_actor:797,historical_actor:516},execution:{native:0,controller:0,helper:0,provider_replay:0,provider_compile:0,environment_probe:0,author190:0,old_control558:0,source137:0,raw_native_receipt_parses:0}};
}
