/* Reproducible author static checker. No Python/native/network execution. */
const checks=[],failures=[],groups={};let group="input";
const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
const eq=(a,b)=>stable(a)===stable(b),p3=p=>p&&({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
function ck(id,ok,detail){const r={id,pass:!!ok};if(!ok&&detail!==undefined)r.detail=detail;checks.push(r);groups[group]=(groups[group]||0)+1;if(!ok)failures.push(r);}
function section(name,fn){group=name;try{fn();}catch(e){ck(name+":exception",false,{name:e.name,message:e.message});}}
const hashes=new Map();
function hash(body){if(!hashes.has(body))hashes.set(body,H.pin(body));return hashes.get(body);}
function wrap(id,w){ck(id+":body",!!w&&typeof w.body==="string");if(w&&typeof w.body==="string")ck(id+":hash",eq(hash(w.body),p3(w.pin)));}
const good=p=>p&&Number.isInteger(p.bytes)&&p.bytes>=0&&/^[a-f0-9]{64}$/.test(p.sha256)&&/^[a-f0-9]{40}$/.test(p.git_blob);
const safe=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!/[\0-\x1f]/.test(p)&&p.split("/").every(x=>x&&x!=="."&&x!=="..");
function block(body,name){const m=new RegExp("^def "+name+"\\(","m").exec(body);if(!m)throw Error("Missing function "+name);const tail=body.slice(m.index),n=tail.slice(1).search(/^(?:def |class |if __name__)/m);return n<0?tail:tail.slice(0,n+1);}
const W=I.selected,O=I.original,J=n=>JSON.parse(W[n].body);
const P=J("ProviderPlan"),S=J("Selection"),G=J("Guard"),C=J("Config"),M=J("InputMap"),HP=J("HostedPlan"),ST=J("Stage"),A=J("Activation");
const donorP=JSON.parse(O.original_current_plan.body),baseP=JSON.parse(O.original83_source_plan.body),baseReady=JSON.parse(O.original_ready.body);
const stages=["compile","default_replay","imported_axiom_audit","full_literal_audit"];
const fixed=[
 ["4f713ce24b7362d985a5bd3d0178d1f714734bb3","P196.Direct196Overflow.BActualFourEighteenFiveHighBlockAll",[1,0,2,1],[]],
 ["d6ffaa829d3183f222733477c9484956cdc45aa3","P196.Direct196Overflow.BNineSixteenTwelveFourCap",[2,0,4,2],[]],
 ["0382f5497e8824105c94d5fe58310c170c4cfaa5","P196.Direct196Overflow.COneAOneEighthNonzero",[2,0,4,2],[]],
 ["e30d2edb784e27ee9a662bd16328ef557ff004ac","P196.Direct196Overflow.COneOnePairedNine",[3,0,6,3],[]],
 ["58f76812bc65a3dbabee7c5afc8f94f35e03ae4a","P196.Direct196Overflow.COneAOneActualNinePair",[2,0,4,2],["0382f5497e8824105c94d5fe58310c170c4cfaa5","e30d2edb784e27ee9a662bd16328ef557ff004ac"]]
];
section("complete-input-identities",()=>{
 ck("input-schema",I.schema==="p196.fixed-five-author-complete-reproducible-input.v1");
 for(const [k,w]of Object.entries(W))wrap("selected:"+k,w);
 for(const[k,w]of Object.entries(O))if(w.body!==undefined)wrap("original:"+k,w);else ck("original:"+k+":pin-only",good(w.pin));
 ck("author-no-execution",eq(I.scope,{python_executions:0,lean_executions:0,provider_executions:0,archive_requests:0,job_log_requests:0,ref_changes:0,source_edits:0}));
});
section("exact-five-source-contracts",()=>{
 ck("five-targets",I.targets.length===5&&S.targets.length===5&&P.targets.length===5);
 for(let i=0;i<5;i++){
  const t=I.targets[i],f=fixed[i],row=S.targets[i],tp=JSON.parse(t.plan.body),peer=JSON.parse(t.peer.body),spec=JSON.parse(t.spec.body);
  for(const k of ["source","full","imported","plan","peer","spec"])wrap("T"+i+":"+k,t[k]);
  const original=tp.targets.find(x=>x.module===f[1]);
  ck("T"+i+":source-order",t.source.pin.git_blob===f[0]&&row.module===f[1]&&row.source.git_blob===f[0]);
  ck("T"+i+":whole-public-row",eq(P.targets[i],original));
  ck("T"+i+":events-deps",eq(row.events,f[2])&&eq(row.queue_dependencies,f[3]));
  ck("T"+i+":peer-closed",peer.failed===0&&peer.status===row.source_peer_status);
  for(const k of ["source","full","imported","plan"])ck("T"+i+":peer:"+k,eq(peer.selected[k],t[k].pin));
  ck("T"+i+":uncompiled",original.status==="SOURCE_ONLY_UNCOMPILED"&&original.object===null);
  ck("T"+i+":spec",eq(spec,row.spec)&&spec.enabled===false&&spec.module===f[1]&&spec.source_git_sha1===f[0]&&spec.required_leaf_stage_count===4&&eq(spec.required_leaf_stage_order,stages));
  const ns=original.query_names[0].split(".").slice(0,-1).join(".");
  for(const[k,sk]of [["source","source"],["imported","imported_axiom"],["full","audit"]]){
   const body=t[k].body,cmd=body.split(/\r?\n/).filter(x=>x.trimStart().startsWith("#"));
   const q=cmd.map(x=>{const m=/^#(check|print axioms) ([A-Za-z0-9_.]+)$/.exec(x);return m?[m[1]==="check"?"check":"axioms",m[2].includes(".")?m[2]:ns+"."+m[2]]:null;});
   ck("T"+i+":"+sk+":commands",eq(cmd,spec[sk+"_commands"])&&eq(q,spec[sk+"_queries"]));
   ck("T"+i+":"+sk+":imports",eq([...body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),spec[sk+"_imports"]));
   ck("T"+i+":"+sk+":scope",q.every(x=>x&&original.query_names.includes(x[1])));
   ck("T"+i+":"+sk+":pins",spec[sk+"_git_sha1"]===t[k].pin.git_blob&&eq(spec[sk+"_pin"],[t[k].pin.bytes,t[k].pin.sha256]));
  }
  ck("T"+i+":native-events",eq([spec.source_queries.length,0,spec.imported_axiom_queries.length,spec.audit_queries.length],f[2]));
  ck("T"+i+":full-types",[...t.full.body.matchAll(/^example\b/gm)].length===spec.literal_declarations);
 }
 ck("query-total",S.targets.reduce((n,r)=>n+r.events[0],0)===10);
 ck("T1-independent",S.targets[1].queue_dependencies.length===0);
 ck("T4-exact-two-deps",eq(S.targets[4].queue_dependencies,fixed[4][3]));
});
section("original-provider-union-DAG",()=>{
 const old=baseP.providers,initial=P.providers,names=Object.keys(initial);
 ck("provider-counts",Object.keys(old).length===83&&names.length===87&&P.provider_count===87&&P.original_provider_count===83&&P.local_four_gate_provider_count===4&&P.pending_provider_count===0);
 ck("no-pending-provider",Object.keys(P.pending_providers).length===0&&P.missing_inputs.length===0);
 for(const[m,p]of Object.entries(old)){
  ck("original-row:"+m,eq(initial[m],p));
  const rs=baseReady.restored_accepted_objects.filter(x=>x.module===m),r=rs[0];
  ck("original-READY:"+m,rs.length===1&&r.source_git_blob===p.source.git_blob&&r.object_git_blob===p.object.git_blob&&r.source_identity.bytes===p.source.bytes&&r.source_identity.sha256===p.source.sha256&&r.bytes===p.object.bytes&&r.sha256===p.object.sha256&&r.provider_compilation_or_replay===false);
 }
 for(const m of ["P196.Direct196Overflow.BSavedSevenPathEighthObstructions","P196.Direct196Overflow.BHighCarryShortBlock"])ck("old-local-row:"+m,eq(initial[m],donorP.providers[m]));
 for(const[ok,nk,allowed]of [["original_24_provider","selected_24_provider",["status","authority"]],["actual1902_original_target","selected_actual1902_provider",["status","authority","object"]]]){
  const o={...P.metadata_overlays[ok]},n={...P.metadata_overlays[nk]};for(const k of allowed){delete o[k];delete n[k];}ck("metadata-overlay-only:"+nk,eq(o,n));
 }
 const graph=P.graph,nodes=Object.keys(graph),order=P.topological_order,rank=Object.fromEntries(order.map((m,i)=>[m,i]));
 ck("92nodes158edges",nodes.length===92&&order.length===92&&new Set(order).size===92&&P.node_count===92&&P.project_import_edges===158&&Object.values(graph).reduce((n,a)=>n+a.length,0)===158);
 ck("graph-exact-union",eq([...names,...fixed.map(x=>x[1])].sort(),nodes.slice().sort()));
 for(const m of nodes){const r=initial[m]||P.targets.find(x=>x.module===m);ck("imports:"+m,eq(graph[m],r.imports.filter(x=>x.startsWith("P196."))));ck("topology:"+m,graph[m].every(d=>rank[d]!==undefined&&rank[d]<rank[m]));}
 ck("no-Trace-provider",!names.some(x=>x.includes("EighthBoundaryTrace"))&&P.trace_scope==="CONSUMPTION_ONLY_NOT_A_PROVIDER");
 ck("189initial-files",2*87+3*5===189&&M.initial_context_file_count===189);
});
section("four-original-custody-chains",()=>{
 const rules={"P196.Direct196Overflow.BSavedSevenPathEighthObstructions":[3,9,[4,0,8,4]],"P196.Direct196Overflow.BHighCarryShortBlock":[4,11,[1,0,2,1]],"P196.Direct196Overflow.EighthBoundaryLift":[3,9,[7,0,14,7]],"P196.Direct196Overflow.BActualFourEighteenFiveHighBlock":[85,173,[2,0,4,2]]};
 ck("four-local-providers",Object.keys(C.local_verified_providers).length===4&&Object.keys(I.local_original_text).length===4);
 for(const[m,d]of Object.entries(C.local_verified_providers)){
  const docs=I.local_original_text[m],r=JSON.parse(docs.report.body),e=JSON.parse(docs.source_consumption.body),done=JSON.parse(docs.completion.body),ready=JSON.parse(docs.ready.body),man=JSON.parse(docs.publication_manifest.body),rule=rules[m];
  ck(m+":18roles",Object.keys(d.files).length===18&&Object.keys(docs).length===17);
  for(const[role,w]of Object.entries(docs)){wrap(m+":"+role,w);ck(m+":"+role+":descriptor",eq(w.pin,d.files[role].pin));}
  ck(m+":source-object",eq(d.source,p3(P.providers[m].source))&&eq(d.object,p3(P.providers[m].object)));
  ck(m+":completion",done.source===d.source.git_blob&&done.module===m&&done.accepted===true&&done.status==="PASS_LOCAL_ALL_FOUR_GATES"&&done.actual_stages===4&&done.started_stages===4&&done.not_run_stages.length===0&&done.provider_executions===0);
  ck(m+":receipt-links",eq(done.result,docs.report.pin)&&eq(done.source_consumption,docs.source_consumption.pin));
  ck(m+":entry-controls",e.source===d.source.git_blob&&e.module===m&&e.status==="ENTERED_RESULT_NOT_YET_KNOWN"&&e.automatic_reentry_allowed===false&&eq(e.adapter,docs.adapter.pin)&&eq(e.config,docs.config.pin)&&eq(e.fresh_authority,docs.guard.pin));
  ck(m+":READY-controls",eq(e.ready,docs.ready.pin)&&ready.source===d.source.git_blob&&ready.module===m&&eq(ready.config,docs.config.pin)&&eq(ready.adapter,docs.adapter.pin));
  ck(m+":report-PASS",r.status==="PASS_LOCAL_ALL_FOUR_GATES"&&eq(r.accepted_modules,[m])&&eq(r.target_order,[m])&&r.final_input_integrity_errors.length===0&&r.local_final_integrity_errors.length===0&&r.runtime_inputs_unchanged===true);
  ck(m+":no-provider-native",r.accepted_provider_replays_started===0&&r.accepted_provider_stage_reruns_started===0&&r.accepted_source_recompilations_started===0&&d.provider_execution_permitted===false&&d.canonical_registry_promotion===false);
  ck(m+":context-counts",ready.provider_count===rule[0]&&ready.restored_accepted_objects.length===rule[0]&&ready.context_files.length===rule[1]);
  ck(m+":1497runtime-literal",ready.runtime_records.length===1497&&eq(ready.runtime_records,baseReady.runtime_records));
  ck(m+":four-stages",r.stages.length===4&&eq(r.stages.map(x=>x.kind),stages));
  ck(m+":query-events",eq(r.stages.map(x=>x.query_outputs||0),rule[2])&&eq(d.query_events,rule[2]));
  for(let i=0;i<4;i++){const s=r.stages[i],w=docs["stage_"+stages[i]];
   ck(m+":stage"+i+":PASS",s.status==="PASS"&&s.returncode===0&&s.role==="leaf"&&s.started===true&&!s.timed_out&&s.protected_unchanged===true);
   ck(m+":stage"+i+":original-log",s.log.bytes===w.pin.bytes&&s.log.sha256===w.pin.sha256);
   ck(m+":stage"+i+":limits",s.effective_limits.cpu_count===1&&s.effective_limits.cpu_seconds<=600&&s.effective_limits.wall_seconds<=600&&s.effective_limits.memory_bytes===8589934592);
  }
  const obj=r.generated_objects_preserved.filter(x=>x.module===m);
  ck(m+":object-PASS",obj.length===1&&obj[0].component_accepted===true&&eq({bytes:obj[0].bytes,sha256:obj[0].sha256,git_blob:obj[0].logical_git_blob},d.object));
  ck(m+":publication-origin",man.target_source===d.source.git_blob&&man.target_module===m&&man.original_run===d.original_run.run_id&&man.original_job===d.original_run.job_id&&man.original_head===d.original_run.head);
  ck(m+":14manifest-roles",man.selected.length===14);
  for(const role of ["report","completion","source_consumption","ready","stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit","accepted_object","work_object"]){const rs=man.selected.filter(x=>x.role===role),p=role==="accepted_object"||role==="work_object"?d.object:docs[role].pin;ck(m+":manifest:"+role,rs.length===1&&eq(p3(rs[0].original),p3(p)));}
  for(const old of ready.restored_accepted_objects){const now=P.providers[old.module];ck(m+":original-dependency:"+old.module,!!now&&old.source_git_blob===now.source.git_blob&&old.object_git_blob===now.object.git_blob&&old.source_identity.bytes===now.source.bytes&&old.source_identity.sha256===now.source.sha256&&old.bytes===now.object.bytes&&old.sha256===now.object.sha256);}
 }
});

section("deterministic-builders-and-input-bindings",()=>{
 const rebuilt=new Function("I","H",W.MetadataBuilder.body)(I.metadata_build_input,H);
 for(const[k,n]of [["providerPlan","ProviderPlan"],["selection","Selection"],["guard","Guard"],["config","Config"],["inputMap","InputMap"]])ck("builder:"+n,rebuilt[k].body===W[n].body&&eq(rebuilt[k].pin,W[n].pin));
 const hosted=new Function("I","H",W.HostedPlanBuilder.body)(I.hosted_plan_build_input,H);
 ck("builder:HostedPlan",hosted.body===W.HostedPlan.body&&eq(hosted.pin,W.HostedPlan.pin));
 ck("209inputs",M.files.length===209&&M.file_count===209&&M.pending_files.length===0);
 ck("208immutable",C.immutable_inputs.length===208);
 const paths=new Map(),immutable=new Map(C.immutable_inputs.map(x=>[x.path,x.pin]));
 for(const r of M.files){
  ck("safe-input:"+r.path,safe(r.path)&&!paths.has(r.path)&&r.mode===420&&r.operation==="ADD_NEW_FIXED_QUEUE_ROOT_FILE"&&good(r.pin));paths.set(r.path,r);
  ck("immutable-input:"+r.path,r.path==="CONFIG.local.json"?eq(r.pin,W.Config.pin):eq(r.pin,immutable.get(r.path)));
 }
 ck("hosted-map-literal",eq(HP.fresh.files,M.files));
 for(const[field,key,path]of [["adapter","Runner","controls/queue_runner.py"],["policy","Policy","controls/queue_policy.py"],["authority","Authority","controls/queue_authority.py"],["finalizer","Finalizer","controls/queue_finalizer.py"],["config","Config","CONFIG.local.json"],["selection","Selection","inputs/QUEUE_SELECTION.json"],["provider_plan","ProviderPlan","inputs/PROVIDER_PLAN.json"]])ck("hosted-pin:"+field,eq(HP.fresh[field],W[key].pin)&&eq(paths.get(path)?.pin,W[key].pin));
 ck("hosted-map-and-guard",eq(HP.fresh.input_map,W.InputMap.pin)&&eq(HP.fresh.guard,W.Guard.pin)&&eq(C.fresh_authority.pin,W.Guard.pin));
 ck("controller-plan-pin",W.Controller.body.includes(JSON.stringify(W.HostedPlan.pin)));
 ck("workflow-controller-pin",W.Workflow.body.includes(W.Controller.pin.sha256));
 ck("all-disabled",S.execution_authorized===false&&G.execution_authorized===false&&C.execution_authorized===false&&HP.execution.authorized===false&&A.status==="DISABLED_TEMPLATE_ONLY");
 ck("peer-honestly-pending",HP.fresh.independent_adapter_peer===null&&A.independent_control_review===null);
 ck("old-singleton-untouched",M.existing_singleton_files_modified===0&&HP.fresh.original_singleton_files_modified===0);
 const donorHP=JSON.parse(O.donor_hosted_plan.body);
 ck("one-original-archive-and-scope",eq(HP.original_artifact,donorHP.original_artifact)&&eq(HP.original_scope,donorHP.original_scope));
 ck("bounded864-44-and-old-root-allocation",eq(G.root_reserved_sources.slice(0,12),JSON.parse(O.donor_guard.body).root_reserved_sources)&&eq(G.root_reserved_sources.slice(12),fixed.map(x=>x[0]))&&G.consumed_count===864&&G.reserved_source_ids.length===44);
 ck("Trace-consumption-only",G.post_basis_entries.some(x=>x.source==="e44680771ef84e9ac21ff60c273bb7a34bcef429")&&!Object.values(P.providers).some(x=>x.source.git_blob==="e44680771ef84e9ac21ff60c273bb7a34bcef429"));
});
section("original-code-reuse-and-exact-inverses",()=>{
 const a=I.deltas.authority;let s=a.original_function;
 ck("authority-original-function",O.donor_adapter.body.includes(a.original_function));
 a.edits.forEach((e,i)=>{ck("authority-edit-unique:"+i,s.split(e.before).length===2);s=s.replace(e.before,e.after);});
 ck("authority-forward",s===a.selected_function&&W.Authority.body===a.header+s);
 for(let i=a.edits.length-1;i>=0;i--)s=s.replace(a.edits[i].after,a.edits[i].before);
 ck("authority-inverse11",s===a.original_function&&a.edits.length===11);
 const f=I.deltas.finalizer;
 ck("original-finalizer",O.original_finalizer.body===f.original_header+f.original_function);
 ck("only-one-finalizer-edit",f.edits.length===1&&f.original_function.replace(f.edits[0].before,f.edits[0].after)===f.selected_function&&W.Finalizer.body===f.selected_header+f.selected_function);
 ck("finalizer-inverse",f.selected_function.replace(f.edits[0].after,f.edits[0].before)===f.original_function);
 ck("LocalRun-not-rewritten",W.Runner.body.includes('DONOR_PIN='+JSON.stringify(O.donor_adapter.pin))&&W.Runner.body.includes("obj=D.LocalRun(C,CP,source,leaf,O,providers,source_start)")&&!/^class LocalRun\b/m.test(W.Runner.body));
 ck("exact-original-stage",W.Runner.body.includes('ORIGINAL_RUNNER_PIN={"bytes":105930,"sha256":"cf24dd0889a37525c73a1be5b8bb2daa48a96549eeadbc571b4cccd49c27a190","git_blob":"a0c243df19181b5181d8979930b752c1b494b375"}'));
 ck("no-new-native-launcher",W.Runner.body.includes("obj.execute()")&&!W.Runner.body.includes("subprocess.Popen")&&!W.Runner.body.includes("subprocess.run"));
 ck("one-target-per-original-LocalRun",W.Runner.body.includes("O.TARGETS=[spec]"));
 ck("original-finalizer-globals",W.Runner.body.includes('O.LOCAL_FINALIZE_125=types.FunctionType(F.finalize_three.__code__,O.__dict__,"finalize_three")'));
 for(const n of ["need","identity","save","load_original"])ck("literal-envelope-helper:"+n,block(W.Controller.body,n).trimEnd()===block(O.donor_controller.body,n).trimEnd());
 ck("finalizer-still-single-target",W.Finalizer.body.includes('len(self.report["restored_accepted_objects"]) == self.ready["provider_count"]')&&W.Finalizer.body.includes("return len(admitted) == 1"));
 ck("original-LocalRun-methods",["__init__","save","check_lease","execute","finalize"].every(n=>O.donor_adapter.body.includes("    def "+n+"(")));
 ck("original-strict-Lean-flags",O.donor_adapter.body.includes('"-DwarningAsError=true"')&&O.donor_adapter.body.includes('"-DautoImplicit=false"')&&O.donor_adapter.body.includes('"-DElab.async=false"'));
});
section("source-consumption-failure-and-resource-contract",()=>{
 const b=W.Runner.body,p=W.Policy.body,c=W.Controller.body,enter=b.indexOf("obj.consumption_path,obj.consumption_pin=D.consume_once"),native=b.indexOf("obj.execute()");
 ck("durable-entry-before-native",enter>0&&native>enter&&b.indexOf("POLICY.record_entered",enter)<native&&b.indexOf("obj.save();save_queue()",enter)<native);
 ck("exclusive-queue-attempt",b.includes('D.new(ROOT/"QUEUE_STARTED.json"')&&b.includes('fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)'));
 ck("no-queue-or-source-retry",p.includes('"No source retry is permitted"')&&b.includes('"Source already consumed before leaf"')&&b.includes('"Queue attempt cannot be retried"'));
 ck("deep-immutable-leaf-READY",b.includes("leaf=json.loads(json.dumps(R))")&&b.includes('D.new(E/"READY.json",leaf_raw,0o444)'));
 ck("four-gate-before-promotion",b.indexOf("POLICY.verify_completed_gate_rows(report,done")<b.indexOf("target.chmod(0o444)")&&b.includes('objects[0]["component_accepted"] is True')&&b.includes('need(before==archived'));
 ck("preserve-rejected-object-before-removal",b.includes('need(before==saved,"Rejected object lacks exact original preservation")')&&b.includes("target.unlink()")&&b.includes("discard_rejected_object(row,obj,R,providers)"));
 ck("failure-shared-integrity-gate",b.includes('"Shared integrity failure forbids independent continuation"'));
 ck("dependent-not-entered",p.includes('states[dep]["status"]!="ACCEPTED_FOUR_GATES"')&&p.includes('need(states[source]["consumption"] is None,"Skipped source has a consumption marker")'));
 ck("control-abort-never-PASS",b.includes('if not abort and not Q.get("control_failures") and not integrity and len(Q["qualified_accepted_sources"])==5'));
 ck("queue-budget-start-before-revalidation",b.indexOf("queue_start=time.monotonic_ns()")<b.indexOf("records=validate_targets(C,S)",b.indexOf("def run(")));
 ck("unchanged600s8GiB1CPU",eq(HP.execution.stage_limits,C.limits)&&C.limits.wall_seconds===600&&C.limits.cpu_seconds===600&&C.limits.memory_bytes===8589934592&&C.limits.cpu_count===1);
 ck("explicit3900s150reserve750s20process",S.limits.queue_seconds===3900&&S.limits.queue_final_reserve_seconds===150&&S.limits.per_source_seconds===750&&S.limits.per_source_final_reserve_seconds===30&&S.limits.max_native_processes===20);
 ck("budget-before-consumption",b.includes("POLICY.PER_SOURCE_SECONDS+POLICY.QUEUE_FINAL_RESERVE_SECONDS")&&p.includes("PER_SOURCE_SECONDS + QUEUE_FINAL_RESERVE_SECONDS"));
 ck("exact-per-source-process-bound",p.includes("0<=native_processes<=4")&&p.includes("not accepted or native_processes==4")&&b.includes('Q["native_processes"]<=20'));
 ck("tokenless-original-process",b.includes('"GITHUB_TOKEN" not in os.environ and "GH_TOKEN" not in os.environ')&&c.includes('G["one_process"]'));
 ck("partial-evidence-preserved",b.includes('"source_results_remain_preserved_if_queue_rejected"')&&W.Workflow.body.includes("local_first_entry_consumption"));
 ck("author-disabled-activation",A.stage_commit===null&&HP.independent_control_review.selection==="ONLY_IN_ACTIVATE_AFTER_FROZEN_FILE_REVIEW");
});
section("mandatory-pure-tests-and-exact-stage",()=>{
 ck("literal14+8-and-new16",eq(HP.preflight.counts,[14,8,16])&&eq(HP.preflight.original_pin,O.original14_tests.pin)&&eq(HP.preflight.donor_pin,O.donor_tests.pin)&&eq(HP.preflight.queue_pin,W.Tests.pin));
 ck("16actual-test-definitions",[...W.Tests.body.matchAll(/^    def test_[0-9]{2}_/gm)].length===16);
 ck("real-plan-no-null-substitution",W.Tests.body.includes("HOST.validate_plan(HOSTED,ORIGINAL)")&&W.Tests.body.includes('for malformed in (None, {}, "not-a-pin")')&&!W.Tests.body.includes('HOSTED["fresh"]["independent_adapter_peer"]=PIN'));
 ck("preflight-before-archive",HP.preflight.required_before_artifact_acquisition===true&&W.Controller.body.indexOf("cache,C,memo=preflight_and_cache")<W.Controller.body.indexOf('H["original_artifact"]'));
 ck("Python-NOT_RUN",HP.preflight.python_status==="NOT_RUN_MANDATORY_BEFORE_ORIGINAL_ARCHIVE_OR_SOURCE_ENTRY"&&I.scope.python_executions===0);
 const paths=new Set(),prefix=ST.packet_path+"/";
 for(const r of ST.stage_files){ck("stage-path:"+r.path,safe(r.path)&&!paths.has(r.path)&&r.mode==="100644"&&r.type==="blob"&&good(r.pin));paths.add(r.path);}
 ck("219exact-stage-files",ST.stage_files.length===219&&paths.size===219);
 ck("sole-ACTIVATE-derived-from-packet",ST.activation_rule.sole_child_delta.length===1&&ST.activation_rule.sole_child_delta[0].path===ST.packet_path+"/ACTIVATE.json"&&ST.activation_rule.force===false&&ST.activation_rule.source_retry===false);
 ck("workflow-scope",W.Workflow.body.includes(ST.packet_path+"/ACTIVATE.json")&&W.Workflow.body.includes("contents: read")&&W.Workflow.body.includes("actions: read")&&W.Workflow.body.includes("timeout-minutes: 120"));
 ck("disabled-template-no-ACTIVATE",!paths.has(ST.packet_path+"/ACTIVATE.json")&&ST.stage_files.some(r=>eq(r.pin,W.Activation.pin))&&eq(ST.activation_template,W.Activation.pin));
 for(const[name,w]of [["CONTROLLER.py",W.Controller],["PLAN.json",W.HostedPlan],["INPUT_MAP.json",W.InputMap],["PREFLIGHT_QUEUE.py",W.Tests]])ck("staged-control:"+name,ST.stage_files.some(r=>r.path===prefix+name&&eq(r.pin,w.pin)));
 ck("staged-workflow",ST.stage_files.some(r=>r.path===ST.workflow_path&&eq(r.pin,W.Workflow.pin)));
 ck("acyclic-distinct-review-required",HP.independent_control_review.required_report_status==="PASS_HOSTED_FIXED_FIVE_QUEUE_ENVELOPE_REVIEW"&&W.Controller.body.includes("PASS_FIXED_FIVE_QUEUE_ADAPTER_SELECTION_REVIEW")&&W.Controller.body.includes('need(peer[key]==F[key]'));
});
return {schema:"p196.fixed-five-author-static-check-result.v1",status:failures.length?"FAIL_STATIC_CHECKS":"PASS_AUTHOR_STATIC_AND_IDENTITY_CHECKS_DISABLED",
 checks:checks.length,passed:checks.length-failures.length,failed:failures.length,groups,failures,comparisons:checks,
 selected:Object.fromEntries(Object.entries(W).map(([k,v])=>[k,v.pin])),
 provider_scope:{original:83,local_verified:4,pending:0,targets:5,nodes:92,edges:158,shared_files:189},
 execution:{python:0,lean:0,provider:0,artifact:0,job_log:0,ref:0},
 qualification:"Static author evidence only. Mandatory14+8+16 Python preflights are supplied but NOT_RUN here. Disabled peer-null and activation template block entry until actual independent Root reviews and exact freeze."};
