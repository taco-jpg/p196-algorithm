function check(I,H){
 const rows=[],st=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),
 eq=(a,b)=>st(a)===st(b),ok=(name,value,detail)=>rows.push({name,passed:!!value,...(detail===undefined?{}:{detail})});
 const F=I.files,J=k=>JSON.parse(F[k].body),C=J("Config"),P=J("CurrentPlan"),HP=J("HostedPlan"),M=J("InputMap"),G=J("Guard"),T=J("TargetSpec"),B=J("OriginalReady"),old=J("HistoricalPlan"),binding=J("PeerBinding"),peer=J("SourcePeer");
 for(const [name,f]of Object.entries(F))ok("complete file identity "+name,eq(H.pin(f.body),f.pin));
 for(const [mod,dict]of Object.entries(I.local_original_text))for(const [role,f]of Object.entries(dict))ok("original local evidence identity "+mod+" "+role,eq(H.pin(f.body),f.pin));
 const original=Object.keys(old.providers),locals=Object.keys(I.local_rules),src=I.selection.source,mod=I.selection.module;
 ok("fixed singleton module/source",src==="1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb"&&mod==="P196.Direct196Overflow.BActualFourEighteenFiveHighBlock");
 ok("exact unchanged source/full/imported tuple",eq(peer.selected.source,F.Source.pin)&&eq(peer.selected.full,F.Full.pin)&&eq(peer.selected.imported,F.Imported.pin)&&eq(peer.selected.plan,F.HistoricalPlan.pin));
 ok("original distinct source peer closed",peer.review==="INDEPENDENT_SOURCE_API_REVIEW_CLOSED"&&peer.failures===0&&eq(peer.report,F.SourcePeerReport.pin));
 ok("new binding preserves exact old peer",eq(binding.original_packet,F.SourcePeer.pin)&&eq(binding.historical_plan,F.HistoricalPlan.pin)&&eq(binding.source,F.Source.pin)&&eq(binding.plan,F.CurrentPlan.pin)&&binding.source_or_type_change===false);
 ok("original83 provider scope",original.length===83&&Object.keys(old.pending_providers).length===2&&eq(Object.keys(old.pending_providers).sort(),locals.slice().sort()));
 for(const name of original){
  const r=old.providers[name],b=B.restored_accepted_objects.filter(x=>x.module===name);
  ok("whole original provider row literal "+name,eq(P.providers[name],r));
  ok("original READY source/object six identities "+name,b.length===1&&b[0].provider_compilation_or_replay===false&&b[0].source_git_blob===r.source.git_blob&&b[0].source_identity.bytes===r.source.bytes&&b[0].source_identity.sha256===r.source.sha256&&b[0].object_git_blob===r.object.git_blob&&b[0].bytes===r.object.bytes&&b[0].sha256===r.object.sha256);
  ok("original READY exact paths "+name,b.length===1&&b[0].source_path==="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/646137/work/source/"+name.replaceAll(".","/")+".lean"&&b[0].object_path==="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/646137/work/objects/"+name.replaceAll(".","/")+".olean");
 }
 ok("graph and all target contracts unchanged",eq(P.graph,old.graph)&&eq(P.targets,old.targets)&&eq(P.topological_order,old.topological_order));
 const graph=P.graph,modules=new Set([...Object.keys(P.providers),...Object.keys(P.pending_providers),mod]);
 let edges=0,allDeps=true;for(const [m,imports]of Object.entries(graph)){if(!modules.has(m))continue;for(const d of imports){if(modules.has(d))edges++;else if(!["Lean","Std"].includes(d))allDeps=false;}}
 ok("exact project closure86/149",modules.size===86&&edges===149&&allDeps&&P.node_count===86&&P.project_import_edges===149);
 ok("original READY runtime/pair counts",B.provider_count===125&&B.runtime_records.length===1497&&B.restored_accepted_objects.length===125);
 const expectedBasis={schema:"p196.actual-high-block-eighty-five-copied-provider-basis.v1",ready:F.OriginalReady.pin,runtime_records:1497,providers:{}};
 for(const name of original)expectedBasis.providers[name]=Object.fromEntries(["source","object"].map(k=>[k,Object.fromEntries(["bytes","sha256","git_blob"].map(v=>[v,old.providers[name][k][v]]))]));
 for(const name of locals)expectedBasis.providers[name]={source:C.local_verified_providers[name].source,object:C.local_verified_providers[name].object};
 ok("exact85 pair projections without archival path fields",eq(C.provider_basis,expectedBasis)&&eq(G.provider_basis,expectedBasis)&&Object.keys(expectedBasis.providers).length===85);
 const frozen=I.phase==="RAW_CUSTODY_BOUND_DISABLED";
 ok("state and provider cardinality explicit",frozen?P.provider_count===85&&P.pending_provider_count===0&&Object.keys(P.pending_providers).length===0:P.provider_count===84&&P.pending_provider_count===1&&Object.keys(P.pending_providers).length===1);
 ok("no execution or activation authorized",C.execution_authorized===false&&G.execution_authorized===false&&HP.execution.authorized===false&&T.enabled===false);
 ok("source-stage query contract",eq([T.source_queries.length,0,T.imported_axiom_queries.length,T.audit_queries.length],[2,0,4,2])&&eq(HP.execution.query_events,[2,0,4,2])&&T.public_theorem_declarations===2&&T.predicate_declarations===0&&T.literal_declarations===2);
 for(const [role,key]of [["source","Source"],["audit","Full"],["imported_axiom","Imported"]]){
  const raw=F[key].body,commands=raw.split("\n").filter(x=>x.trimStart().startsWith("#"));
  ok("literal target command and pin "+role,eq(commands,T[role+"_commands"])&&eq(C.inputs[role].pin,F[key].pin)&&T[role+"_git_sha1"]===F[key].pin.git_blob&&eq(T[role+"_pin"],[F[key].pin.bytes,F[key].pin.sha256]));
 }
 ok("all129 stage rows fixed and unique",M.files.length===129&&new Set(M.files.map(x=>x.path)).size===129&&eq(M.files,HP.fresh.files)&&M.files.every(x=>x.mode===420&&x.operation==="ADD_NEW_CONTROL_ROOT_FILE"&&!x.path.startsWith("/")&&x.path.split("/").every(c=>c&&![".",".."].includes(c))));
 ok("new root and context",C.control_root===I.selection.root&&C.context===I.selection.context&&M.control_root===I.selection.root&&HP.fresh.existing646_files_modified===0);
 ok("candidate tuple cross-pins",eq(C.adapter_pin,F.Adapter.pin)&&eq(C.provider_finalizer.pin,F.Finalizer.pin)&&eq(HP.fresh.adapter,F.Adapter.pin)&&eq(HP.fresh.config,F.Config.pin)&&eq(HP.fresh.guard,F.Guard.pin)&&eq(HP.fresh.input_map,F.InputMap.pin));
 ok("candidate source/current-plan links",C.inputs.plan.pin.git_blob===F.CurrentPlan.pin.git_blob&&T.source_plan_git_sha1===F.CurrentPlan.pin.git_blob&&HP.source_plan_git_blob===F.CurrentPlan.pin.git_blob);

 function block(s,start,end){const a=s.indexOf(start),b=s.indexOf(end,a+start.length);if(a<0||b<a)throw Error("Missing literal block");return s.slice(a,b);}
 ok("complete LocalRun class byte-literal",block(F.Adapter.body,"class LocalRun:","def run(")===block(F.DonorAdapter.body,"class LocalRun:","def run("));
 function funcs(s){const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*$/gm)],r={};for(let i=0;i<m.length;i++){let end=i+1<m.length?m[i+1].index:s.indexOf("\nif __name__",m[i].index);if(end<0)end=s.length;r[m[i][1]]=s.slice(m[i].index,end).trimEnd();}return r;}
 const af=funcs(F.Adapter.body),ad=funcs(F.DonorAdapter.body),cf=funcs(F.Controller.body),cd=funcs(F.DonorController.body);
 for(const name of ["need","pin","exact","safe","unique","read","encoded","new","unconsumed","consume_once","consumed_receipt_source","main"])ok("literal adapter operation "+name,af[name]===ad[name]);
 for(const name of ["identity","need","load_original","stage_local_files","pure_process","diagnostics","validate_process"])if(cd[name])ok("literal hosted operation "+name,cf[name]===cd[name]);
 for(const [name,d]of Object.entries(I.deltas)){
  const oldText=F[d.from].body,newText=F[d.to].body;let forward=oldText,valid=true;
  for(const e of d.edits){for(const p of e.from_offsets.slice().sort((a,b)=>b-a)){if(forward.slice(p,p+e.from.length)!==e.from)valid=false;forward=forward.slice(0,p)+e.to+forward.slice(p+e.from.length);}}
  ok("exact forward indexed delta "+name,valid&&forward===newText);
  let reverse=newText;valid=true;for(const e of d.edits.slice().reverse())for(const p of e.to_offsets.slice().sort((a,b)=>b-a)){if(reverse.slice(p,p+e.to.length)!==e.to)valid=false;reverse=reverse.slice(0,p)+e.from+reverse.slice(p+e.to.length);}
  ok("exact inverse indexed delta "+name,valid&&reverse===oldText);
 }
 ok("fixed resource limits",eq(C.limits,{cpu_count:1,cpu_seconds:600,memory_bytes:8589934592,output_file_bytes:67108864,stack_bytes:67108864,tooling_file_bytes:536870912,wall_seconds:600})&&eq(C.limits,HP.execution.limits)&&C.runner_budget_seconds===750&&C.finalization_reserve_seconds===30);
 ok("four explicit native stages",eq(HP.execution.stages,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&eq(HP.execution.targets,["1902d4"])&&HP.execution.automatic_retry===false&&HP.execution.automatic_target_iteration===false);
 ok("mandatory original14 and new8 preflight before acquisition",HP.preflight.required_before_artifact_acquisition===true&&HP.preflight.test_count===8&&HP.preflight.original_test_count===14&&eq(HP.preflight.pin,F.Preflight.pin));
 ok("eight real pure test definitions",([...F.Preflight.body.matchAll(/^\s+def test_\d/gm)]).length===8&&!F.Preflight.body.includes("subprocess"));
 const entryEdit=I.deltas.Adapter.edits.find(e=>e.label==="entry-qualification");
 ok("run only count/qualification changes",af.run.replace('"effective_provider_count":85','"effective_provider_count":4').split(entryEdit.to).join(entryEdit.from)===ad.run);
 ok("single exclusive target consumption inherited",af.consume_once===ad.consume_once&&af.new===ad.new&&af.new.includes('with path.open("xb")')&&af.new.includes("os.fsync(stream.fileno())"));
 ok("exact two local proof scopes",eq(Object.keys(C.local_verified_providers).sort(),locals.slice().sort())&&locals.length===2);
 for(const module of locals){
  const D=C.local_verified_providers[module],Q=I.local_rules[module],texts=I.local_original_text[module];
  ok("local original source identity "+module,D.source.git_blob===old.pending_providers[module].source.git_blob&&eq(D.files.source.pin,D.source));
  ok("no local provider replay authority "+module,D.provider_execution_permitted===false&&D.canonical_registry_promotion===false);
  ok("local original text pins "+module,Object.entries(texts).every(([role,f])=>eq(D.files[role].pin,f.pin)));
  const inherited=Object.fromEntries(Object.entries(old.pending_providers[module]).filter(([k])=>!["status","object"].includes(k))),actual=P.providers[module]||P.pending_providers[module];
  ok("local original public metadata literal "+module,Object.entries(inherited).every(([k,v])=>eq(actual[k],v)));
  if(D.status==="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY"){
   ok("local effective source/object/receipt row "+module,actual.status==="LOCAL_FOUR_GATE_VERIFIED"&&eq(actual.source,D.source)&&eq(actual.object,D.object)&&eq(actual.authority.report,D.files.report.pin)&&eq(actual.authority.completion,D.files.completion.pin)&&eq(actual.authority.source_consumption,D.files.source_consumption.pin)&&actual.authority.canonical_registry_admission===false);
   const report=JSON.parse(texts.report.body),completion=JSON.parse(texts.completion.body),marker=JSON.parse(texts.source_consumption.body),ready=JSON.parse(texts.ready.body),oldPlan=JSON.parse(texts.plan.body),pub=JSON.parse(texts.publication_manifest.body),target=JSON.parse(texts.target.body);
   ok("local four-gate status "+module,report.status===completion.status&&completion.status==="PASS_LOCAL_ALL_FOUR_GATES"&&completion.accepted===true&&completion.actual_stages===4&&completion.provider_executions===0&&eq(report.target_order,[module])&&eq(report.accepted_modules,[module])&&report.final_input_integrity_errors.length===0&&report.local_final_integrity_errors.length===0);
   ok("local report/marker/ready join "+module,eq(completion.result,D.files.report.pin)&&eq(marker.ready,D.files.ready.pin)&&eq(marker[Q.ready_key],D.files.ready.pin)&&eq(report[Q.report_context_key].ready,D.files.ready.pin));
   ok("local complete original runtime identity "+module,eq(ready.runtime_records,B.runtime_records)&&ready.runtime_records.length===1497&&ready.provider_count===Q.provider_count&&ready.context_files.length===Q.context_files&&ready.restored_accepted_objects.length===Q.provider_count);
   ok("local full original target/query scope "+module,eq(ready.selected_target,target)&&eq([target.source_queries.length,target.imported_axiom_queries.length,target.audit_queries.length],Q.query_counts)&&target.literal_declarations===Q.literal_declarations);
   ok("local original dependency rows literal "+module,eq(Object.keys(oldPlan.providers).sort(),Q.dependency_modules.slice().sort())&&Q.dependency_modules.every(x=>eq(P.providers[x],oldPlan.providers[x])));
   ok("local publication event and fixed role joins "+module,pub.original_run===D.original_run.run_id&&pub.original_job===D.original_run.job_id&&pub.original_head===D.original_run.head&&pub.publication_run===D.publication_run.run_id&&["report","completion","source_consumption","ready","accepted_object","stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit"].every(k=>{const m=pub.selected.filter(r=>r.role===k);return m.length===1&&eq(m[0].original,D.files[k].pin);}));
   const object=report.generated_objects_preserved.filter(x=>x.module===module);
   ok("local accepted raw object recorded identity "+module,object.length===1&&object[0].component_accepted===true&&object[0].logical_git_blob===D.object.git_blob&&object[0].bytes===D.object.bytes&&object[0].sha256===D.object.sha256);
  }else ok("missing custody explicit and blocks selection "+module,!frozen&&D.status==="ACTUAL_FOUR_GATE_PASS_RAW_CUSTODY_PENDING"&&D.object.sha256===null&&D.files.publication_manifest.pin===null&&HP.fresh.pending_files.length===2);
 }
 ok("fresh original guard862/44 bounded",G.consumed_count===862&&G.reserved_source_ids.length===44&&G.post_basis_entries.length===7&&G.post_basis_entries[6].source==="45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e");
 ok("control rejects incomplete raw provider custody",F.Controller.body.includes('need(F["pending_files"]==[]')&&F.Controller.body.includes('d["status"]=="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY"')&&F.Adapter.body.includes('D["status"]=="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY"'));
 const cp=JSON.parse(F.Controller.body.match(/^PLAN_PIN=(\{.*\})$/m)[1]);
 ok("hosted controller exact plan hash",eq(cp,F.HostedPlan.pin));
 const boot=JSON.parse(F.Workflow.body.match(/CONTROLLER=(\{[^\n]+\})/)?.[1]||"null");
 ok("workflow selected script identity",F.Workflow.body.includes(F.Controller.pin.git_blob)&&F.Workflow.body.includes(F.Controller.pin.sha256)&&eq(cp,F.HostedPlan.pin));
 ok("workflow explicit only-ACTIVATE",F.Workflow.body.includes(I.selection.packet+"/ACTIVATE.json")&&F.Workflow.body.includes("actions: read")&&F.Workflow.body.includes("contents: read")&&F.Workflow.body.includes("if: always()"));
 ok("no author execution claims",I.scope.python_executions===0&&I.scope.native_calls===0&&I.scope.provider_calls===0&&I.scope.artifact_requests===0);

 const SC=J("StageContract"),ACT=J("ActivationTemplate"),staged=SC.stage_files;
 const expectedStage=[
  {path:I.selection.packet+"/CONTROLLER.py",pin:F.Controller.pin,mode:"100644"},
  {path:I.selection.packet+"/PLAN.json",pin:F.HostedPlan.pin,mode:"100644"},
  {path:I.selection.packet+"/PREFLIGHT.py",pin:F.Preflight.pin,mode:"100644"},
  {path:I.selection.packet+"/PREFLIGHT_ORIGINAL.py",pin:HP.preflight.original_pin,mode:"100644"},
  {path:I.selection.packet+"/TRANSPORT_ORIGINAL.py",pin:HP.original_transport_exports?HP.original.transport_controller:undefined,mode:"100644"}
 ];
 ok("stage exactly136 unique reviewed paths",staged.length===136&&new Set(staged.map(x=>x.path)).size===136&&staged.every(x=>x.mode==="100644"));
 ok("stage excludes ACTIVATE",staged.every(x=>!x.path.endsWith("/ACTIVATE.json")));
 ok("stage entire129 files matches input map",eq(staged.slice(7),M.files.map(x=>({path:I.selection.packet+"/files/"+x.path,pin:x.pin,mode:"100644"}))));
 ok("stage controller plan and preflight",eq(staged.slice(0,4),expectedStage.slice(0,4)));
 ok("stage original envelope and new workflow",eq(staged[5],{path:I.selection.packet+"/ENVELOPE_ORIGINAL.py",pin:F.OriginalEnvelope.pin,mode:"100644"})&&eq(staged[6],{path:I.selection.workflow,pin:F.Workflow.pin,mode:"100644"}));
 ok("stage original transport identity literal",eq(staged[4].pin,JSON.parse(F.DonorHostedPlan.body).original.transport_controller));
 ok("stage exact actual1902 target and85 providers",eq(SC.target,{source:I.selection.source,module:I.selection.module,events:[2,0,4,2]})&&eq(SC.provider_scope,{original_pairs:83,local_four_gate_pairs:2,all_provider_builds:0,all_provider_replays:0,source_preparation_context_files:173,original_runtime_records:1497}));
 ok("disabled activation complete exact tuple",eq(ACT.controller,F.Controller.pin)&&eq(ACT.workflow,F.Workflow.pin)&&eq(ACT.plan,F.HostedPlan.pin)&&ACT.status==="DISABLED_NOT_ACTIVATED"&&ACT.stage_commit===null&&ACT.independent_control_review===null&&eq(SC.activation_template,F.ActivationTemplate.pin));
 ok("activation exact11 fields and sole child",eq(Object.keys(ACT),SC.activation_rule.exact_fields)&&eq(SC.activation_rule.sole_child_delta,[{path:I.selection.packet+"/ACTIVATE.json",status:"added"}]));
 ok("activation first run and unique review schema",SC.activation_rule.run_number===1&&SC.activation_rule.run_attempt===1&&SC.activation_rule.automatic_retry===false&&SC.activation_rule.independent_control_review_required===HP.independent_control_review.required_report_status);
 ok("all raw input pins now complete",M.pending_files.length===0&&M.missing_selected_inputs.length===0&&M.files.every(x=>x.pin&&Number.isSafeInteger(x.pin.bytes)&&x.pin.bytes>=0&&/^[0-9a-f]{64}$/.test(x.pin.sha256)&&/^[0-9a-f]{40}$/.test(x.pin.git_blob)));
 ok("fixed two original raw provider inputs",Object.values(C.local_verified_providers).every(d=>M.files.filter(x=>x.path===d.files.accepted_object.path&&eq(x.pin,d.object)).length===1&&M.files.filter(x=>x.path===d.files.publication_manifest.path&&eq(x.pin,d.files.publication_manifest.pin)).length===1));
 ok("local authority remains outside canonical registry",Object.values(C.local_verified_providers).every(x=>x.canonical_registry_promotion===false)&&P.authority_overlay.canonical_registry_admission===false);
 ok("actual provider accepted context excludes target",!Object.hasOwn(P.providers,I.selection.module)&&P.targets.length===1&&P.targets[0].source.git_blob===I.selection.source);
 ok("full final context cardinality",HP.fresh.effective_provider_count===85&&HP.fresh.fresh_context_files===173&&SC.provider_scope.source_preparation_context_files===2*85+3);
 ok("author evidence has no binary acquisition",I.custody.binary_author_acquisition===false&&I.scope.binary_provider_bytes_acquired===0&&SC.evidence.author_binary_acquisition===false);
 return {schema:"p196.actual1902-copied-provider-author-checks.v1",phase:I.phase,passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,rows,scope:I.scope};
}
