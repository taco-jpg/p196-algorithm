return function check(I,H){
const checks=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),J=JSON.parse;
const c=(name,ok,detail)=>checks.push({name,pass:!!ok,...(!ok?{detail}:{} )});
const pin=(x,p)=>eq(H.pin(x),p);
const B=I.base,MB=I.metadata,HB=I.hosted;
for(const [n,x] of Object.entries(B))if(x&&typeof x.body==="string"&&x.pin)c("base.identity."+n,pin(x.body,x.pin));
for(const x of B.targets)for(const [k,v] of Object.entries(x))if(v?.body!==undefined)c("target.identity."+x.name+"."+k,pin(v.body,v.pin));
for(const [i,x] of B.qualified.entries())c("qualified.row.identity."+i,pin(x.body,x.pin));
for(const [n,x] of Object.entries(MB))if(x?.body!==undefined)c("selected.metadata.identity."+n,pin(x.body,x.pin));
for(const [n,x] of Object.entries(HB))if(x?.body!==undefined)c("selected.hosted.identity."+n,pin(x.body,x.pin));
for(const [n,x] of Object.entries(I.receipts))c("original.receipt.identity."+n,pin(x.body,x.pin));
const rebuilt=new Function(I.metadata_builder.body)()(B,H);
for(const k of ["provider_plan","selection","guard","config","input_map"])c("rebuild."+k,rebuilt[k].body===MB[k].body);
const RH=new Function(I.hosted_builder.body)()(B,rebuilt,H,new Function(I.edit_helper.body)());
for(const k of ["tests","tuple","plan","controller","workflow","delta"])c("rebuild.hosted."+k,RH[k].body===HB[k].body);
const P=J(MB.provider_plan.body),S=J(MB.selection.body),G=J(MB.guard.body),C=J(MB.config.body),M=J(MB.input_map.body),HP=J(HB.plan.body);
const oldP=J(B.OldProviderPlan.body),oldC=J(B.OldConfig.body),oldG=J(B.OldGuard.body),oldS=J(B.OldSelection.body),oldM=J(B.OldMap.body),manifest=J(B.Manifest.body),custody=J(B.RootAdoption.body);
c("union88",Object.keys(P.providers).length===88&&P.provider_count===88&&P.original_provider_count===83&&P.local_four_gate_provider_count===5);
c("graph93_162",Object.keys(P.graph).length===93&&Object.values(P.graph).flat().filter(x=>P.graph[x]).length===162&&P.project_import_edges===162);
c("zero.pending",Object.keys(P.pending_providers).length===0&&P.pending_provider_count===0);
const visited=new Set(),visiting=new Set(),standard=new Set(P.standard_roots);let cycles=0,missing=0;
function walk(m){if(standard.has(m))return;if(!P.graph[m]){missing++;return;}if(visited.has(m))return;if(visiting.has(m)){cycles++;return;}visiting.add(m);for(const d of P.graph[m])walk(d);visiting.delete(m);visited.add(m);}
for(const t of S.targets)walk(t.module);
c("all93.reachable",visited.size===93&&cycles===0&&missing===0);
const ix=new Map(P.topological_order.map((m,i)=>[m,i]));for(const [m,ds] of Object.entries(P.graph))for(const d of ds)if(P.graph[d])c("graph.topological."+m+"."+d,ix.get(d)<ix.get(m));
for(const [m,r] of Object.entries(oldP.providers)){c("literal85."+m,JSON.stringify(P.providers[m])===JSON.stringify(r));c("basis88."+m,eq(C.provider_basis.providers[m],{source:r.source,object:r.object}));}
for(const a of B.qualified){const r=J(a.body);c("literal.Root.row."+r.module,JSON.stringify(P.providers[r.module])===JSON.stringify(r));c("Root.row.custody."+r.module,eq(r.authority.custody_adoption,B.RootAdoption.pin)&&eq(r.authority.publication_manifest,B.Manifest.pin)&&r.authority.provider_replay_allowed===false);}
c("context191",M.initial_context_file_count===191&&HP.fresh.initial_context_files===191&&2*88+3*5===191);
c("exact288.inputlist",M.files.length===288&&M.file_count===288&&eq(HP.fresh.files,M.files));
c("four.local_metadata_overlays_or_more",P.metadata_overlays.existing_local_authority_overlays.length===5);
c("all5.independent",S.targets.length===5&&S.targets.every(t=>t.queue_dependencies.length===0)&&S.queued_source_dag.every(t=>t.dependencies.length===0));
c("disabled.metadata",S.execution_authorized===false&&G.execution_authorized===false&&C.execution_authorized===false&&HP.execution.authorized===false&&HP.fresh.independent_adapter_peer===null);
c("disabled.explicit.review",HP.unresolved[0].includes("explicitly null")&&HP.independent_control_review.required_report_status==="PASS_HOSTED_FIXED_FIVE_QUEUE_ENVELOPE_REVIEW");
const initialSources=["9187de358d85e89f094769be886f58a236f07169","24c2d96d2f94ab7010a120ce8f84b99c00ba695d",...B.qualified.map(a=>J(a.body).source.git_blob)];
c("initial.local.order",eq(S.initial_local_sources,initialSources)&&Array.isArray(S.initial_local_providers)&&S.initial_local_providers.length===5);
for(const r of S.initial_local_providers){c("local.summary."+r.module,r.status==="ORIGINAL_FOUR_GATE_ACCEPTED_RAW_COPY_VERIFIED"&&eq(r.source,P.providers[r.module].source)&&eq(r.object,P.providers[r.module].object));for(const k of ["report","consumption","completion","ready","publication_manifest"])c("local.summary.evidence."+r.module+"."+k,!!r.evidence[k]?.git_blob);}
const knownFiles=new Map(M.files.map(r=>[r.path,r]));
c("paths.unique",knownFiles.size===288);for(const r of M.files){c("path.safe."+r.path,!r.path.startsWith("/")&&!r.path.split("/").some(p=>!p||p==="."||p==="..")&&r.mode===420);c("path.bound."+r.path,r.pin.bytes>=0&&r.pin.bytes<=16777216&&/^[a-f0-9]{40}$/.test(r.pin.git_blob)&&/^[a-f0-9]{64}$/.test(r.pin.sha256));}
const removedControls=new Set(["CONFIG.local.json","controls/queue_runner.py","controls/queue_policy.py","controls/queue_authority.py","controls/queue_finalizer.py","inputs/QUEUE_SELECTION.json","inputs/PROVIDER_PLAN.json","inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json"]);
let reused=0;for(const r of oldM.files)if(!removedControls.has(r.path)&&!r.path.startsWith("inputs/targets/")){reused++;const n=knownFiles.get(r.path);c("literal.old.path."+r.path,!!n&&eq(n.pin,r.pin)&&n.mode===r.mode);}
c("reused186.rows",reused===186);
c("map.noTrace.noG46",!Object.values(P.providers).some(r=>["e44680771ef84e9ac21ff60c273bb7a34bcef429","a438961c93d4b40707a4db81402d78d895d1c56c"].includes(r.source.git_blob)));
c("all7.binary.pins",M.files.filter(r=>r.path.endsWith(".olean")).length===7);
c("original.fixture.count",HP.preflight.test_only_fixture_paths===36&&eq(HP.preflight.test_only_fixture_sources,J(B.NativePlan.body).preflight.test_only_fixture_sources));
for(const r of C.immutable_inputs)c("immutable.file."+r.path,eq(knownFiles.get(r.path)?.pin,r.pin));
c("immutable.count",C.immutable_inputs.length===287);
c("nine.controls",eq(HP.fresh.adapter,B.Runner.pin)&&eq(HP.fresh.config,MB.config.pin)&&eq(HP.fresh.guard,MB.guard.pin)&&eq(HP.fresh.input_map,MB.input_map.pin)&&eq(HP.fresh.policy,B.Policy.pin)&&eq(HP.fresh.authority,B.Authority.pin)&&eq(HP.fresh.finalizer,B.Finalizer.pin)&&eq(HP.fresh.selection,MB.selection.pin)&&eq(HP.fresh.provider_plan,MB.provider_plan.pin));
c("count873_44",G.consumed_source_ids.length===873&&new Set(G.consumed_source_ids).size===873&&G.consumed_count===873&&G.reserved_source_ids.length===44);
c("original13.markers",eq(G.post_basis_entries.slice(0,13),oldG.post_basis_entries)&&G.post_basis_entries.length===18);
c("original.reserve22",eq(C.base_root_reserved_sources,oldG.root_reserved_sources)&&C.base_root_reserved_sources.length===22&&G.root_reserved_sources.length===27);
const sources=S.targets.map(t=>t.source.git_blob);
c("unentered.current5",sources.every(s=>!G.consumed_source_ids.includes(s)&&!G.reserved_source_ids.includes(s)));
c("allold5.consumed",oldS.targets.every(t=>G.consumed_source_ids.includes(t.source.git_blob)));
c("failedActual.retained",G.consumed_source_ids.includes("a060844dafb2edd2fb85ed079c0d6a38896c7f85")&&!G.consumed_source_ids.includes("58f76812bc65a3dbabee7c5afc8f94f35e03ae4a"));
c("original.guard.inputs",eq(C.fresh_authority.path,oldC.fresh_authority.path)&&eq(G.inputs,oldG.inputs)&&eq(G.guards,oldG.guards));
for(let i=0;i<S.targets.length;i++){
 const t=S.targets[i],x=B.targets[i],plan=J(x.plan.body),old=plan.targets[0],peer=J(x.peer.body),spec=t.spec;
 c("target.literal."+t.module,eq(t.source,x.source.pin)&&eq(t.full,x.full.pin)&&eq(t.imported,x.imported.pin)&&eq(old.source,t.source)&&eq(old.audit,t.full)&&eq(old.imported_audit,t.imported));
 c("target.spec."+t.module,eq(H.pin(JSON.stringify(spec,null,2)+"\n"),t.files.spec.pin)&&spec.enabled===false&&spec.required_leaf_stage_count===4&&eq(spec.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
 c("target.events."+t.module,eq(t.events,i<2?[1,0,2,1]:[3,0,6,3])&&eq(t.events,[spec.source_queries.length,0,spec.imported_axiom_queries.length,spec.audit_queries.length]));
 c("target.audit.examples."+t.module,(x.full.body.match(/^example\b/gm)||[]).length===spec.literal_declarations);
 let selected=peer.selected??peer;
 if(t.source_peer_format==="SELECTED_GIT_IDS_FAILED_PACKET")selected={source:{git_blob:peer.selected_source},full:{git_blob:peer.selected_full},imported:{git_blob:peer.selected_imported},plan:{git_blob:peer.selected_plan}};
 for(const [kind,f] of [["source","source"],["full","audit"],["imported","imported_axiom"],["plan","plan"]])c("target.peer."+t.module+"."+kind,selected[kind].git_blob===t.files[f].pin.git_blob);
 c("target.peer.status."+t.module,peer.schema===t.source_peer_schema&&peer.status===t.source_peer_status&&(peer.failed??peer.failures)===0);
 for(const [kind,xkey] of [["source","source"],["audit","full"],["imported_axiom","imported"]]){
 const txt=x[xkey].body,cmds=txt.split("\n").filter(l=>l.trimStart().startsWith("#")),ns=old.query_names[0].split(".").slice(0,-1).join(".");
 c("target.commands."+t.module+"."+kind,eq(cmds,spec[kind+"_commands"]));
 const queries=cmds.map(line=>{const z=line.match(/^#(check|print axioms) ([A-Za-z0-9_.]+)$/);if(!z)return null;return[z[1]==="check"?"check":"axioms",z[2].includes(".")?z[2]:ns+"."+z[2]]});
 c("target.queries."+t.module+"."+kind,eq(queries,spec[kind+"_queries"]));
 c("target.imports."+t.module+"."+kind,eq([...txt.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),spec[kind+"_imports"]));
 }
}
function inverse(body,edits){for(const r of [...edits].reverse())for(const at of r.positions.map((p,i)=>p+i*(r.after.length-r.before.length)).reverse()){if(body.slice(at,at+r.after.length)!==r.after)throw Error("Inverse mismatch");body=body.slice(0,at)+r.before+body.slice(at+r.after.length);}return body;}
const od=J(I.original_operative_delta.body),rd=J(I.root_rows_delta.body);
for(const [kind,n] of [["policy","Policy"],["authority","Authority"],["tests","Tests"]])c("operative.full.inverse."+kind,inverse(B[n].body,od.components[kind].edits)===B["Old"+n].body);
const re=rd.changes.find(x=>x.name==="runner").exact_edit,run=B.Runner.body;
c("Rootrow.runner.selected",run.slice(re.offset,re.offset+re.after.length)===re.after);
const intermediate=run.slice(0,re.offset)+re.before+run.slice(re.offset+re.after.length);
c("operative.full.inverse.runner",inverse(intermediate,od.components.runner.edits)===B.OldRunner.body);
const hd=J(HB.delta.body);for(const [name,old] of [["controller","NativeController"],["workflow","NativeWorkflow"],["transport_tests","TransportTests"]])c("hosted.full.inverse."+name,inverse(HB[name==="transport_tests"?"tests":name].body,hd[name].edits)===B[old].body);
function funcs(s){return Object.fromEntries([...s.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)].map((m,i,all)=>[m[1],s.slice(m.index,all[i+1]?.index??s.indexOf('\nif __name__',m.index)>0?s.indexOf('\nif __name__',m.index):s.length)]));}
for(const name of ["staged_contents_metadata","staged_input_binding","stage_queue","load_original","bounded_diagnostics"]){const a=B.NativeController.body.indexOf("def "+name+"("),b=HB.controller.body.indexOf("def "+name+"(");const end=(s,n)=>{const j=s.indexOf("\ndef ",n+1),k=s.indexOf("\nif __name__",n+1);return Math.min(j<0?s.length:j,k<0?s.length:k)};c("literal.transport.function."+name,B.NativeController.body.slice(a,end(B.NativeController.body,a))===HB.controller.body.slice(b,end(HB.controller.body,b)));}
c("bound.only320",HB.controller.body.includes("1<=len(files)<=320")&&!HB.controller.body.includes("1<=len(files)<=256")&&eq(HP.staged_input_transport,J(B.NativePlan.body).staged_input_transport));
c("all50.pure.gates",eq(HP.preflight.counts,[14,8,18])&&HP.preflight.transport_count===10&&(B.Tests.body.match(/    def test_\d\d_/g)||[]).length===18&&(HB.tests.body.match(/    def test_\d\d_/g)||[]).length===10);
c("literal.original14donor8",eq(HP.preflight.original_pin,I.originals.Original14.pin)&&eq(HP.preflight.donor_pin,I.originals.Donor8.pin));
c("stage.limits.literal",eq(HP.execution.stage_limits,J(B.NativePlan.body).execution.stage_limits)&&eq(C.limits,oldC.limits)&&eq(C.queue_limits,oldC.queue_limits));
c("workflow.newroute",HB.workflow.body.includes("root972-fixed-five-queue3-once/ACTIVATE.json")&&!HB.workflow.body.includes("root972-fixed-five-queue2-preflight-repair"));
c("workflow.permissions",HB.workflow.body.includes("contents: read\n  actions: read")&&!HB.workflow.body.includes("contents: write")&&!HB.workflow.body.includes("actions: write"));
const q=J(I.receipts.queue_result.body),qd=J(I.receipts.queue_completion.body),base=J(I.receipts.queue_ready.body),basis=J(I.originals.BasisReady.body),oldSourceOrder=oldS.targets.map(t=>t.source.git_blob);
c("queued.original.partial",q.native_processes===17&&qd.native_processes===17&&q.qualified_accepted_sources.length===4&&eq(q.final_shared_integrity_errors,[])&&q.provider_replays===0&&q.provider_builds===0);
c("queued.original.runtime1497",base.runtime_records.length===1497&&eq(base.runtime_records,basis.runtime_records));
const member=new Map(manifest.selected.map(r=>[r.role,r]));
for(const row of B.qualified){
 const r=J(row.body),s=r.source.git_blob,d=C.local_verified_providers[r.module],index=oldSourceOrder.indexOf(s);
 const R=role=>J(I.receipts[s+"/"+role].body);
 c("queued.roles27."+s,Object.keys(d.files).length===27&&d.provider_execution_permitted===false&&d.canonical_registry_promotion===false);
 for(const role of ["report","completion","source_consumption","ready","promotion","accepted_object","stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit"])c("queued.published."+s+"."+role,eq(d.files[role].pin,member.get(s+"/"+role).original));
 c("queued.qualified.literal."+s,eq(P.providers[r.module],r)&&eq(d.files.qualified_row.pin,row.pin)&&eq(d.files.custody_adoption.pin,B.RootAdoption.pin));
 const report=R("report"),done=R("completion"),marker=R("source_consumption"),ready=R("ready"),promotion=R("promotion"),prior=q.promotions.filter(p=>oldSourceOrder.indexOf(p.source.git_blob)<index);
 c("queued.accepted."+s,report.status==="PASS_LOCAL_ALL_FOUR_GATES"&&done.accepted===true&&done.actual_stages===4&&report.stages.length===4&&report.stages.every(t=>t.status==="PASS"&&t.returncode===0));
 c("queued.report.pin."+s,eq(done.result,d.files.report.pin)&&eq(done.source_consumption,d.files.source_consumption.pin)&&eq(report.source_consumption.pin,d.files.source_consumption.pin));
 c("queued.prior.promotions."+s,eq(ready.promoted,prior)&&eq(report.fixed_queue_context.prior_promotions,prior)&&ready.provider_count===85+prior.length&&ready.context_files.length===185+prior.length);
 c("queued.runtime."+s,eq(ready.runtime_records,base.runtime_records));
 c("queued.marker."+s,marker.source===s&&eq(marker.fixed_queue_ready,d.files.ready.pin)&&eq(marker.fresh_authority,B.OldGuard.pin)&&marker.automatic_reentry_allowed===false);
 for(let i=0;i<4;i++){const stage=report.stages[i];c("queued.stage."+s+"."+i,stage.kind===["compile","default_replay","imported_axiom_audit","full_literal_audit"][i]&&(stage.query_outputs??0)===d.query_events[i]&&stage.effective_limits.cpu_count===1&&stage.effective_limits.cpu_seconds===600&&stage.effective_limits.memory_bytes===8589934592&&Number(stage.effective_limits.wall_seconds)>0&&Number(stage.effective_limits.wall_seconds)<=600);c("queued.stage.pin."+s+"."+i,stage.log.bytes===d.files["stage_"+stage.kind].pin.bytes&&stage.log.sha256===d.files["stage_"+stage.kind].pin.sha256);}
 const ob=report.generated_objects_preserved.filter(o=>o.module===r.module);
 c("queued.object.accepted."+s,ob.length===1&&ob[0].component_accepted===true&&ob[0].logical_git_blob===r.object.git_blob&&ob[0].bytes===r.object.bytes&&ob[0].sha256===r.object.sha256&&eq(member.get(s+"/work_object").original,r.object));
 c("queued.promotion."+s,eq(promotion.authority.source,r.source)&&eq(promotion.authority.object,r.object)&&promotion.authority.provider_replay_allowed===false&&promotion.protected_shared_object.permissions===292);
 for(const old of base.restored_accepted_objects){const p=P.providers[old.module];c("queued.original85."+s+"."+old.module,old.source_git_blob===p.source.git_blob&&old.source_identity.bytes===p.source.bytes&&old.source_identity.sha256===p.source.sha256&&old.object_git_blob===p.object.git_blob&&old.bytes===p.object.bytes&&old.sha256===p.object.sha256&&old.provider_compilation_or_replay===false);}
}
c("Root203.custody",custody.schema==="P196_QUEUE2_ORIGINAL_CUSTODY_ADOPTION_V1"&&custody.native_calls===0&&custody.provider_replays===0&&eq(custody.manifest,B.Manifest.pin));
const stage=J(I.stage.body),act=J(I.activation.body),contract=J(I.review_contract.body),packet="research/checkpoints/root972-fixed-five-queue3-once";
c("stage.unique297",stage.files.length===297&&new Set(stage.files.map(r=>r.path)).size===297);
const stageMap=new Map(stage.files.map(r=>[r.path,r]));
for(const r of M.files)c("stage.input."+r.path,eq(stageMap.get(packet+"/files/"+r.path)?.pin,r.pin)&&stageMap.get(packet+"/files/"+r.path)?.mode==="100644");
c("stage.controller",eq(stageMap.get(packet+"/CONTROLLER.py").pin,HB.controller.pin));
c("stage.plan",eq(stageMap.get(packet+"/PLAN.json").pin,HB.plan.pin));
c("stage.workflow",eq(stageMap.get(stage.workflow_path).pin,HB.workflow.pin));
c("stage.activation.path",stage.activation_rule.sole_child_delta.length===1&&stage.activation_rule.sole_child_delta[0].path===stage.packet_path+"/ACTIVATE.json"&&stage.activation_rule.sole_child_delta[0].status==="added");
c("activation.disabled",act.status==="DISABLED_NOT_AUTHORIZED"&&act.stage_commit===null&&act.independent_control_review===null&&eq(act.source_order,sources));
c("activation.exact.tuple",eq(act.controller,HB.controller.pin)&&eq(act.workflow,HB.workflow.pin)&&eq(act.plan,HB.plan.pin));
c("review.acyclic.nine",contract.acyclic_adapter_report.required_pin_fields.length===9&&contract.acyclic_adapter_report.may_not_depend_on.includes("hosted_plan")&&contract.acyclic_adapter_report.may_not_depend_on.includes("activation"));
c("stage.original.preflights",eq(stageMap.get(packet+"/PREFLIGHT_ORIGINAL.py").pin,HP.preflight.original_pin)&&eq(stageMap.get(packet+"/PREFLIGHT_DONOR.py").pin,HP.preflight.donor_pin));
c("stage.new.preflights",eq(stageMap.get(packet+"/PREFLIGHT_QUEUE.py").pin,HP.preflight.queue_pin)&&eq(stageMap.get(packet+"/PREFLIGHT_STAGED_TRANSPORT.py").pin,HP.preflight.transport_pin));
const failures=checks.filter(x=>!x.pass);
return{schema:"P196_QUEUE3_AUTHOR_EXACT_CHECK_RESULT_V1",status:failures.length?"FAILED_AUTHOR_CHECKS":"PASS_SOURCE_METADATA_ONLY",checks:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,comparisons:checks,python_tests:"NOT_RUN",native_calls:0,provider_replays:0};
};