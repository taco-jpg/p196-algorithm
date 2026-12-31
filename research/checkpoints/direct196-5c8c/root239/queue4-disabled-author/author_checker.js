return function check(I,H){
const checks=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),J=JSON.parse;
const c=(name,ok,detail)=>checks.push({name,pass:!!ok,...(!ok?{detail}:{} )});
const cached=new Map();function identity(a,label){const old=cached.get(a.pin.git_blob);if(old!==undefined){c("same.bytes."+label,old===a.body);return;}cached.set(a.pin.git_blob,a.body);c("identity."+label,eq(H.pin(a.body),a.pin));}
function scan(x,path){if(!x||typeof x!=="object")return;if(typeof x.body==="string"&&x.pin){identity(x,path);return;}for(const[k,v]of Object.entries(x))scan(v,path+"."+k);}
scan(I,"input");
const edit=new Function(I.edit_helper.body)(),RO=new Function(I.operative_builder.body)()(I.operative_inputs,H,edit);
for(const k of ["runner","policy","authority","finalizer","local_rules"])c("rebuild.operative."+k,RO[k].body===I.operative[k].body);
const RT=new Function(I.test_builder.body)()(I.test_inputs,H,edit);c("rebuild.queue_tests",RT.body===I.tests.body);
const RM=new Function(I.metadata_builder.body)()(I.metadata_inputs,H);
for(const k of ["provider_plan","selection","guard","config","input_map","overlays"])c("rebuild.metadata."+k,RM[k].body===I.metadata[k].body);
const RH=new Function(I.hosted_builder.body)()(I.hosted_inputs,RM,H,edit);
for(const k of ["tests","tuple","plan","controller","workflow","delta"])c("rebuild.hosted."+k,RH[k].body===I.hosted[k].body);
const M=J(I.metadata.input_map.body),C=J(I.metadata.config.body),G=J(I.metadata.guard.body),S=J(I.metadata.selection.body),P=J(I.metadata.provider_plan.body),HP=J(I.hosted.plan.body);
const oldM=J(I.metadata_inputs.old_map.body),oldC=J(I.metadata_inputs.old_config.body),oldG=J(I.metadata_inputs.old_guard.body),oldS=J(I.metadata_inputs.old_selection.body),closure=J(I.metadata_inputs.source_closure.body);
const O=I.operative,OI=I.operative_inputs,HM=I.hosted_inputs;
function inverse(body,edits){for(const r of [...edits].reverse())for(const at of r.positions.map((p,i)=>p+i*(r.after.length-r.before.length)).reverse()){if(body.slice(at,at+r.after.length)!==r.after)throw Error("Inverse mismatch "+r.label);body=body.slice(0,at)+r.before+body.slice(at+r.after.length);}return body;}
for(const k of ["runner","policy","authority"])c("inverse.operative."+k,inverse(O[k].body,O[k].edits)===OI[k].body&&eq(O[k].original,OI[k].pin));
c("inverse.queue_tests",inverse(I.tests.body,I.tests.edits)===I.test_inputs.tests.body);
for(const [k,old]of [["controller","old_controller"],["workflow","old_workflow"],["tests","transport_tests"]])c("inverse.hosted."+k,inverse(I.hosted[k].body,I.hosted[k].edits)===HM[old].body);
function blocks(s){const out={},all=[...s.matchAll(/^(?:def|class)\s+([A-Za-z0-9_]+)/gm)];for(let i=0;i<all.length;i++){const a=all[i].index,z=all[i+1]?.index??s.length,main=s.indexOf("\nif __name__",a);out[all[i][1]]=s.slice(a,main>=0&&main<z?main:z).trimEnd();}return out;}
function literalBlocks(old,now,changed,label){const a=blocks(old),b=blocks(now);c(label+".names",eq(Object.keys(a),Object.keys(b)));for(const [n,v]of Object.entries(a))if(!changed.includes(n))c(label+"."+n,b[n]===v);}
literalBlocks(OI.runner.body,O.runner.body,["bind_support","source_peer_binding","configuration","provider_inputs","validate_selection","build_context","verify_shared","prepare","run"],"literal.runner");
literalBlocks(OI.policy.body,O.policy.body,["validate_selection","require_selected"],"literal.policy");
literalBlocks(HM.old_controller.body,I.hosted.controller.body,["validate_plan","main"],"literal.hosted");
c("finalizer.literal",O.finalizer.body===OI.finalizer.body&&eq(C.controls.finalizer.pin,O.finalizer.pin));
c("donor.literal.identity",eq(C.donor_adapter,I.originals.SingletonDonor.pin)||eq(C.donor_adapter.pin,I.originals.SingletonDonor.pin));
c("all50.pure.gates",eq(HP.preflight.counts,[14,8,18])&&HP.preflight.transport_count===10&&(I.tests.body.match(/^    def test_\d\d_/gm)||[]).length===18&&(I.hosted.tests.body.match(/^    def test_\d\d_/gm)||[]).length===10);
c("original14donor8.literal",eq(HP.preflight.original_pin,I.originals.Original14.pin)&&eq(HP.preflight.donor_pin,I.originals.Donor8.pin));
c("transport.onlytwo.constants",I.hosted.tests.edits.length===2&&I.hosted.tests.body.includes(I.tests.pin.git_blob)&&I.hosted.tests.body.includes("self.assertEqual(len(rows),300)"));
c("realdependency.tests",I.tests.body.includes('dep=P.FIXED[2][0];last=P.FIXED[3][0]')&&I.tests.body.includes('"SKIPPED_DEPENDENCY",[dep]')&&I.tests.body.includes('self.assertIsNone(states[last]["consumption"])')&&I.tests.body.includes('[[],[],[],[dep],[]]'));
c("seventhpeer.tests",I.tests.body.includes('"NESTED_SELECTED_GIT_IDS_FAILED_PACKET"')&&I.tests.body.includes('bad["selected"]["source"]="c"*40'));
c("sixactualcustody.tests",I.tests.body.includes("test_17_six_actual_original_singletons_validate_without_execution")&&I.tests.body.includes("test_18_singleton_provider_rejects_pending_custody_changed_bytes_and_wrong_authority")&&I.tests.body.includes('donor.verified_local_provider_inputs(config,plan,base,module)'));
c("bounds.literal",eq(C.limits,oldC.limits)&&eq(C.queue_limits,oldC.queue_limits)&&eq(S.limits,oldS.limits)&&eq(HP.execution.stage_limits,J(HM.old_plan.body).execution.stage_limits));
c("limits.exact",C.limits.cpu_count===1&&C.limits.wall_seconds===600&&C.limits.cpu_seconds===600&&C.limits.memory_bytes===8589934592&&C.queue_limits.queue_seconds===3900&&C.queue_limits.max_native_processes===20&&C.queue_limits.provider_builds===0&&C.queue_limits.provider_replays===0);
c("transport.bounds.literal",eq(HP.staged_input_transport,J(HM.old_plan.body).staged_input_transport)&&I.hosted.controller.body.includes("1<=len(files)<=320"));
c("workflow.readonly",I.hosted.workflow.body.includes("contents: read\n  actions: read")&&!I.hosted.workflow.body.includes("contents: write")&&!I.hosted.workflow.body.includes("actions: write"));
c("workflow.unique",I.hosted.workflow.body.includes("root972-fixed-five-queue4-once/ACTIVATE.json")&&!I.hosted.workflow.body.includes("root972-fixed-five-queue3-once"));
c("89providers",Object.keys(P.providers).length===89&&P.provider_count===89&&P.original_provider_count===83&&P.local_four_gate_provider_count===6);
c("94nodes164edges",Object.keys(P.graph).length===94&&Object.values(P.graph).flat().filter(x=>P.graph[x]).length===164&&P.project_import_edges===164);
c("zeroexternalpending",Object.keys(P.pending_providers).length===0&&P.pending_provider_count===0);
const localModules=Object.keys(C.local_verified_providers),visited=new Set(),visiting=new Set(),standard=new Set(P.standard_roots);let missing=0,cycles=0;
function walk(m){if(standard.has(m))return;if(!P.graph[m]){missing++;return;}if(visited.has(m))return;if(visiting.has(m)){cycles++;return;}visiting.add(m);for(const d of P.graph[m])walk(d);visiting.delete(m);visited.add(m);}
for(const t of S.targets)walk(t.module);c("all94reachable",visited.size===94&&!missing&&!cycles);
const ix=new Map(P.topological_order.map((m,i)=>[m,i]));for(const [m,ds]of Object.entries(P.graph))for(const d of ds)if(P.graph[d])c("topological."+m+"."+d,ix.get(d)<ix.get(m));
for(const [m,r]of Object.entries(P.providers)){c("basis.pair."+m,eq(C.provider_basis.providers[m],{source:r.source,object:r.object}));if(!localModules.includes(m))c("literal.original83."+m,JSON.stringify(r)===JSON.stringify(closure.providers[m]));}
c("sixactualoriginals",localModules.length===6&&S.initial_local_providers.length===6&&eq(S.initial_local_sources,localModules.map(m=>P.providers[m].source.git_blob)));
c("twoauthorityoverlays",P.native_metadata_overlays.length===2&&eq(P.native_metadata_overlays,J(I.metadata.overlays.body).overlays));
for(const r of P.native_metadata_overlays){const a={...r.source_plan_row},b={...r.native_row};delete a.status;delete a.authority;delete b.status;delete b.authority;c("overlay.onlyauthority."+r.module,eq(a,b)&&eq(P.providers[r.module],r.native_row)&&eq(closure.providers[r.module],r.source_plan_row));}
const sources=S.targets.map(t=>t.source.git_blob),modules=S.targets.map(t=>t.module);
c("exacttargets",eq(sources,["58c3e67027b8d8d69b2b145c344c428b8ad236c1","f9f5620e824293c164cfd44d2a981e62059ddefd","aaa7ab06133679fb256099f5fc4a21eb1324c5bd","16422e69f0822a7499c2984e4151aedc07a31d27","e4d955538e00b1e4865aab7ea369b4d3a8fc05b7"]));
c("oneinternaledge",eq(S.targets.map(t=>t.queue_dependencies),[[],[],[],[sources[2]],[]])&&P.internal_target_edges.length===1&&eq(S.queued_source_dag.map(t=>t.dependencies),[[],[],[],[sources[2]],[]]));
c("193context",M.initial_context_file_count===193&&HP.fresh.initial_context_files===193&&2*89+3*5===193);
c("300stagefiles",M.files.length===300&&M.file_count===300&&eq(HP.fresh.files,M.files));
const known=new Map(M.files.map(r=>[r.path,r]));
c("paths.unique",known.size===300);
for(const r of M.files){c("safe.path."+r.path,!r.path.startsWith("/")&&!r.path.split("/").some(p=>!p||p==="."||p==="..")&&r.mode===420);c("exact.pin."+r.path,r.pin.bytes>=0&&r.pin.bytes<=16777216&&/^[a-f0-9]{40}$/.test(r.pin.git_blob)&&/^[a-f0-9]{64}$/.test(r.pin.sha256));}
const changing=new Set(["CONFIG.local.json","controls/queue_runner.py","controls/queue_policy.py","controls/queue_authority.py","controls/queue_finalizer.py","inputs/QUEUE_SELECTION.json","inputs/PROVIDER_PLAN.json","inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json"]);
let inherited=0,removed=0;
for(const r of oldM.files){if(changing.has(r.path)||r.path.startsWith("inputs/targets/"))continue;if(r.path.startsWith("inputs/local_verified/queue2/")){removed++;c("unusedremoved."+r.path,!known.has(r.path));continue;}inherited++;c("literal.inherited."+r.path,eq(known.get(r.path)?.pin,r.pin)&&known.get(r.path)?.mode===r.mode);}
c("inherited208removed42",inherited===208&&removed===42);
c("sixbinaryobjects",M.files.filter(r=>r.path.endsWith(".olean")).length===6&&M.test_only_fixture_sources.length===0);
c("donor36fixturepaths",M.files.filter(r=>r.path.startsWith("inputs/local_verified/6f47/")||r.path.startsWith("inputs/local_verified/45bbb6/")).length===36&&M.donor8_fixture_scope.additional_native_nodes===0);
for(const r of C.immutable_inputs)c("immutable."+r.path,eq(known.get(r.path)?.pin,r.pin));
c("immutable299",C.immutable_inputs.length===299);
c("ninecontrolpins",eq(HP.fresh.adapter,O.runner.pin)&&eq(HP.fresh.config,I.metadata.config.pin)&&eq(HP.fresh.guard,I.metadata.guard.pin)&&eq(HP.fresh.input_map,I.metadata.input_map.pin)&&eq(HP.fresh.policy,O.policy.pin)&&eq(HP.fresh.authority,O.authority.pin)&&eq(HP.fresh.finalizer,O.finalizer.pin)&&eq(HP.fresh.selection,I.metadata.selection.pin)&&eq(HP.fresh.provider_plan,I.metadata.provider_plan.pin));
c("disabledselection",S.execution_authorized===false&&G.execution_authorized===false&&C.execution_authorized===false&&HP.execution.authorized===false&&HP.fresh.independent_adapter_peer===null);
c("noinventedready",HP.fresh.actual_ready===null&&HP.authoring_status.native_calls===0&&HP.authoring_status.activation===false);
c("queue3missingexplicit",eq(HP.fresh.pending_files,M.pending_files)&&M.pending_files.length===(I.metadata_inputs.queue3_result?0:1)&&G.required_previous_queue3_outcome.complete_result_available===!!I.metadata_inputs.queue3_result);
c("bounded87844",G.consumed_source_ids.length===878&&new Set(G.consumed_source_ids).size===878&&G.consumed_count===878&&G.reserved_source_ids.length===44);
c("old18entriesliteral",eq(G.post_basis_entries.slice(0,18),oldG.post_basis_entries)&&G.post_basis_entries.length===23);
c("old27reservationliteral",eq(C.base_root_reserved_sources,oldG.root_reserved_sources)&&C.base_root_reserved_sources.length===27&&G.root_reserved_sources.length===32&&eq(G.root_reserved_sources.slice(0,27),oldG.root_reserved_sources));
c("fiveunentered",sources.every(s=>!G.consumed_source_ids.includes(s)&&!G.reserved_source_ids.includes(s)));
c("allqueue3consumed",oldS.targets.every(t=>G.consumed_source_ids.includes(t.source.git_blob)));
c("failed41cpreserved",G.consumed_source_ids.includes("41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0")&&!Object.values(P.providers).some(r=>r.source.git_blob==="41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0"));
c("noqueue3provider",oldS.targets.every(t=>!Object.values(P.providers).some(r=>r.source.git_blob===t.source.git_blob)));
c("originalguardsliteral",eq(G.inputs,oldG.inputs)&&eq(G.guards,oldG.guards)&&eq(G.reserved_source_ids,oldG.reserved_source_ids));
const outcome=J(I.metadata_inputs.queue3_outcome.body),prior=C.preceding_fixed_queue3;
const done=J(I.metadata_inputs.receipts[prior.completion.pin.git_blob].body);
c("actualqueue3identity",prior.run_id===53039924746&&prior.job_id===164236622218&&prior.head==="510bdb0092e7387f27442ab60dd7b4fe305544af"&&eq(prior.source_order,oldS.targets.map(t=>t.source.git_blob))&&eq(prior,G.preceding_fixed_queue3));
c("actualqueue3completion",eq(done,outcome.completion)&&done.native_processes===17&&done.provider_builds===0&&done.provider_replays===0&&done.final_shared_integrity_errors.length===0&&done.accepted.length===4);
for(let i=0;i<prior.entries.length;i++){const e=prior.entries[i],a=J(I.metadata_inputs.receipts[e.consumption.pin.git_blob].body),b=J(I.metadata_inputs.receipts[e.completion.pin.git_blob].body);c("queue3receipt."+i,a.source===b.source&&a.source===prior.source_order[i]&&a.module===b.module&&a.module===e.module&&a.automatic_reentry_allowed===false&&eq(a.adapter,prior.adapter)&&eq(a.config,prior.config)&&eq(a.fresh_authority,prior.guard.pin)&&eq(b.source_consumption,e.consumption.pin)&&b.accepted===(i!==2)&&b.actual_stages===(i===2?1:4)&&eq(G.post_basis_entries[18+i].pin,e.consumption.pin));}
if(I.metadata_inputs.queue3_result){const q=J(I.metadata_inputs.queue3_result.body);c("wholequeue3result",eq(I.metadata_inputs.queue3_result.pin,done.result)&&q.native_processes===17&&eq(q.qualified_accepted_sources,done.accepted)&&q.final_shared_integrity_errors.length===0);for(const e of prior.entries){const s=q.targets[e.source];c("wholequeue3state."+e.source,eq(s.consumption,e.consumption.pin)&&eq(s.completion,e.completion.pin)&&s.module===e.module&&s.native_processes===e.actual_stages&&s.status===(e.accepted?"ACCEPTED_FOUR_GATES":"FAILED_CONSUMED"));}}
const names=["Four","Two","First","Last","Low"],expected=[[5,0,10,5],[6,0,12,6],[1,0,2,1],[1,0,2,1],[2,0,4,2]];
for(let i=0;i<5;i++){
 const t=S.targets[i],x=I.metadata_inputs.targets[names[i]],plan=J(x.plan.body),tr=plan.targets.find(r=>r.module===t.module),spec=t.spec,peer=J(x.peer.body);
 c("target.literal."+t.module,eq(t.source,x.source.pin)&&eq(t.full,x.full.pin)&&eq(t.imported,x.imported.pin)&&eq(tr.source,t.source)&&eq(tr.audit,t.full)&&eq(tr.imported_audit,t.imported));
 c("target.spec."+t.module,eq(H.pin(JSON.stringify(spec,null,2)+"\n"),t.files.spec.pin)&&spec.enabled===false&&spec.automatic_retry===false&&spec.required_leaf_stage_count===4&&eq(spec.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
 c("target.events."+t.module,eq(t.events,expected[i])&&eq(t.events,[spec.source_queries.length,0,spec.imported_axiom_queries.length,spec.audit_queries.length]));
 c("target.fullexamples."+t.module,(x.full.body.match(/^example\b/gm)||[]).length===spec.literal_declarations);
 let selected=peer.selected??peer;
 for(const [kind,f]of [["source","source"],["full","audit"],["imported","imported_axiom"],["plan","plan"]]){const got=t.source_peer_format==="NESTED_SELECTED_GIT_IDS_FAILED_PACKET"?selected[kind]:selected[kind].git_blob;c("target.peer."+t.module+"."+kind,got===t.files[f].pin.git_blob);}
 c("target.peerstatus."+t.module,peer.schema===t.source_peer_schema&&peer.status===t.source_peer_status&&(peer.failed??peer.failures)===0);
 for(const [kind,xkey]of [["source","source"],["audit","full"],["imported_axiom","imported"]]){
  const txt=x[xkey].body,commands=txt.split("\n").filter(l=>l.trimStart().startsWith("#")),ns=spec.source_queries[0][1].split(".").slice(0,-1).join(".");
  c("target.commands."+t.module+"."+kind,eq(commands,spec[kind+"_commands"]));
  c("target.queries."+t.module+"."+kind,eq(commands.map(line=>{const m=line.match(/^#(check|print axioms) ([A-Za-z0-9_.]+)$/);return m?[m[1]==="check"?"check":"axioms",m[2].includes(".")?m[2]:ns+"."+m[2]]:null;}),spec[kind+"_queries"]));
  c("target.imports."+t.module+"."+kind,eq([...txt.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),spec[kind+"_imports"]));
 }
}
const basis=J(I.originals.BasisReady.body),rules=J(O.local_rules.body);
for(const [m,d]of Object.entries(C.local_verified_providers)){
 const raw=I.local_original_raw[m],doc=k=>J(raw[k].body),r=P.providers[m],q=rules[m];
 const report=doc("report"),completion=doc("completion"),marker=doc("source_consumption"),ready=doc("ready"),config=doc("config"),guard=doc("guard"),target=doc("target"),oldplan=doc("plan"),publication=doc("publication_manifest");
 c("local18roles."+m,Object.keys(d.files).length===18&&Object.keys(raw).length===17&&d.status==="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY"&&d.provider_execution_permitted===false);
 c("localrowauthority."+m,r.status==="LOCAL_FOUR_GATE_VERIFIED"&&eq(r.source,d.source)&&eq(r.object,d.object)&&eq(r.authority.report,d.files.report.pin)&&eq(r.authority.completion,d.files.completion.pin)&&eq(r.authority.source_consumption,d.files.source_consumption.pin)&&r.authority.canonical_registry_admission===false);
 for(const [role,a]of Object.entries(raw))c("localrawpin."+m+"."+role,eq(a.pin,d.files[role].pin));
 c("localpublication."+m,publication.repository==="taco-jpg/p196-algorithm"&&publication.target_module===m&&publication.target_source===d.source.git_blob&&publication.original_run===d.original_run.run_id&&publication.original_job===d.original_run.job_id&&publication.original_head===d.original_run.head&&publication.publication_run===d.publication_run.run_id);
 for(const role of ["report","completion","source_consumption","ready","accepted_object","stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit"]){const rows=publication.selected.filter(r=>r.role===role);c("localpublishedmember."+m+"."+role,rows.length===1&&eq(rows[0].original,d.files[role].pin));}
 c("localreportlinks."+m,eq(completion.result,d.files.report.pin)&&eq(completion.source_consumption,d.files.source_consumption.pin)&&eq(report.source_consumption.pin,d.files.source_consumption.pin));
 c("localfourpass."+m,completion.module===m&&marker.module===m&&completion.source===d.source.git_blob&&marker.source===d.source.git_blob&&marker.automatic_reentry_allowed===false&&completion.status==="PASS_LOCAL_ALL_FOUR_GATES"&&report.status===completion.status&&completion.accepted===true&&completion.actual_stages===4&&completion.started_stages===4&&completion.not_run_stages.length===0&&completion.provider_executions===0&&eq(report.target_order,[m])&&eq(report.accepted_modules,[m])&&report.final_input_integrity_errors.length===0&&report.local_final_integrity_errors.length===0);
 c("localreadylinks."+m,eq(marker.ready,d.files.ready.pin)&&eq(marker[q.ready_key],d.files.ready.pin)&&eq(report[q.report_context_key].ready,d.files.ready.pin));
 for(const role of ["config","adapter"])c("localcontrol."+m+"."+role,eq(marker[role],d.files[role].pin)&&eq(ready[role],d.files[role].pin));
 c("localguard."+m,eq(marker.fresh_authority,d.files.guard.pin)&&eq(marker.reservation,d.files.guard.pin)&&eq(marker.current_consumption,d.files.guard.pin)&&eq(config.fresh_authority.pin,d.files.guard.pin)&&guard.target===d.source.git_blob&&guard.module===m);
 c("localruntime."+m,eq(ready.runtime_records,basis.runtime_records)&&ready.runtime_records.length===1497);
 c("localcontext."+m,config.context===ready.context&&ready.context===marker.context&&ready.source===d.source.git_blob&&ready.module===m&&ready.schema===q.ready_schema&&ready.status===q.ready_status&&ready.provider_count===q.provider_count&&ready.restored_accepted_objects.length===q.provider_count&&ready.context_files.length===q.context_files&&report[q.report_context_key].effective_provider_count===q.provider_count);
 c("localspec."+m,eq(ready.selected_target,target)&&target.module===m&&target.source_git_sha1===d.source.git_blob&&eq(["source","imported_axiom","audit"].map(k=>target[k+"_queries"].length),q.query_counts)&&target.literal_declarations===q.literal_declarations&&target.required_leaf_stage_count===4&&eq(target.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&target.source_plan_git_sha1===d.files.plan.pin.git_blob);
 for(const role of ["source","audit","imported_axiom"]){const p=d.files[role].pin,rs=ready.context_files.filter(x=>x.path==="work/source/"+target[role+"_relative_path"]);c("localsourcerecord."+m+"."+role,eq(config.inputs[role].pin,p)&&target[role+"_git_sha1"]===p.git_blob&&eq(target[role+"_pin"],[p.bytes,p.sha256])&&rs.length===1&&rs[0].bytes===p.bytes&&rs[0].sha256===p.sha256&&rs[0].permissions===292);}
 c("localdependencies."+m,eq(Object.keys(oldplan.providers).sort(),[...q.dependency_modules].sort())&&eq(Object.keys(config.provider_basis.providers).sort(),[...q.dependency_modules].sort()));
 for(const n of q.dependency_modules){const o=oldplan.providers[n],p=P.providers[n],rows=ready.restored_accepted_objects.filter(x=>x.module===n),w=config.provider_basis.providers[n],a=rows[0];c("localdependencyrow."+m+"."+n,eq(p,o));c("localdependencypair."+m+"."+n,rows.length===1&&a.provider_compilation_or_replay===false&&a.source_git_blob===w.source.git_blob&&a.source_git_blob===p.source.git_blob&&a.source_identity.bytes===p.source.bytes&&a.source_identity.sha256===p.source.sha256&&a.object_git_blob===p.object.git_blob&&a.object_git_blob===w.object.git_blob&&a.bytes===p.object.bytes&&a.sha256===p.object.sha256);}
 c("localstageorder."+m,report.stages.length===4&&eq(report.stages.map(s=>s.kind),["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
 for(let i=0;i<4;i++){const s=report.stages[i],role="stage_"+s.kind,log=d.files[role].pin,suffix=s.kind==="default_replay"?"_default_same_object_replay":"_"+s.kind,label="01_"+m+suffix;c("localstage."+m+"."+i,s.label===label&&s.role==="leaf"&&s.log.path==="logs/"+label+".log"&&s.status==="PASS"&&s.returncode===0&&s.started===true&&s.log.bytes===log.bytes&&s.log.sha256===log.sha256&&(s.query_outputs??0)===d.query_events[i]&&s.effective_limits.cpu_count===1&&s.effective_limits.cpu_seconds===600&&s.effective_limits.memory_bytes===8589934592&&Number(s.effective_limits.wall_seconds)>0&&Number(s.effective_limits.wall_seconds)<=600);}
 const obs=report.generated_objects_preserved.filter(o=>o.module===m),ms=report.modules.filter(o=>o.module===m);c("localacceptedobject."+m,obs.length===1&&ms.length===1&&obs[0].component_accepted===true&&obs[0].path==="objects/"+m.replaceAll(".","/")+".olean"&&obs[0].logical_git_blob===d.object.git_blob&&obs[0].bytes===d.object.bytes&&obs[0].sha256===d.object.sha256&&ms[0].accepted===true&&ms[0].compiled_object.bytes===d.object.bytes&&ms[0].compiled_object.sha256===d.object.sha256&&eq([ms[0].source_query_count,ms[0].imported_axiom_query_count,ms[0].full_audit_query_count],q.query_counts));
}
const stage=J(I.stage.body),activation=J(I.activation.body),contract=J(I.review_contract.body),packet="research/checkpoints/root972-fixed-five-queue4-once",sm=new Map(stage.files.map(r=>[r.path,r]));
c("stage309",stage.files.length===309&&sm.size===309&&stage.packet_path===packet);
for(const r of M.files)c("stagefile."+r.path,eq(sm.get(packet+"/files/"+r.path)?.pin,r.pin)&&sm.get(packet+"/files/"+r.path)?.mode==="100644");
for(const[name,p]of [["CONTROLLER.py",I.hosted.controller.pin],["PLAN.json",I.hosted.plan.pin],["PREFLIGHT_ORIGINAL.py",HP.preflight.original_pin],["PREFLIGHT_DONOR.py",HP.preflight.donor_pin],["PREFLIGHT_QUEUE.py",HP.preflight.queue_pin],["PREFLIGHT_STAGED_TRANSPORT.py",HP.preflight.transport_pin]])c("stagecontrol."+name,eq(sm.get(packet+"/"+name).pin,p));
c("stageworkflow",eq(sm.get(stage.workflow_path).pin,I.hosted.workflow.pin));
c("stageactivationpath",stage.activation_rule.sole_child_delta.length===1&&stage.activation_rule.sole_child_delta[0].path===packet+"/ACTIVATE.json"&&stage.activation_rule.sole_child_delta[0].status==="added");
c("activationdisabled",activation.status==="DISABLED_NOT_AUTHORIZED"&&activation.stage_commit===null&&activation.independent_control_review===null&&eq(activation.source_order,sources)&&eq(activation.controller,I.hosted.controller.pin)&&eq(activation.workflow,I.hosted.workflow.pin)&&eq(activation.plan,I.hosted.plan.pin));
c("reviewnineacyclic",contract.acyclic_adapter_report.required_pin_fields.length===9&&contract.acyclic_adapter_report.may_not_depend_on.includes("hosted_plan")&&contract.acyclic_adapter_report.may_not_depend_on.includes("activation"));
for(const k of contract.acyclic_adapter_report.required_pin_fields)c("reviewpin."+k,eq(contract.acyclic_adapter_report.selected_disabled_pins[k],HP.fresh[k]));
c("noclaimedexecution",Object.values(I.restrictions).every(x=>x===0||x===false||x==="NOT_RUN"));
const failures=checks.filter(r=>!r.pass);return{schema:"P196_QUEUE4_AUTHOR_SOURCE_METADATA_CHECK_V1",status:failures.length?"FAILED_AUTHOR_CHECKS":"PASS_SOURCE_METADATA_DISABLED",checks:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,comparisons:checks,python_tests:"NOT_RUN_MANDATORY_ON_HOST",native_calls:0,provider_replays:0,binary_object_acquisitions:0,pending_original_result:!I.metadata_inputs.queue3_result};
};