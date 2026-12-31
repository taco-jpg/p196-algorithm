return function(X){
const H=new Function(X.integrity)(),ck=[],check=(name,pass)=>ck.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const C=X.config,G=X.guard,S=X.selection,M=X.map,P=X.providers,old=X.disabled,files=new Map(M.files.map(x=>[x.path,x])),bysha=X.bodies;
const body=pin=>{const f=bysha[pin.git_blob];if(!f)throw Error("Missing whole body "+pin.git_blob);return f.body;};
const json=pin=>JSON.parse(body(pin));const exact=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
check("four_exact_frozen_statuses",C.status===S.status&&C.status===M.status&&C.status==="ROOT_FROZEN_FIXED_FIVE_QUEUE"&&G.status==="ROOT_FROZEN_FIXED_FIVE_SOURCE_ENTRIES"&&C.execution_authorized&&G.execution_authorized&&S.execution_authorized);
for(const [key,obj,allowed]of [["selection",S,["status","execution_authorized"]],["guard",G,["status","execution_authorized"]],["config",C,["status","execution_authorized","selection","fresh_authority","immutable_inputs"]],["map",M,["status","files"]]])check("freeze_allowed_fields_"+key,Object.keys(old[key]).filter(k=>!eq(old[key][k],obj[k])).every(k=>allowed.includes(k))&&Object.keys(old[key]).length===Object.keys(obj).length);
check("configuration_nine_tuple",exact(C.adapter_pin,X.pins.adapter)&&exact(C.controls.policy.pin,X.pins.policy)&&exact(C.controls.authority.pin,X.pins.authority)&&exact(C.controls.finalizer.pin,X.pins.finalizer)&&exact(C.selection.pin,X.pins.selection)&&exact(C.fresh_authority.pin,X.pins.guard)&&exact(C.provider_plan.pin,X.pins.provider_plan));
check("209_unique_paths",M.files.length===209&&files.size===209&&M.file_count===209);
for(const row of M.files){
check("safe_input_"+row.path,row.mode===420&&!row.path.startsWith("/")&&!row.path.includes("\\")&&!row.path.split("/").some(x=>!x||x==="."||x===".."));
const held=bysha[row.pin.git_blob],inherited=X.donor_map.files.find(x=>x.path===row.path),binary=X.binary_providers.find(x=>exact(x,row.pin));
check("bound_input_"+row.path,held?exact(held.pin,row.pin):inherited?exact(inherited.pin,row.pin):!!binary);
}
check("208_exact_immutable_inputs",C.immutable_inputs.length===208&&new Set(C.immutable_inputs.map(x=>x.path)).size===208&&C.immutable_inputs.every(x=>files.has(x.path)&&exact(files.get(x.path).pin,x.pin))&&!C.immutable_inputs.some(x=>x.path==="CONFIG.local.json"));
check("config_self_map_binding",exact(files.get("CONFIG.local.json").pin,X.pins.config));
check("selected_shared_paths",C.control_root==="/workspace/scratch/5c8c105226cc/fixed_five_native_queue_v1"&&C.context==="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five_v1"&&C.control_root===M.control_root&&C.context===M.context);
check("provider_basis_same_guard",eq(C.provider_basis,G.provider_basis));
check("old_guard_inputs_and_scopes_literal",eq(G.inputs,X.donor_guard.inputs)&&eq(G.guards,X.donor_guard.guards));
check("864_consumed_exact_delta",G.consumed_count===864&&G.consumed_source_ids.length===864&&G.consumed_source_ids.filter(x=>!X.donor_guard.consumed_source_ids.includes(x)).join(",")==="1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb"&&X.donor_guard.consumed_source_ids.every(x=>G.consumed_source_ids.includes(x)));
check("44_original_external_reservations",eq(G.reserved_source_ids,X.donor_guard.reserved_source_ids)&&G.reserved_source_ids.length===44);
check("exact_fixed5_identity",eq(S.targets.map(x=>x.source.git_blob),X.source_order)&&eq(G.targets,S.targets.map(x=>({source:x.source.git_blob,module:x.module}))));
check("known_unconsumed_unreserved",X.source_order.every(x=>!G.consumed_source_ids.includes(x)&&!G.reserved_source_ids.includes(x)));
check("root_allocation",eq(G.root_reserved_sources,C.base_root_reserved_sources.concat(X.source_order))&&eq(C.base_root_reserved_sources,X.donor_guard.root_reserved_sources)&&eq(G.queue_allocation.sources,X.source_order)&&G.queue_allocation.context===C.context);
check("post_basis1902_exact",G.post_basis_entries.length===9&&G.post_basis_entries[8].source===X.actual1902.source&&exact(G.post_basis_entries[8].pin,X.actual1902.consumption));
check("source_retry_and_provider_execution_zero",C.automatic_source_retry===false&&C.automatic_queue_retry===false&&G.automatic_reentry_allowed===false&&G.provider_executions===0&&G.canonical_registry_writes===0);
check("87_initial189context",M.initial_provider_count===S.initial_provider_count&&S.initial_provider_count===87&&M.initial_context_file_count===189&&S.initial_original_provider_count===83);
check("trace_not_provider",S.trace_scope===P.trace_scope&&S.trace_scope==="CONSUMPTION_ONLY_NOT_A_PROVIDER"&&!P.providers["P196.Direct196Overflow.EighthBoundaryTrace"]);
check("fixed_dependency_DAG",S.targets.slice(0,4).every(x=>x.queue_dependencies.length===0)&&eq(S.targets[4].queue_dependencies,[X.source_order[2],X.source_order[3]]));
const expectedEvents=[[1,0,2,1],[2,0,4,2],[2,0,4,2],[3,0,6,3],[2,0,4,2]];
for(let i=0;i<S.targets.length;i++){
const r=S.targets[i],peer=json(r.source_peer),plan=json(r.source_plan),spec=json(r.files.spec.pin),target=plan.targets.filter(x=>x.module===r.module);
check("closed_source_peer_"+i,peer.failed===0&&peer.status===r.source_peer_status&&exact(peer.selected.source,r.source)&&exact(peer.selected.full,r.full)&&exact(peer.selected.imported,r.imported)&&exact(peer.selected.plan,r.source_plan));
check("original_math_tuple_"+i,target.length===1&&exact(target[0].source,r.source)&&exact(target[0].audit,r.full)&&exact(target[0].imported_audit,r.imported)&&eq(target[0],P.targets[i]));
check("event_tuple_"+i,eq(r.events,expectedEvents[i]));
check("exact_spec_"+i,eq(spec,r.spec)&&spec.enabled===false&&spec.module===r.module&&spec.source_git_sha1===r.source.git_blob&&spec.source_plan_git_sha1===r.source_plan.git_blob&&spec.source_review_packet===r.source_peer.git_blob&&spec.required_leaf_stage_count===4&&eq(spec.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
for(const k of ["source","imported_axiom","audit"]){const f=r.files[k],text=body(f.pin),commands=text.split("\n").filter(l=>l.trimStart().startsWith("#")),imports=[...text.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(z=>z[1]);check("literal_target_file_"+i+"_"+k,exact(files.get(f.path).pin,f.pin)&&spec[k+"_git_sha1"]===f.pin.git_blob&&eq(spec[k+"_pin"],[f.pin.bytes,f.pin.sha256])&&eq(commands,spec[k+"_commands"])&&eq(imports,spec[k+"_imports"]));}
}
const originals=json(C.original_provider_plan.pin).providers;
check("83_original_providers_literal",Object.keys(originals).length===83&&Object.keys(originals).every(k=>eq(P.providers[k],originals[k])));
check("87_providers_zero_pending",Object.keys(P.providers).length===87&&P.provider_count===87&&P.pending_provider_count===0&&Object.keys(P.pending_providers).length===0&&P.target_count===5);
check("provider_basis_exact_matrix",Object.keys(C.provider_basis.providers).length===87&&Object.entries(P.providers).every(([m,p])=>eq(C.provider_basis.providers[m],{source:p.source,object:p.object})));
for(const item of S.initial_local_providers){
const authority=X.local_authorities[item.source.git_blob],q=P.providers[item.module],report=json(item.evidence.report);
check("accepted_provider_"+item.module,!!authority&&exact(item.source,q.source)&&exact(item.object,q.object)&&exact(item.object,authority.object)&&exact(item.evidence.report,authority.report)&&exact(item.evidence.publication_manifest,authority.manifest)&&item.status==="ORIGINAL_FOUR_GATE_ACCEPTED_RAW_COPY_VERIFIED"&&report.status==="PASS_LOCAL_ALL_FOUR_GATES"&&eq(report.accepted_modules,[item.module])&&report.accepted_provider_replays_started===0);
}
const all={...P.providers,...Object.fromEntries(P.targets.map(x=>[x.module,x]))},seen=new Set();let edges=0;for(const m of P.topological_order){check("topology_"+m,!!all[m]&&eq(P.graph[m],all[m].imports.filter(n=>n.startsWith("P196.")))&&all[m].imports.every(n=>n.startsWith("P196.")||["Lean","Std"].includes(n))&&P.graph[m].every(n=>!n.startsWith("P196.")||seen.has(n)));seen.add(m);edges+=P.graph[m].filter(n=>n.startsWith("P196.")).length;}
check("92nodes158edges",seen.size===92&&Object.keys(all).length===92&&P.node_count===92&&edges===158&&P.project_import_edges===158);
check("original_stage_limits_literal",eq(C.limits,X.donor_config.limits)&&eq(C.queue_limits,S.limits)&&S.limits.queue_seconds===3900&&S.limits.queue_final_reserve_seconds===150&&S.limits.per_source_seconds===750&&S.limits.per_source_final_reserve_seconds===30&&S.limits.max_native_processes===20);
check("original_runtime_checkers",C.toolchain===X.donor_config.toolchain&&C.checker_root===X.donor_config.checker_root&&eq(C.original_runner.pin,{bytes:105930,sha256:"cf24dd0889a37525c73a1be5b8bb2daa48a96549eeadbc571b4cccd49c27a190",git_blob:"a0c243df19181b5181d8979930b752c1b494b375"})&&eq(C.donor_adapter.pin,X.donor_adapter_pin));
check("original_provider_proofs_not_rerun",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions_by_author===0&&S.native_actions===0);
const failed=ck.filter(x=>!x.pass);return{schema:"p196.fixed-five-root-metadata-review-result.v1",status:failed.length?"FAIL":"PASS_FROZEN_ADAPTER_METADATA_ONLY",passed:ck.length-failed.length,failed:failed.length,checks:ck,python_native_calls:0};
};
