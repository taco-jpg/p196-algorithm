return function(X){
const H=new Function(X.integrity)(),ck=[],check=(name,pass)=>ck.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const C=X.config,G=X.guard,S=X.selection,M=X.map,P=X.providers,old=X.disabled,files=new Map(M.files.map(x=>[x.path,x])),bysha=X.bodies;
const body=pin=>{const f=bysha[pin.git_blob];if(!f)throw Error("Missing whole body "+pin.git_blob);return f.body;};
const json=pin=>JSON.parse(body(pin));const exact=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
check("four_exact_frozen_statuses",C.status===S.status&&C.status===M.status&&C.status==="ROOT_FROZEN_FIXED_FIVE_QUEUE"&&G.status==="ROOT_FROZEN_FIXED_FIVE_SOURCE_ENTRIES"&&C.execution_authorized&&G.execution_authorized&&S.execution_authorized);
for(const [key,obj,allowed]of [["selection",S,["status","execution_authorized"]],["guard",G,["status","execution_authorized"]],["config",C,["status","execution_authorized","selection","fresh_authority","immutable_inputs"]],["map",M,["status","files"]]])check("freeze_allowed_fields_"+key,Object.keys(old[key]).filter(k=>!eq(old[key][k],obj[k])).every(k=>allowed.includes(k))&&Object.keys(old[key]).length===Object.keys(obj).length);
check("configuration_nine_tuple",exact(C.adapter_pin,X.pins.adapter)&&exact(C.controls.policy.pin,X.pins.policy)&&exact(C.controls.authority.pin,X.pins.authority)&&exact(C.controls.finalizer.pin,X.pins.finalizer)&&exact(C.selection.pin,X.pins.selection)&&exact(C.fresh_authority.pin,X.pins.guard)&&exact(C.provider_plan.pin,X.pins.provider_plan));
check("224_unique_paths",M.files.length===224&&files.size===224&&M.file_count===224);
for(const row of M.files){
check("safe_input_"+row.path,row.mode===420&&!row.path.startsWith("/")&&!row.path.includes("\\")&&!row.path.split("/").some(x=>!x||x==="."||x===".."));
const held=bysha[row.pin.git_blob],inherited=X.donor_map.files.find(x=>x.path===row.path),binary=X.binary_providers.find(x=>exact(x,row.pin));
check("bound_input_"+row.path,held?exact(held.pin,row.pin):inherited?exact(inherited.pin,row.pin):!!binary);
}
check("223_exact_immutable_inputs",C.immutable_inputs.length===223&&new Set(C.immutable_inputs.map(x=>x.path)).size===223&&C.immutable_inputs.every(x=>files.has(x.path)&&exact(files.get(x.path).pin,x.pin))&&!C.immutable_inputs.some(x=>x.path==="CONFIG.local.json"));
check("config_self_map_binding",exact(files.get("CONFIG.local.json").pin,X.pins.config));
check("selected_shared_paths",C.control_root==="/workspace/scratch/5c8c105226cc/fixed_five_native_queue2_v1"&&C.context==="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five2_v1"&&C.control_root===M.control_root&&C.context===M.context);
check("provider_basis_same_guard",eq(C.provider_basis,G.provider_basis));
check("old_guard_inputs_and_scopes_literal",eq(G.inputs,X.donor_guard.inputs)&&eq(G.guards,X.donor_guard.guards));
check("868_consumed_exact_four_entry_delta",G.consumed_count===868&&G.consumed_source_ids.length===868&&eq(G.consumed_source_ids.filter(x=>!X.donor_guard.consumed_source_ids.includes(x)).sort(),[...X.previous_consumed].sort())&&new Set(G.consumed_source_ids).size===868&&X.donor_guard.consumed_source_ids.every(x=>G.consumed_source_ids.includes(x))&&!G.consumed_source_ids.includes(X.previous_skipped));
check("44_original_external_reservations",eq(G.reserved_source_ids,X.donor_guard.reserved_source_ids)&&G.reserved_source_ids.length===44);
check("exact_fixed5_identity",eq(S.targets.map(x=>x.source.git_blob),X.source_order)&&eq(G.targets,S.targets.map(x=>({source:x.source.git_blob,module:x.module}))));
check("known_unconsumed_unreserved",X.source_order.every(x=>!G.consumed_source_ids.includes(x)&&!G.reserved_source_ids.includes(x)));
check("root_allocation",eq(G.root_reserved_sources,C.base_root_reserved_sources.concat(X.source_order))&&eq(C.base_root_reserved_sources,X.donor_guard.root_reserved_sources)&&eq(G.queue_allocation.sources,X.source_order)&&G.queue_allocation.context===C.context);
check("post_basis13_exact",G.post_basis_entries.length===13&&eq(G.post_basis_entries.slice(0,9),X.donor_guard.post_basis_entries)&&eq(G.post_basis_entries.slice(9).map(r=>r.source),X.previous_consumed)&&G.post_basis_entries.slice(9).every((r,i)=>exact(r.pin,G.preceding_fixed_queue.entries[i].consumption.pin)));
check("source_retry_and_provider_execution_zero",C.automatic_source_retry===false&&C.automatic_queue_retry===false&&G.automatic_reentry_allowed===false&&G.provider_executions===0&&G.canonical_registry_writes===0);
check("85_initial185context",M.initial_provider_count===S.initial_provider_count&&S.initial_provider_count===85&&M.initial_context_file_count===185&&S.initial_original_provider_count===83);
check("trace_not_provider",S.trace_scope===P.trace_scope&&S.trace_scope==="CONSUMPTION_ONLY_NOT_A_PROVIDER"&&!P.providers["P196.Direct196Overflow.EighthBoundaryTrace"]);
check("fixed_dependency_DAG",S.targets.every((x,i)=>eq(x.queue_dependencies,i===2?[X.source_order[1]]:[])));
const expectedEvents=[[3,0,6,3],[3,0,6,3],[1,0,2,1],[1,0,2,1],[2,0,4,2]];
for(let i=0;i<S.targets.length;i++){
const r=S.targets[i],peer=json(r.source_peer),plan=json(r.source_plan),spec=json(r.files.spec.pin),target=plan.targets.filter(x=>x.module===r.module);
const binding=r.source_peer_format==="SELECTED_PIN_REPORT"?peer.selected:peer,zero=r.source_peer_format==="TOP_LEVEL_PINS_REVIEW_PACKET"?peer.review.failures===0:peer.failed===0;
check("closed_source_peer_"+i,["SELECTED_PIN_REPORT","TOP_LEVEL_PINS_REVIEW_PACKET","TOP_LEVEL_PINS_FAILED_PACKET"].includes(r.source_peer_format)&&zero&&peer.schema===r.source_peer_schema&&peer.status===r.source_peer_status&&exact(binding.source,r.source)&&exact(binding.full,r.full)&&exact(binding.imported,r.imported)&&exact(binding.plan,r.source_plan));
check("original_math_tuple_"+i,target.length===1&&exact(target[0].source,r.source)&&exact(target[0].audit,r.full)&&exact(target[0].imported_audit,r.imported)&&eq(target[0],P.targets[i]));
check("event_tuple_"+i,eq(r.events,expectedEvents[i]));
check("exact_spec_"+i,eq(spec,r.spec)&&spec.enabled===false&&spec.module===r.module&&spec.source_git_sha1===r.source.git_blob&&spec.source_plan_git_sha1===r.source_plan.git_blob&&spec.source_review_packet===r.source_peer.git_blob&&spec.required_leaf_stage_count===4&&eq(spec.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
for(const k of ["source","imported_axiom","audit"]){const f=r.files[k],text=body(f.pin),commands=text.split("\n").filter(l=>l.trimStart().startsWith("#")),imports=[...text.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(z=>z[1]);check("literal_target_file_"+i+"_"+k,exact(files.get(f.path).pin,f.pin)&&spec[k+"_git_sha1"]===f.pin.git_blob&&eq(spec[k+"_pin"],[f.pin.bytes,f.pin.sha256])&&eq(commands,spec[k+"_commands"])&&eq(imports,spec[k+"_imports"]));}
}
const originals=json(C.original_provider_plan.pin).providers;
check("83_original_providers_literal",Object.keys(originals).length===83&&Object.keys(originals).every(k=>eq(P.providers[k],originals[k])));
check("85_providers_zero_pending",Object.keys(P.providers).length===85&&P.provider_count===85&&P.pending_provider_count===0&&Object.keys(P.pending_providers).length===0&&P.target_count===5);
check("provider_basis_exact_matrix",Object.keys(C.provider_basis.providers).length===85&&Object.entries(P.providers).every(([m,p])=>eq(C.provider_basis.providers[m],{source:p.source,object:p.object})));
for(const item of S.initial_local_providers){
const authority=X.local_authorities[item.source.git_blob],q=P.providers[item.module],report=json(item.evidence.report);
check("accepted_provider_"+item.module,!!authority&&exact(item.source,q.source)&&exact(item.object,q.object)&&exact(item.object,authority.object)&&exact(item.evidence.report,authority.report)&&exact(item.evidence.publication_manifest,authority.manifest)&&item.status==="ORIGINAL_FOUR_GATE_ACCEPTED_RAW_COPY_VERIFIED"&&report.status==="PASS_LOCAL_ALL_FOUR_GATES"&&eq(report.accepted_modules,[item.module])&&report.accepted_provider_replays_started===0);
}
const all={...P.providers,...Object.fromEntries(P.targets.map(x=>[x.module,x]))},seen=new Set();let edges=0;for(const m of P.topological_order){check("topology_"+m,!!all[m]&&eq(P.graph[m].filter(n=>n.startsWith("P196.")),all[m].imports.filter(n=>n.startsWith("P196.")))&&P.graph[m].every(n=>n.startsWith("P196.")||["Lean","Std"].includes(n))&&all[m].imports.every(n=>n.startsWith("P196.")||["Lean","Std"].includes(n))&&P.graph[m].every(n=>!n.startsWith("P196.")||seen.has(n)));seen.add(m);edges+=P.graph[m].filter(n=>n.startsWith("P196.")).length;}
check("90nodes158edges",seen.size===90&&Object.keys(all).length===90&&P.node_count===90&&edges===158&&P.project_import_edges===158);
check("original_stage_limits_literal",eq(C.limits,X.donor_config.limits)&&eq(C.queue_limits,S.limits)&&S.limits.queue_seconds===3900&&S.limits.queue_final_reserve_seconds===150&&S.limits.per_source_seconds===750&&S.limits.per_source_final_reserve_seconds===30&&S.limits.max_native_processes===20);
check("original_runtime_checkers",C.toolchain===X.donor_config.toolchain&&C.checker_root===X.donor_config.checker_root&&eq(C.original_runner.pin,{bytes:105930,sha256:"cf24dd0889a37525c73a1be5b8bb2daa48a96549eeadbc571b4cccd49c27a190",git_blob:"a0c243df19181b5181d8979930b752c1b494b375"})&&eq(C.donor_adapter.pin,X.donor_adapter_pin));
check("original_provider_proofs_not_rerun",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions_by_author===0&&S.native_actions===0);
for(const row of P.metadata_overlays.rows){const a=X.mathematical_providers.providers[row.module],b=P.providers[row.module];check("exact_local_projection_"+row.module,eq(row.original_mathematical_row,a)&&eq(row.execution_row,b)&&eq(Object.keys(a).filter(k=>!eq(a[k],b[k])),["status","authority"])&&eq(row.changed_fields,["status","authority"])&&row.unchanged_fields.every(k=>eq(a[k],b[k])));}
check("only_two_local_projections",P.metadata_overlays.rows.length===2&&eq(S.initial_local_sources,["9187de358d85e89f094769be886f58a236f07169","24c2d96d2f94ab7010a120ce8f84b99c00ba695d"]));
check("unchanged_original_test_fixtures",X.fixture_paths.length===36&&X.fixture_paths.every(r=>{const prior=X.donor_map.files.find(p=>p.path===r.path);return prior&&exact(prior.pin,r.pin);}));
check("fixtures_outside_native_graph",!Object.values(P.providers).some(r=>X.fixture_sources.includes(r.source.git_blob))&&!P.targets.some(r=>X.fixture_sources.includes(r.source.git_blob)));
for(const key of ["adapter","config","guard","input_map","policy","authority","finalizer","selection","provider_plan"]){check("whole_nine_input_identity_"+key,exact(H.pin(body(X.pins[key])),X.pins[key]));}
const inv=JSON.parse(JSON.stringify({selection:S,guard:G,config:C,map:M}));
for(const key of ["selection","guard","config"]){inv[key].status=old[key].status;inv[key].execution_authorized=old[key].execution_authorized;}
inv.map.status=old.map.status;inv.config.selection.pin=old.config.selection.pin;inv.config.fresh_authority.pin=old.config.fresh_authority.pin;
const oldPaths=new Map(old.config.immutable_inputs.map(r=>[r.path,r]));inv.config.immutable_inputs=inv.config.immutable_inputs.map(r=>[C.selection.path,C.fresh_authority.path].includes(r.path)?oldPaths.get(r.path):r);
const oldMap=new Map(old.map.files.map(r=>[r.path,r]));inv.map.files=inv.map.files.map(r=>["CONFIG.local.json",C.selection.path,C.fresh_authority.path].includes(r.path)?oldMap.get(r.path):r);
for(const key of ["selection","guard","config","map"])check("exact_full_inverse_freeze_"+key,eq(inv[key],old[key]));
const failed=ck.filter(x=>!x.pass);return{schema:"p196.fixed-five-root-metadata-review-result.v1",status:failed.length?"FAIL":"PASS_FROZEN_ADAPTER_METADATA_ONLY",passed:ck.length-failed.length,failed:failed.length,checks:ck,python_native_calls:0};
};
