function checkNative4Data(I,H){
 const out=[],ok=(id,value)=>out.push({id,pass:!!value});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 for(const [name,r] of Object.entries(I))ok("input_identity."+name,same(H.ident(r.body),r.identity));
 const input=JSON.parse(I.input.body),execution=JSON.parse(I.execution.body),admission=JSON.parse(I.admission.body),
 copy=JSON.parse(I.copy.body),ready=JSON.parse(I.ready.body),recipes=JSON.parse(I.recipes.body),resources=JSON.parse(I.resources.body),peer=JSON.parse(I.peer.body);
 const target=input.targets.find(x=>x.order===6),nodes=new Map(input.graph.nodes.map(n=>[n.module,n])),providers=new Map(input.providers.map(p=>[p.module,p])),
 targetNames=new Set(input.targets.map(t=>t.module)),adj=new Map(input.graph.nodes.map(n=>[n.module,[]]));
 ok("original_graph_counts",input.graph.node_count===265&&input.graph.nodes.length===265&&input.graph.project_edges===428&&input.graph.edges.length===428&&input.graph.external.length===8);
 ok("original_provider_count",input.providers.length===250);
 for(const e of input.graph.edges){if(!adj.has(e.from)||!nodes.has(e.to))throw Error("unknown graph edge");adj.get(e.from).push(e.to);}
 const seen=new Set(),active=new Set(),ordered=[];
 function visit(m){if(seen.has(m))return;if(active.has(m))throw Error("cycle");active.add(m);for(const d of adj.get(m))visit(d);active.delete(m);seen.add(m);ordered.push(m);}
 visit(target.module);
 const providerModules=ordered.filter(m=>providers.has(m)),otherTargets=ordered.filter(m=>targetNames.has(m)&&m!==target.module),
 edges=input.graph.edges.filter(e=>seen.has(e.from)&&seen.has(e.to)),external=input.graph.external.filter(e=>seen.has(e.from)),
 copyMap=new Map(copy.rows.map(r=>[r.module,r])),readyMap=new Map(ready.restored_accepted_objects.map(r=>[r.module,r])),
 present=providerModules.filter(m=>copyMap.has(m)&&readyMap.has(m)),absent=providerModules.filter(m=>!copyMap.has(m)||!readyMap.has(m));
 ok("closure_exact_counts",ordered.length===86&&providerModules.length===85&&edges.length===149&&external.length===3&&otherTargets.length===0);
 ok("closure_topological",edges.every(e=>ordered.indexOf(e.to)<ordered.indexOf(e.from)));
 for(const m of ordered){
   const node=nodes.get(m),expected=node.imports.filter(d=>nodes.has(d)),externalImports=node.imports.filter(d=>!nodes.has(d));
   ok("closure_edges."+m,eq(adj.get(m),expected)&&eq(external.filter(e=>e.from===m).map(e=>e.to),externalImports));
 }
 ok("repair_imports_unchanged",eq([...I.repair.body.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),target.source_imports)&&eq(target.source_imports,nodes.get(target.module).imports));
 ok("repair_exact_peer_binding",same(peer.selected,I.repair.identity)&&same(peer.before,target.source)&&same(peer.audit,target.audit)&&peer.verdict==="PASS_SOURCE_API_ONLY_UNCOMPILED");
 const audit=input.files.find(f=>f.identity.git_blob===target.audit.git_blob);
 ok("unchanged_full14_73_audit",!!audit&&same(H.ident(audit.body),target.audit)&&eq([...audit.body.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),[target.module])&&(audit.body.match(/^example\b/gm)||[]).length===14&&(audit.body.match(/^#print axioms\b/gm)||[]).length===14&&target.explicit_arguments===73);
 ok("three_required_gates_unchanged",eq(target.stages,["01-strict","02-official-replay","03-full-audit"]));
 ok("copy_context_required_name_coverage",present.length===83&&absent.length===2&&absent.includes("P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore")&&absent.includes("P196.Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry"));
 ok("foreign_ready_scope",ready.schema==="p196.root972.local-singleton-readiness.v1"&&ready.target==="646137"&&ready.provider_count===125&&ready.native_actions===0&&ready.selected_target.enabled===false);
 ok("foreign_copy_scope",copy.status==="EXACT_SOURCE_OBJECT_BYTES_COPIED"&&copy.provider_count===125&&copy.provider_compiler_calls===0&&copy.source_compiler_calls===0&&copy.checker_calls===0);
 const inline=JSON.parse(I.inline_sources.body);
 const rows=absent.map(m=>{
  const p=providers.get(m),rr=recipes.outputs.filter(r=>r.module===m),resourceIds=new Set();
  for(const r of rr){if(r.recipe.resource)resourceIds.add(r.recipe.resource);for(const part of r.recipe.parts||[])resourceIds.add(part.resource);}
  const rs=resources.resources.filter(r=>resourceIds.has(r.resource_id));
  ok("missing_route_both_sides."+m,rr.length===2&&rr.some(r=>r.side==="source")&&rr.some(r=>r.side==="object"));
  for(const r of rr)ok("missing_route_identity."+m+"."+r.side,same(r.expected,p[r.side])&&r.compile===0&&r.replay===0);
  ok("missing_route_resources."+m,rs.length===resourceIds.size);
  const inlineRows=rr.filter(r=>r.recipe.kind==="INLINE_UTF8").map(r=>{
   const index=inline.records.findIndex(x=>x.inline_id===r.recipe.inline_id),entry=inline.records[index];
   ok("missing_inline_source."+m,index>=0&&same(H.ident(entry.text),r.expected)&&same(entry.identity,r.expected)&&eq([...entry.text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),p.imports));
   return{carrier:I.inline_sources.identity,json_pointer:"/records/"+index,inline_id:r.recipe.inline_id,identity:entry.identity};
  });
  return{module:m,source:p.source,object:p.object,imports:p.imports,acceptance:p.acceptance,recipe_rows:rr,resources:rs,inline_sources:inlineRows};
 });
 const previous=rows.find(r=>r.module.endsWith(".KFourUnitFourPreviousImageCore")),
 ancestry=rows.find(r=>r.module.endsWith(".TwoEntryActualThreeFourNineAncestry"));
 ok("missing_previous_codec",previous.recipe_rows.find(r=>r.side==="object").recipe.kind==="BASE64_ZLIB");
 ok("missing_ancestry_codec",ancestry.recipe_rows.find(r=>r.side==="object").recipe.kind==="JSON_FRAGMENT_BASE64_GZIP"&&ancestry.recipe_rows.find(r=>r.side==="object").recipe.parts.length===4);
 ok("all500_policy",input.materialization.required_status==="ALL_500_ORIGINAL_FILES_MATERIALIZED_DATA_ONLY"&&input.materialization.expected_provider_files===500);
 for(const literal of [
 'and len(bundle["providers"]) == 250, "EXACT_INPUT_COUNTS")',
 'and len(result["resources"]) == 200 and len(result["containers"]) == 16',
 'and len(result["outputs"]) == 500',
 'require(len(expected_paths) == 500 and len(rows) == 500, "EXACT_500_PROVIDER_RESULTS")',
 'require(observed_paths == expected_paths, "EXACT_500_PROVIDER_PATHS")',
 'and result.get("caller_started_monotonic") == START',
 'and result.get("caller_deadline_monotonic") == DEADLINE',
 'require(len(records) == 250, "EXACT_250_COMBINED_PROVIDER_OBJECTS")'
 ])ok("frozen_policy."+literal,I.driver.body.includes(literal));
 ok("fresh_runtime_policy",input.runtime.checker_output==="FRESH_BUILD_MUST_MATCH_EXACT_ALREADY_CUSTODIED_NATIVE2_BINARY_BEFORE_PROOF"&&input.runtime.stdlib_files===1471);
 for(const literal of [
 'and record.get("task") == TASK and record.get("attempt") == NATIVE_ATTEMPT',
 'and record.get("task_start_monotonic") == START',
 'and record["checker_build_count"] == 1 and record["checker_build_exit_code"] == 0',
 'and START <= started <= finished <= PROGRAM_START',
 '"FRESH_CHECKER_MUST_EQUAL_CUSTODIED_NATIVE2_BINARY"'
 ])ok("fresh_runtime."+literal,I.driver.body.includes(literal));
 ok("historical_driver_not_native4",I.driver.body.includes('for target in bundle["targets"][2:]:')&&input.continuation_basis.native_attempt===3&&input.policy.prior_debit_seconds===421&&input.policy.entry_cap_seconds===179);
 ok("current_ledger",admission.accounting.original_cap===600&&admission.accounting.cumulative_conservative_debit===526&&admission.accounting.remaining===74&&admission.accounting.new_allowance===false);
 ok("original_target6_failed_only",execution.targets.find(t=>t.order===6).source.git_blob===target.source.git_blob&&execution.stages.filter(s=>s.module===target.module).length===1&&execution.stages.find(s=>s.module===target.module).status==="PROCESS_FAILURE"&&!admission.targets.some(t=>t.order===6));
 ok("prior_new_targets_admitted",eq(admission.targets.map(t=>t.order),[3,4,5])&&admission.targets.every(t=>execution.targets.some(e=>e.order===t.order&&same(e.object_after_all_gates,t.object))));
 ok("no_prior_target_dependency",otherTargets.length===0);
 const priorSetup=execution.setup_before_driver_seconds,availableBeforeTail=admission.accounting.remaining-30;
 ok("observed_setup_exceeds_retained_pre_tail_window",priorSetup===53.439493907&&availableBeforeTail===44&&priorSetup>availableBeforeTail);
 const eventIndex=execution.events.findIndex(e=>e.kind==="ALL_250_PROVIDERS_VERIFIED");
 const targetClosure=ordered.map(m=>({module:m,role:nodes.get(m).role,source:m===target.module?I.repair.identity:nodes.get(m).source,object:nodes.get(m).object||null,imports:nodes.get(m).imports,recorded_copy_context:readyMap.has(m)?{source_path:readyMap.get(m).source_path,object_path:readyMap.get(m).object_path}:null}));
 return{
 schema:"p196.390.native4.bounded-data-graph-assessment.v1",status:"NO_NATIVE4_FEASIBILITY_OR_AUTHORITY_ESTABLISHED",
 checks:{total:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,results:out},
 closure:{target:target.module,selected_source:I.repair.identity,unchanged_audit:target.audit,nodes:targetClosure,project_edges:edges,external_edges:external,counts:{nodes:86,original_providers:85,project_edges:149,Std_edges:3,other_original7_targets:0,required_names_in_copy_context:83,required_names_absent:2},missing:rows},
 available_routes_qualification:"The pinned original plan authenticates the two source/object recipes. No carrier, artifact, log or binary was downloaded or decoded in this review; live availability and current materialization are not asserted.",
 current_context:{ready:I.ready.identity,copy:I.copy.identity,context:ready.context,owner_target:ready.target,selected_module:ready.module,root_supplied_full_comparison:{exact_shared:124,mismatch:0,original_providers_absent:126,extra_copy_only:1,scope:"Root supplied; the full250-provider source/object comparison was not repeated."},qualification:"The125-provider context belongs to Root972 target646137. It is not an Original7 task/run/materializer/fresh-build record or a transferable reservation/budget."},
 frozen_policy:{input:I.input.identity,driver:I.driver.identity,required_status:input.materialization.required_status,expected_provider_files:500,resources:200,containers:16,provider_count:250,source_and_object_paths_exact:true,project_root:"All250 provider objects are copied into the same ROOT/lib package root before gates.",fresh_runtime_policy:input.runtime},
 executed_custody:{execution:I.execution.identity,original_all250_event_pointer:"/events/"+eventIndex,original_all250_event:execution.events[eventIndex],admission:I.admission.identity,target6_peer:I.peer.identity,prior_targets_needed_by_target6:[],previous_admitted_targets:"Targets1/2 remain under5f70; targets3/4/5 under1879. They must not be rerun. They are not compile-time dependencies of this raw target6."},
 timing:{cap:600,charged:526,remaining:74,retained_evidence_tail:30,available_for_setup_and_proof_before_tail:44,observed_native3_setup_before_driver:priorSetup,observed_native3_terminal_driver_elapsed:execution.elapsed_seconds,qualification:"These are historical observations and budget arithmetic, not a forecast or lower-bound theorem for a future run. No new observed setup/capture bound demonstrates a fit; the foreign copy evidence does not satisfy the frozen complete-provider/fresh-runtime contract."},
 exact_obstructions:["Two required accepted source/object pairs are absent from the recorded foreign copy context, though their original transport is known.","The unchanged task requires250 providers/500 files, including126 original providers absent from that context; a85-provider subset is not accepted by its guards.","No current Original7 SAME-clock all500 materializer record, fresh official-checker build record, or Native4 owner/run binding is supplied.","Historical7307 still binds native_attempt3, prior421 and targets[2:]; it is consumed and cannot be reused as a Native4 controller or to repeat admitted targets3/4/5.","Selected780de target6 remains uncompiled and needs its original three gates; source peer is not an object/admission."],
 execution:{native:0,host:0,provider_execution:0,artifact_or_log_download:0,binary_acquisition:0,ref:0,workflow:0,activation:0,budget_grant:0}
 };
}
