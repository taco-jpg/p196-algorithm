return function(S,G,API,Packing){
 const rows=[],ck=(id,ok,evidence)=>rows.push({id,status:ok?"PASS":"FAIL",evidence});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),mp="P196.FoldedDFAMonitor.NativeRefinements.";
 const gm=new Map(G.modules.map(r=>[r.module,r])),stages=S.stage_manifest.stages,ix=new Map(stages.map(s=>[s.module,s.ordinal]));
 function closure(m){const out=new Set();function walk(n){if(out.has(n))return;const r=gm.get(n);if(!r){if(n.startsWith("Init."))return;throw Error("Unknown project import "+n);}out.add(n);r.direct_imports.forEach(walk);}walk(m);return [...out];}
 const union=[...new Set(stages.flatMap(s=>closure(s.module)))];
 ck("exact_target_count",stages.length===11,{count:stages.length});
 ck("union38_external27",union.length===38&&union.filter(n=>!ix.has(n)).length===27,{union:union.length,external:union.filter(n=>!ix.has(n)).length});
 ck("last_lookup_is_distinct",stages[10].module===mp+"Batch31SymbolEightRuntimeLookupDomains0001"&&stages[9].module===mp+"Batch31SymbolEightNumericLabels0001",{last:stages[10].module});
 const allEndpoints=[];
 for(const s of stages){
  const r=gm.get(s.module),expectedClosure=closure(s.module);
  ck("source_alias:"+s.ordinal,["bytes","sha256","git_blob"].every(k=>S.files[s.source_alias].pin[k]===s.source[k]&&s.source[k]===r.source[k]),{source:s.source});
  let a,eps;
  if(s.ordinal===1){a=API.UniformThird_API.data.source;eps=API.UniformThird_API.data.ordered_audit_endpoints;}
  else if(s.ordinal>=2&&s.ordinal<=6){const z=API.five_module_API.data.source_details.find(x=>x.module===s.module);a=z.source;eps=z.fresh_audit_endpoints;}
  else if(s.ordinal===7){a=API.NineAliasTuple_API.data.source;eps=API.NineAliasTuple_API.data.public_endpoints.map(n=>s.namespace+"."+n);}
  else if(s.ordinal===8){const z=API.correspondence_API.data;a={bytes:z.reviewed_source_bytes,sha256:z.reviewed_source_sha256,git_blob:z.reviewed_source_git_blob};eps=z.ordered_endpoints;}
  else if(s.ordinal===9||s.ordinal===10){const z=API.supplier_labels_API.data;s.ordinal===9?eps=z.consumer_fields.supplier_endpoints:eps=z.consumer_fields.labels_endpoints;a=z.sources[s.module.split(".").at(-1)+".lean"];}
  else{a=API.lookup_API.data.source;eps=API.lookup_API.data.ordered_endpoints;}
  ck("accepted_source_API_pin:"+s.ordinal,!!a&&["bytes","sha256","git_blob"].every(k=>a[k]===s.source[k]),{source:s.source});
  ck("ordered_endpoint_binding:"+s.ordinal,same(eps,s.ordered_audit_endpoints)&&eps.length===s.endpoint_count,{endpoints:s.endpoint_count});
  ck("declared_direct_imports:"+s.ordinal,same(s.direct_imports,r.direct_imports),{imports:s.direct_imports});
  ck("local_topological_order:"+s.ordinal,s.direct_imports.filter(x=>ix.has(x)).every(x=>ix.get(x)<s.ordinal),{local_direct:s.direct_imports.filter(x=>ix.has(x))});
  ck("transitive_closure:"+s.ordinal,same(s.project_import_closure,expectedClosure.filter(x=>x!==s.module))&&s.total_project_closure===expectedClosure.length&&s.project_import_count===expectedClosure.length-1,{imports:s.project_import_count,closure:s.total_project_closure});
  const audit=S.files[s.fresh_audit_template.path].raw;
  ck("fresh_audit_template:"+s.ordinal,audit==="import "+s.module+"\n\n"+s.ordered_audit_endpoints.map(n=>"#print axioms "+n).join("\n")+"\n",{pin:s.fresh_audit_template});
  allEndpoints.push(...eps);
 }
 ck("exact56_audit_queries",allEndpoints.length===56&&new Set(allEndpoints).size===56,{count:allEndpoints.length});
 ck("five_API29_vs19",stages.slice(1,6).reduce((n,s)=>n+s.endpoint_count,0)===29&&API.five_module_API.data.public_theorem_count===29&&API.five_module_API.data.existing_source_axiom_query_count===19,{public_queries:29,old_prints:19});
 ck("two_final_closures37",stages[9].total_project_closure===37&&stages[10].total_project_closure===37,{labels:37,lookup:37,union:38});
 ck("Init_is_runtime_dependency",stages[7].direct_imports.includes("Init.Data.Array.Lemmas")&&!union.includes("Init.Data.Array.Lemmas"),{runtime_import:"Init.Data.Array.Lemmas"});
 const ext=S.external_readiness.rows,blocked=ext.filter(x=>x.status.startsWith("BLOCKED"));
 ck("two_explicit_FULL_gates",blocked.length===2&&blocked.some(x=>x.module===mp+"ThirdPreimageMinimization0001")&&blocked.some(x=>x.module===mp+"Batch31SymbolEightParityDFA0001"),{blocked:blocked.map(x=>x.module)});
 const third=ext.find(x=>x.module===mp+"ThirdPreimageMinimization0001");
 ck("failedThird_not_a_current_dependency",third.current_source===null&&third.accepted_evidence===null&&third.retained_object_descriptor===null&&third.historical_failed_source.bytes===1562752,{historical:third.historical_failed_source,Root_failure:third.latest_Root_disposition.commit});
 const packing=ext.find(x=>x.module===mp+"Batch31SymbolEightParityPacking0001");
 ck("Packing_genuine_FULL",packing.accepted_evidence.commit===Packing.commit&&packing.retained_object_descriptor.git_blob===Packing.data.compiled_object.git_blob&&packing.current_source.git_blob===Packing.data.source.git_blob,{Root:packing.accepted_evidence.commit,source:packing.current_source.git_blob,object:packing.retained_object_descriptor.git_blob});
 ck("restoration_not_falsely_frozen",S.external_readiness.complete_object_restoration_map_frozen===false&&S.external_readiness.complete_import_object_custody===false,{accepted_metadata_modules:S.external_readiness.accepted_evidence_modules});
 const lim=S.execution_scope.proposed_limits;
 ck("finite_stage_and_job_budget",11*(lim.per_stage.compiler_seconds+lim.per_stage.same_object_kernel_seconds+lim.per_stage.fresh_imported_axiom_audit_seconds)===lim.subject_stage_ceiling_seconds&&lim.subject_stage_ceiling_seconds+lim.non_subject_restoration_custody_publication_cleanup_reserve_seconds===lim.total_job_ceiling_seconds,{stage_ceiling:lim.subject_stage_ceiling_seconds,job_ceiling:lim.total_job_ceiling_seconds});
 ck("no_scope_execution_authority",S.execution_scope.execution_authorized===false&&S.execution_scope.actual_candidate===null&&Object.values(S.execution_scope.current_author_calls).every(x=>x===0),{calls:S.execution_scope.current_author_calls});
 return {schema:"p196.numeric_cohort.current_metadata_binding_checks.v1",status:rows.every(r=>r.status==="PASS")?"PASS":"FAIL",checks:rows,pass:rows.filter(r=>r.status==="PASS").length,fail:rows.filter(r=>r.status==="FAIL").length,proof_or_finite_predicates_evaluated:0,accepted_source_API_checks_replayed:0};
}