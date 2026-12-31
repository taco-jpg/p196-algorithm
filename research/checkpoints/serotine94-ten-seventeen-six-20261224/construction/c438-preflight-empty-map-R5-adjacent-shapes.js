function checkDispatchCollectionShapes(I,U){
 const M=I.manifest,P=I.plan,C=I.context,S=I.source_plan,A=I.catalog,D=I.dispatch,checks=[];
 function check(name,pass){checks.push({name,pass:!!pass});}
 const T=M.targets.map(r=>r.module),targets=new Set(T),nodes=new Map(C.nodes.map(n=>[n.module,n]));
 const isMap=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 const ident=x=>x&&Object.fromEntries(["blob","bytes","sha256"].map(k=>[k,k==="blob"?(x.blob||x.git_blob):x[k]]).filter(([k,v])=>v!==undefined));
 check("actual_frozen_holes_is_empty_map",isMap(C.holes)&&Object.keys(C.holes).length===0);
 check("old_empty_array_test_is_false",!Array.isArray(C.holes));
 check("pending_and_targets_exact_unique59",Array.isArray(C.pending_modules)&&C.pending_modules.length===59&&new Set(C.pending_modules).size===59&&T.length===59&&targets.size===59&&C.pending_modules.every(m=>targets.has(m)));
 check("exact_PLAN_catalog_source_dispatch_order_retained",U.eq(P.target_order,T)&&U.eq(A.target_order,T)&&U.eq(S.target_order,T)&&U.eq(D.selected_order,T));
 check("exact_context_counts",U.eq(Object.fromEntries(["nodes","original_providers","pending_sources","project_edges","standard_import_edges","holes"].map(k=>[k,C.counts[k]])),{nodes:250,original_providers:191,pending_sources:59,project_edges:423,standard_import_edges:79,holes:0}));
 check("adjacent_collection_lengths",nodes.size===250&&S.selected_targets.length===59&&A.targets.length===59);
 check("catalog_target_row_order",U.eq(A.targets.map(r=>r.module),T));
 check("catalog_endpoint_and_audit_counts",A.counts.endpoints===152&&A.counts.full_explicit_inputs===1049&&A.counts.audit_examples===180&&A.counts.audit_checks===81&&A.counts.audit_elaborations===261);
 const pending={};
 M.targets.forEach((r,i)=>{
   const s=S.selected_targets[i],e=A.targets[i],n=nodes.get(r.module);
   check("row_module_import_pin_shapes "+r.module,!!s&&!!e&&!!n&&r.module===s.module&&r.module===e.module&&r.module===n.module&&Array.isArray(r.imports)&&U.eq(r.imports,s.imports)&&U.eq(r.imports,e.imports)&&U.eq(r.imports,n.imports)&&U.eq(r.source,s.source)&&U.eq(r.audit,s.audit)&&U.eq(ident(r.source),ident(e.source))&&U.eq(ident(r.source),ident(n.source))&&U.eq(ident(r.audit),ident(e.audit)));
   check("optional_pending_fields "+r.module,(!Object.hasOwn(n,"object")||n.object===null)&&(!Object.hasOwn(n,"audit")||isMap(n.audit)&&U.eq(ident(n.audit),ident(r.audit)))&&typeof n.complete_source_raw==="string"&&(!Object.hasOwn(n,"complete_audit_raw")||typeof n.complete_audit_raw==="string"));
   check("endpoint_and_audit_collection_shapes "+r.module,Array.isArray(s.endpoints)&&Array.isArray(e.endpoints)&&U.eq(r.endpoints,s.endpoints.map(x=>x.qualified_name))&&U.eq(r.endpoints,e.endpoints.map(x=>x.qualified_name))&&r.full_explicit_inputs===s.full_explicit_inputs&&r.full_explicit_inputs===e.full_explicit_inputs&&r.full_explicit_inputs===s.endpoints.reduce((v,x)=>v+x.full_inputs,0)&&r.full_explicit_inputs===e.endpoints.reduce((v,x)=>v+x.full_explicit_inputs,0)&&r.audit_examples===e.audit_examples&&r.audit_check_directives===e.audit_checks);
   pending[r.module]=r.imports.filter(d=>targets.has(d));
   check("catalog_selector_and_dependencies "+r.module,s.source_catalog_selector==="/targets/"+i&&U.eq(pending[r.module],s.pending_dependencies)&&s.pending_dependencies.every(d=>T.indexOf(d)<i));
   check("source_peer_wrapper_shape "+r.module,isMap(e.source_peer)&&isMap(e.source_peer.pin)&&M.source_peers.some(p=>U.eq(ident(p),ident(e.source_peer.pin))));
 });
 check("pending_dependency_map_literal",isMap(P.pending_dependencies)&&U.eq(pending,P.pending_dependencies));
 check("dispatch_pending_row_shape",U.eq(D.selected_pending,M.targets.map(r=>({...r,pending_dependencies:pending[r.module],native_status:"PREPARED_PENDING_ORIGINAL_ENTRY",proof_stage_invocations:0}))));
 check("source_authority_wrapper_collections",U.eq(P.source_review_qualifications,S.source_authorities)&&U.eq(S.source_authorities,D.source_review_qualification)&&U.eq(D.source_review_qualification,A.targets.map(e=>({module:e.module,source_peer:e.source_peer}))));
 check("completed_history_arrays_retained",Array.isArray(D.completed_acceptances)&&D.completed_acceptances.length===4&&Array.isArray(D.consumed_failures)&&D.consumed_failures.length===0&&Array.isArray(D.preceding_zero_invocation_skips)&&D.preceding_zero_invocation_skips.length===0);
 return{schema:"P196_C438_R5_ADJACENT_COLLECTION_SHAPES_V1",status:checks.every(c=>c.pass)?"PASS":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,scope:"Fresh metadata-only assessment of collection shapes adjacent to the measured empty-map failure in check_dispatch. No Python caller, source proof or prior checker is executed.",python_executions:0,proof_executions:0,old_checker_evaluations:0};
}
