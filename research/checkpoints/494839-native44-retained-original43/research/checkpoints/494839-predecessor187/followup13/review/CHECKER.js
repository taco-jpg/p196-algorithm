function checkThrough45ConditionalProjection(P,M,S,texts,H) {
 const checks=[];const ck=(name,pass,detail)=>{checks.push({name,pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);};const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 ck("restoration_pin",eq(H.pin(M.text),M.pin));ck("source_index_pin",eq(H.pin(S.text),S.pin));ck("projection_pin",eq(H.pin(P.text),P.pin));
 const p=P.value,m=M.value,idx=S.value,old=new Map(m.subjects.map(x=>[x.module,x])),fresh=new Map(idx.files.filter(x=>!x.module.endsWith("Conclusion")).map(x=>[x.module,x]));
 const graph={...m.imports,...Object.fromEntries([...fresh].map(([k,v])=>[k,v.imports]))},external=new Set(m.external),reached=new Set(),queue=[p.root_module];
 for(let i=0;i<queue.length;i++){const x=queue[i];if(external.has(x)||reached.has(x))continue;ck("graph_node_defined:"+x,Array.isArray(graph[x]));reached.add(x);queue.push(...graph[x]);}
 ck("175_minimal_nodes",reached.size===175);ck("exact_node_set",eq([...reached].sort(),Object.keys(p.imports).sort()));
 const position=new Map(p.transitive_import_topological_order.map((x,i)=>[x,i]));
 ck("topological_order_unique_complete",position.size===175&&[...reached].every(x=>position.has(x)));
 for(const [x,deps]of Object.entries(p.imports)){ck("exact_import_array:"+x,eq(deps,graph[x]));for(const y of deps)ck("topological_edge:"+x+"->"+y,external.has(y)||position.get(y)<position.get(x));}
 ck("new13_names",eq(p.subjects.map(x=>x.module).sort(),[...fresh.keys()].sort()));
 ck("new13_source_order",eq(p.new_source_build_order,p.subjects.map(x=>x.module)));
 for(const r of p.subjects){const x=fresh.get(r.module),doc=texts.get(r.module);ck("new_source_pin:"+r.module,eq(H.pin(doc.text),r.source));ck("new_source_index_pin:"+r.module,eq(r.source,{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}));
  ck("new_exact_imports:"+r.module,eq([...doc.text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),r.imports));
  const prints=[...doc.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>r.namespace+"."+x[1]);
  ck("new_exact_full_prints:"+r.module,eq(prints,r.axiom_commands)&&eq(prints,x.prints));ck("new_source_pending:"+r.module,r.current_verification_status==="NOT_INVOKED");}
 ck("new13_78prints_162decls",p.subjects.length===13&&p.subjects.reduce((n,x)=>n+x.axiom_commands.length,0)===78&&p.subjects.reduce((n,x)=>n+x.declarations.length,0)===162);
 const needed=m.subjects.filter(x=>reached.has(x.module));
 ck("nine_precise_original_orders",eq(needed.map(x=>x.order),[0,1,2,3,4,5,25,26,27]));
 ck("pending_rows_whole_exact",eq(p.prerequisite_native33_subjects,needed));
 ck("pending12prints",needed.reduce((n,x)=>n+x.axiom_commands.length,0)===12);
 for(const x of needed){const doc=texts.get(x.module);ck("pending_source_pin:"+x.module,eq(H.pin(doc.text),x.source));ck("pending_source_imports:"+x.module,eq([...doc.text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),x.imports));}
 ck("all33_statuses_retained",p.native33_status_snapshot.length===33);
 for(let i=0;i<33;i++){const x=m.subjects[i],r=p.native33_status_snapshot[i];ck("unchanged33_status:"+i,eq(r,{module:x.module,source:x.source,order:x.order,prior_status:x.prior_status,status:x.status,current_verification_status:x.current_verification_status,verification_kind:x.verification_kind,in_followup_prerequisite_set:reached.has(x.module)}));}
 ck("no_prerequisite_object_invented",p.prerequisite_future_bindings.length===9&&p.prerequisite_future_bindings.every(x=>x.object===null&&x.original_receipt===null&&x.status==="UNBOUND_AWAITING_RUNTIME_AUTHENTICATED_ORIGINAL_RECEIPTS"));
 ck("full104_foundation_rows_exact",eq(p.foundation_original_records,m.foundation_bundle.selected)&&p.foundation_original_records.length===104);
 ck("full49_other_rows_exact",eq(p.other_original_records,m.original_objects)&&p.other_original_records.length===49);
 const originals=[...p.foundation_original_records,...p.other_original_records];
 ck("all153_originals_reachable",originals.length===153&&originals.every(x=>reached.has(x.module)));
 ck("all_original_qualifications_retained",originals.every(x=>typeof x.qualification==="string"&&x.qualification.length>0));
 ck("qualified_forward_exact",eq(p.inherited_original_qualification.qualified_forward_original,m.qualified_forward_original));
 ck("authentication_basis_exact",eq(p.inherited_original_qualification.basis,m.official_success_authentication_basis));
 ck("no_qualification_promotion",p.inherited_original_qualification.qualification_promotion===false);
 for(const [x,path]of Object.entries(p.reachability_witnesses)){ck("witness_endpoints:"+x,path[0]===p.root_module&&path.at(-1)===x);for(let j=1;j<path.length;j++)ck("witness_edge:"+x+":"+j,graph[path[j-1]].includes(path[j]));}
 ck("reachability_witnesses_complete",Object.keys(p.reachability_witnesses).length===175);
 ck("Conclusion_excluded",!reached.has("P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Conclusion"));
 ck("twenty_provider_suffix_excluded",![...reached].some(x=>/ResidualPhase36Reuse|ResidualRemainingActual|Preimage171EarlierTree|Selected16Free65/.test(x)));
 ck("24_other_current33_omitted",p.excluded.native33_subjects_omitted.length===24&&p.excluded.native33_subjects_omitted.every(x=>old.has(x)&&!reached.has(x)));
 ck("condition_not_activated",p.ready===false&&p.conditional_after_receipts.activation_ready===false);
 ck("future_counts_arithmetic_only",p.conditional_after_receipts.original_imports_if_all_nine_become_authenticated===153+9&&p.conditional_after_receipts.other_originals_if_all_nine_become_authenticated===49+9&&p.conditional_after_receipts.objects_materialized_by_this_projection===0);
 ck("no_control_or_source_action",Object.values(p.controls).every(x=>x===false||x===0));
 return {schema:"p196-through45-conditional-native13-source-projection-comparison-v1",status:"METADATA_SOURCE_IMPORT_STATUS_COMPARISONS_PASS",counts:{checks:checks.length,new_sources:13,new_prints:78,pending_native33_prerequisites:9,pending_prints:12,originals:153,foundation:104,other:49,total_graph:175},checks,source_projection:P.pin,restoration:M.pin,source_index:S.pin,native_invocations:0,source_invocations:0,original_payload_actions:0};
}
