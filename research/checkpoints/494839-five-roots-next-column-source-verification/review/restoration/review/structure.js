function review195MetadataStructure(H,input){
 const C=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(C).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+C(x[k])).join(",")+"}";
 const eq=(a,b)=>C(a)===C(b),checks=[],ck=(ok,name)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const {current,baseline,inverse,graph,projection,snapshot,basis,index,packet}=input,m=current.value,b=baseline.value,inv=inverse.value,g=graph.value,p=projection.value;
 ck(eq(inv.before,baseline.pin)&&eq(inv.after,current.pin),"inverse_pin_endpoints");
 ck(inv.operations.length===25,"25_operations");
 let f=JSON.parse(baseline.text);
 for(const op of inv.operations){const key=op.path.slice(1);ck(!key.includes("/"),"top_level_"+key);
  if(op.op==="replace")ck(eq(f[key],op.before),"forward_preimage_"+key);else ck(op.op==="add"&&!Object.hasOwn(f,key),"forward_add_"+key);
  f[key]=op.after;
 }
 const forward=Object.fromEntries(inv.after_order.map(k=>[k,f[k]])),ft=JSON.stringify(forward,null,2)+"\n";
 ck(ft===current.text,"whole_forward_bytes");
 let r=JSON.parse(current.text);
 for(const op of [...inv.operations].reverse()){const key=op.path.slice(1);ck(eq(r[key],op.after),"reverse_preimage_"+key);if(op.op==="add")delete r[key];else r[key]=op.before;}
 const reverse=Object.fromEntries(inv.before_order.map(k=>[k,r[k]])),rt=JSON.stringify(reverse,null,2)+"\n";
 ck(rt===baseline.text,"whole_reverse_bytes");
 const changed=new Set(inv.operations.map(x=>x.path.slice(1)));
 for(const key of Object.keys(b))if(!changed.has(key))ck(eq(m[key],b[key]),"full_unchanged_field_"+key);
 ck(m.ready===false,"inert");ck(m.required_synthetic_cases===37,"mandatory37");
 ck(m.schema==="p196-five-roots-next-column-original-import-restoration-v1","schema");
 ck(m.status==="FROZEN_195_SOURCE_VERIFICATION_WITH_EXACT_ORIGINALS","status");
 ck(eq(m.imports,g.imports)&&eq(m.imports,p.imports),"full404_imports");
 ck(eq(m.topological_order,g.topological_order)&&eq(m.topological_order,p.topological_order),"full404_topological_order");
 const originals=[...m.foundation_bundle.selected,...m.original_objects],originalNames=new Set(originals.map(x=>x.module)),subjectNames=m.subjects.map(x=>x.module),all=new Set([...originalNames,...subjectNames]);
 ck(originals.length===209&&originalNames.size===209,"209_unique_originals");
 ck(subjectNames.length===195&&new Set(subjectNames).size===195,"195_unique_subjects");
 ck(subjectNames.every(n=>!originalNames.has(n))&&all.size===404,"disjoint404");
 ck(Object.keys(m.imports).length===404&&Object.keys(m.imports).every(k=>all.has(k)),"exact_graph_domain");
 ck(m.topological_order.length===404&&new Set(m.topological_order).size===404,"unique404_order");
 const order=new Map(m.topological_order.map((x,i)=>[x,i])),ext=new Set(m.external);
 for(const[n,deps]of Object.entries(m.imports)){ck(new Set(deps).size===deps.length,"unique_imports_"+n);for(const d of deps)ck(ext.has(d)||all.has(d)&&order.get(d)<order.get(n),"dependency_"+n+"_"+d);}
 const built=new Set(originalNames),subjectRecords=[];
 for(let i=0;i<m.subjects.length;i++){
  const x=m.subjects[i],prior=p.subjects[i];
  ck(x.module===prior.module,"subject_order_"+i);
  const expected={...prior,axiom_commands:prior.printed_declarations,prior_status:prior.previous_native_outcome==="UNKNOWN"?"UNKNOWN":"NOT_INVOKED",
    status:prior.previous_native_outcome==="UNKNOWN"?"PREVIOUS_NATIVE103_OUTCOME_UNKNOWN_RETAINED":"SOURCE_REVIEWED_NOT_INVOKED"};
  const actualForCompare={...x};delete actualForCompare.status;
  const expectedForCompare={...expected};delete expectedForCompare.status;
  ck(eq(actualForCompare,expectedForCompare),"complete_subject_projection_"+x.module);
  ck(x.prior_status===(prior.previous_native_outcome==="UNKNOWN"?"UNKNOWN":"NOT_INVOKED"),"prior_outcome_"+x.module);
  ck(eq(x.imports,m.imports[x.module]),"full_subject_imports_"+x.module);
  ck(x.imports.every(d=>ext.has(d)||built.has(d)),"subject_build_order_"+x.module);built.add(x.module);
  ck(x.axiom_commands.every(c=>c.startsWith("W20ScalarT240.")),"fully_qualified_prints_"+x.module);
  const staged=m.stage_needs.current_sources[i];
  ck(staged.path===x.stored_source&&eq({git_blob:staged.git_blob,bytes:staged.bytes,sha256:staged.sha256},x.source),"staged_source_"+x.module);
  subjectRecords.push({module:x.module,full_current:x,full_original_projection:prior});
 }
 ck(m.subjects.reduce((n,x)=>n+x.axiom_commands.length,0)===771,"771_prints");
 ck(m.subjects.filter(x=>x.prior_status==="UNKNOWN").length===2,"two_unknown");
 ck(m.subjects.filter(x=>x.prior_status==="NOT_INVOKED").length===193,"193_new");
 ck(eq(m.stage_needs.compile_order,subjectNames),"staged_order");
 ck(eq(m.stage_needs.single_shared_import_root,{originals:209,new_destinations:195,total:404}),"staged_shared_root");
 ck(m.stage_needs.current_source_count===195&&m.stage_needs.new_source_axiom_commands===771&&m.stage_needs.required_synthetic_cases===37,"staged_counts");
 const pool=basis.value,byFoundation=new Map(pool.foundation_bundle.selected.map(x=>[x.module,x])),byOther=new Map(pool.original_objects.map(x=>[x.module,x]));
 for(const x of m.foundation_bundle.selected)ck(eq(x,byFoundation.get(x.module)),"full_foundation_"+x.module);
 for(const x of m.original_objects.slice(0,39))ck(eq(x,byOther.get(x.module)),"full_historical_other_"+x.module);
 ck(m.foundation_bundle.selected.length===104&&m.original_objects.length===105,"104_105_split");
 const strip=x=>Object.fromEntries(Object.entries(x).filter(([k])=>k!=="selected"));
 ck(eq(strip(m.foundation_bundle),strip(b.foundation_bundle)),"whole_foundation_descriptor_exact");
 for(const x of b.foundation_bundle.selected)ck(eq(x,m.foundation_bundle.selected.find(y=>y.module===x.module)),"preserve_old_foundation_"+x.module);
 for(const x of b.original_objects)ck(eq(x,m.original_objects.find(y=>y.module===x.module)),"preserve_old_other_"+x.module);
 const std=b.original_objects.find(x=>x.module.endsWith(".ClockZeroThreeRowCellFinite"));
 ck(eq(m.original_objects[39],std),"full_std2_record_exact");
 for(const[key,value]of Object.entries({complete_predecessor_history:b.history,complete_predecessor_subjects:b.subjects,complete_predecessor_scope:b.scope,complete_predecessor_source_reviews:b.source_reviews}))ck(eq(m.history[key],value),"coherent_history_"+key);
 ck(m.source_checkpoint_provenance.all195_committed_source_reads_by_this_metadata_work===false,"checkpoint_read_scope_not_overclaimed");
 ck(snapshot.value.counts.snapshot_pending_sources===197&&snapshot.value.counts.snapshot_printed_declarations===778,"197_778_snapshot_preserved");
 ck(p.excluded_from_invocation_as_originals.length===2&&p.excluded_from_invocation_as_originals.reduce((n,x)=>n+x.printed_declarations.length,0)===7,"two_successes_seven_prints_removed");
 ck(eq(m.history.native103_unknown_histories.map(x=>x.module).sort(),m.subjects.filter(x=>x.prior_status==="UNKNOWN").map(x=>x.module).sort()),"full_unknown_history_names");
 for(const h of m.history.native103_unknown_histories)ck(h.new_outcome_inferred===false&&h.original_log_or_artifact_acquired_here===false,"unknown_not_promoted_"+h.module);
 for(const e of index.value.entries){const r=packet[e.path];ck(!!r,"packet_present_"+e.path);ck(eq(H.pin(r.text),{git_blob:e.git_blob,bytes:e.bytes,sha256:e.sha256}),"packet_full_pin_"+e.path);}
 ck(index.value.entries.length===52,"52_author_files");
 return{schema:"p196-native195-restoration-independent-structure-v1",checks,passed:checks.length,failed:0,full_subjects:subjectRecords,
  inverse:{operations:25,whole_forward_pin:H.pin(ft),whole_reverse_pin:H.pin(rt)},scope:m.scope,
  qualification:"Full metadata, source/order/print projection and whole-byte inverse only; no subject, controller, archive, payload or model invocation."};
}