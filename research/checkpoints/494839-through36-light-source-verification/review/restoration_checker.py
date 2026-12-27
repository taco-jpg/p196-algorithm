function reviewRestoration33(H,r,base,readiness,index,history,api,scope) {
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 ck("inert",r.ready===false&&r.qualification.ready===false);
 ck("exact_scope",same(r.scope,scope)&&r.required_synthetic_cases===37);
 ck("limits_retained",same(r.limits,base.limits));
 for(const[k,v]of Object.entries(base.foundation_bundle))if(k!=="selected")ck("foundation_field."+k,same(r.foundation_bundle[k],v));
 for(const k of ["prior_official","official_success_authentication_basis","qualified_forward_original"])ck("historical."+k,same(r[k],base[k]));
 ck("all_subjects33",r.subjects.length===33&&index.sources.length===33);
 ck("all_originals153",r.original_objects.length===49&&r.foundation_bundle.selected.length===104);
 ck("source_order",same(r.subjects.map(s=>s.module),index.sources.map(s=>s.module)));
 ck("same_imports",same(r.imports,readiness.imports));
 ck("same_external",same(r.external,readiness.external));
 ck("history_whole",same(r.subject_history,history));
 ck("recent_metadata_whole",same(r.recent_originals,api.original_objects)&&same(r.recent_metadata_bindings,api.metadata_bindings)&&r.recent_originals_api.git_blob==="774b43f79577c1b1988f082ffe173473e8e91c7a");
 const originals=new Map([...r.original_objects,...r.foundation_bundle.selected].map(x=>[x.module,x]));
 ck("originals_unique",originals.size===153);
 for(const rec of readiness.originals)ck("whole_original."+rec.module,same(originals.get(rec.module),rec.complete_retained_record));
 let prints=0;
 for(let n=0;n<r.subjects.length;n++){
  const s=r.subjects[n],p=index.sources[n],h=history.subjects[n];
  ck("source."+s.module,same(s.source,p.pin));
  ck("imports."+s.module,same(s.imports,p.imports)&&same(s.imports,r.imports[s.module]));
  ck("prints."+s.module,same(s.printed_declarations,p.printed_declarations)&&same(s.axiom_commands,p.printed_declarations));
  ck("full_prints."+s.module,same(s.planned_fully_qualified_print_commands,p.printed_declarations.map(x=>"#print axioms "+x)));
  ck("history."+s.module,s.prior_status===h.prior_status&&s.verification_kind===h.verification_kind&&same(s.original_native195_record,h.original_native195_record));
  ck("uninvoked_scope."+s.module,s.status==="CURRENT_SOURCE_NATIVE_PENDING"&&s.current_verification_status==="NOT_INVOKED_IN_THIS_PROJECTED_SCOPE");
  ck("disjoint_original."+s.module,!originals.has(s.module));
  ck("order."+s.module,s.order===n);
  prints+=s.source_print_commands.length;
 }
 ck("exact200prints",prints===200);
 for(const m of history.qualification_gap_modules)ck("gap_not_restored."+m,!originals.has(m));
 const topo=readiness.topological_order,order=new Map(topo.map((m,n)=>[m,n]));
 ck("whole186ordered",topo.length===186&&order.size===186);
 for(const[m,deps]of Object.entries(r.imports))for(const d of deps)ck("import_order."+m+"."+d,readiness.external.includes(d)||order.get(d)<order.get(m));
 ck("current_sources_all_staged",same(r.stage_needs.current_sources,r.subjects.map(s=>s.stored_source)));
 ck("source_presence_not_invented",r.source_checkpoint_provenance.role==="BASE_ONLY"&&r.source_checkpoint_provenance.source_presence_at_base==="NOT_ASSERTED");
 ck("current_pins_authoritative",same(r.source_checkpoint_provenance.separately_pinned_sources,r.subjects.map(s=>s.source)));
 ck("baseline_history_full",same(r.history.previous_subjects,base.subjects)&&same(r.history.previous_qualification,base.qualification));
 ck("no_new_execution",r.execution.compiler_invocations===0&&r.execution.subject_invocations===0&&Object.values(r.execution).filter(x=>typeof x==="number").every(x=>x===0));
 return {schema:"p196-native33-restoration-independent-root-comparison-v1",status:"PASS_EXACT_METADATA_SOURCE_ONLY_EXECUTABLE_CANDIDATE_PENDING",checks,counts:{checks:checks.length,subjects:33,originals:153,foundation:104,other_originals:49,modules:186,prints:200,fixtures:37},qualification:"All original records and limits are retained; this comparison does not execute authentication, fixtures, restoration, decoding or native code.",execution:{metadata_only:true,original_payload_reads:0,host_actions:0,native_invocations:0}};
}
