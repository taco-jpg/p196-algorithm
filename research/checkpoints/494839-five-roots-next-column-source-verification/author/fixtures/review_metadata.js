function fixtureReviewB(H,P,manifest,api,metadata,controller,baselineController){
 const checks=[],ck=(ok,name)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const m=manifest.value,a=api.value,cf=P(controller.text,0),bf=P(baselineController.text,0);
 for(const n of ["authenticate_reused_official","authenticate_current_official","bounded_gzip","decode_object","run_process","prepare_shared_import_root"])ck(cf[n].text===bf[n].text,"old_API_exact_"+n);
 for(const[k,v]of Object.entries({subjects:195,original_dependencies:209,accepted191_dependencies:104,other_original_dependencies:105,total_modules:404,new_source_axiom_commands:771}))ck(m.scope[k]===v,"scope_"+k);
 ck(m.subjects.filter(r=>r.prior_status==="UNKNOWN").length===2,"two_unknown_histories");
 ck(m.subjects.filter(r=>r.prior_status==="NOT_INVOKED").length===193,"193_not_invoked");
 let prints=0,shared=0;for(const s of m.subjects){ck(s.axiom_commands.every(c=>c.startsWith("W20ScalarT240.")),"qualified_"+s.module);prints+=s.axiom_commands.length;shared+=s.axiom_commands.filter(c=>!c.startsWith(s.module.replace(/^P196\./,"")+".")).length;}
 ck(prints===771,"771_prints");ck(shared===743,"743_shared_namespace_prints");
 ck(Object.keys(a.metadata_bindings).length===18,"18_staged_metadata");
 for(const[name,pin]of Object.entries(a.metadata_bindings)){ck(!!metadata[name],"present_"+name);ck(eq(H.pin(metadata[name].text),pin),"full_pin_"+name);}
 const selected=new Map(a.original_objects.map(r=>[r.module,r])),installed=new Map(m.original_objects.map(r=>[r.module,r]));
 ck(a.original_objects.length===65&&selected.size===65,"65_unique_rows");
 ck(eq([...selected.keys()].sort(),a.selected_modules),"ordered65_selection");
 ck(eq(m.selected_recent_modules,a.selected_modules),"manifest65_selection");
 ck(eq(m.recent_originals,a.original_objects),"full65_rows");
 ck(eq(m.prior_recent_verifications,a.batches),"full_four_batch_history");
 const seen=new Set(),records=[];
 for(const[batchName,count]of Object.entries({native7:5,std58:58,phase27:1,global96:1})){
  const b=a.batches[batchName],result=metadata[b.result_file].value;
  ck(b.modules.length===count,"batch_size_"+batchName);
  ck(eq(b.original_result,a.metadata_bindings[b.result_file]),"original_result_pin_"+batchName);
  ck(result.canonical_acceptance===false&&result.ledger_changed===false&&result.old_source_compiles===0&&result.old_proof_replays===0,"original_no_adoption_"+batchName);
  for(const module of b.modules){
   ck(!seen.has(module),"disjoint_"+module);seen.add(module);
   const row=selected.get(module),original=result.subjects.find(r=>r.module===module);
   ck(!!row&&!!original,"original_"+module);ck(eq(row,installed.get(module)),"installed_record_"+module);
   for(const[x,y]of [["source","source"],["object","object"],["original_execution","execution"],["printed_axioms","axioms"]])ck(eq(row[x],original[y]),x+"_"+module);
   ck(eq(row.object,original.retained_original_object),"retained_identity_"+module);
   ck(original.status===(batchName==="std58"?"LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS":"OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"),"qualified_status_"+module);
   ck(row.transport.retained_commit===b.custody.commit&&row.transport.retained_path.startsWith(b.custody.prefix+"/"),"custody_"+module);
   ck(row.transport.kind===(batchName==="phase27"?"raw":"gzip"),"kind_"+module);
   ck(row.original_execution.returncode===0&&row.original_execution.termination===null&&row.original_execution.wall_limit_seconds===1200&&row.original_execution.address_space_limit_bytes===6442450944,"limits_"+module);
   ck(row.new_compile_requested===false&&row.proof_replay_requested===false,"reuse_only_"+module);
   if(batchName==="std58")ck(result.official_hosted_acceptance===false&&row.qualification===result.qualification,"local_qualification_"+module);
   records.push({module,batch:batchName,source:row.source,object:row.object,original_execution:row.original_execution,printed_axioms:row.printed_axioms,qualification:row.qualification,transport:row.transport});
  }
 }
 ck(seen.size===65,"all65_covered");
 return {checks,passed:checks.length,failed:0,records,counts:{recent_originals:65,metadata_files:18,local_originals:58,official_originals:7,prints,shared_namespace_prints:shared}};
}