function projectLive118(base,contract,sourceTexts,peer,author,api,H){
 const copy=x=>JSON.parse(JSON.stringify(x)),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const sources=sourceTexts.map((s,i)=>{
  const p=H.pin(s.text),expected=contract.subjects[i];
  if(p.git_blob!==expected.git_blob)throw Error("Exact source mismatch");
  const ns=s.text.match(/^namespace ([^\s]+)$/m)[1];
  const imports=Array.from(s.text.matchAll(/^import ([^\s]+)$/mg),m=>m[1]);
  const raw=Array.from(s.text.matchAll(/^#print axioms ([^\s]+)$/mg),m=>m[0]);
  const names=raw.map(x=>ns+"."+x.slice("#print axioms ".length));
  return{module:expected.module,source:p,imports,axiom_commands:names,prior_status:"NOT_INVOKED",stored_source:"source/"+expected.module.replace(/\./g,"/")+".lean.txt",status:"NOT_INVOKED",current_verification_status:"NOT_INVOKED",source_peer:pin(peer),source_handoff:pin(author),full_source_readback:true,source_print_commands:raw,planned_fully_qualified_print_commands:names.map(x=>"#print axioms "+x)};
 });
 const imports=copy(base.imports);for(const s of sources)imports[s.module]=s.imports;
 const external=new Set(base.external),seen=new Set(),active=new Set(),topological=[];
 const walk=m=>{if(external.has(m)||seen.has(m))return;if(active.has(m))throw Error("Import cycle "+m);if(!imports[m])throw Error("Missing source import "+m);active.add(m);for(const x of imports[m])walk(x);active.delete(m);seen.add(m);topological.push(m);};
 sources.forEach(s=>walk(s.module));
 const foundation=copy(base.foundation_bundle.selected),other=[...copy(base.original_objects),copy(contract.appended_original_object)];
 const original=new Set([...foundation,...other].map(r=>r.module)),current=new Set(sources.map(s=>s.module));
 if(seen.size!==27||original.size!==25||foundation.length!==23||other.length!==2)throw Error("Exact source cone count mismatch");
 for(const m of seen)if(!original.has(m)&&!current.has(m))throw Error("Unclassified import "+m);
 if([...original].some(m=>!seen.has(m))||Object.keys(imports).some(m=>!seen.has(m)))throw Error("Unused or missing module");
 if(sources.reduce((n,s)=>n+s.axiom_commands.length,0)!==6)throw Error("Print count mismatch");
 return{schema:"p196-live118-obstruction-two-source-import-projection-v1",status:"EXACT_TWO_SUBJECT_PROJECTION_NATIVE_NOT_INVOKED",source_checkpoint:contract.source_checkpoint,source_checkpoint_role:"BASE_ONLY",scope:copy(contract.scope),build_order:sources.map(s=>s.module),source_records:sources,imports,external:copy(base.external),transitive_topological_order:topological,foundation_originals:foundation,other_originals:other,source_peer:pin(peer),source_author_handoff:pin(author),current_source_api:pin(api),prior_source_and_import_inventory:pin(H.pin(JSON.stringify(base,null,2)+"\n")),qualified_forward_original:copy(base.qualified_forward_original),prior_late_verification:copy(contract.prior_late_verification),late_metadata_bindings:copy(contract.late_metadata_bindings),raw_before_install:contract.raw_gate,operations:{subject_invocations:0,compiler_invocations:0,controller_invocations:0,fixture_invocations:0,original_payload_reads:0,original_archive_opens:0,query_or_predicate_replays:0,host_probes:0}};
}