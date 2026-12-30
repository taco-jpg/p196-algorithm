function projectRemaining19() {
 const H=eval("("+load("semantic_hashing_source")+")")();
 const canonical=v=>Array.isArray(v)?"["+v.map(canonical).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}":JSON.stringify(v);
 const checks=[],ck=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error(id)},eq=(a,b)=>canonical(a)===canonical(b);
 const baseline=load("semantic_remaining19_original_restoration"),baseIndex=load("semantic_remaining19_base_source_index");
 const original=load("semantic_through27_native_result"),added=load("semantic_remaining19_original14_rows"),contract=load("semantic_remaining19_contract"),recent=load("semantic_remaining19_recent_api"),history=load("semantic_remaining19_history");
 const b=baseline.value,c=contract.value,r=original.value;
 const origBy=new Map(r.subjects.map(s=>[s.module,s]));
 const oldBy=new Map(b.subjects.map(s=>[s.module,s]));
 const passNames=new Set(added.value.rows.map(s=>s.module));
 const repairs=[...load("semantic_remaining19_repair27_index").value.files,...load("semantic_remaining19_repair36_index").value.files];
 const repairBy=new Map(repairs.map(s=>[s.module,s]));
 const exactSources=new Map([...load("semantic_through27_repair_sources"),...load("semantic_through36_repair_sources")].map(s=>[s.module,s]));
 const cache=load("semantic_through45_reference_cache");
 for(const s of c.current_subjects)if(!exactSources.has(s.module)){const z=cache[s.source.git_blob];ck("cached exact source "+s.module,!!z);exactSources.set(s.module,{module:s.module,path:s.stored_source,text:z.text,pin:z.pin});}
 ck("all33 original outcomes",r.subjects.length===33);
 ck("exact14 successes",passNames.size===14&&eq([...passNames].sort(),r.successful_subjects.slice().sort()));
 ck("original6 observed failures",r.subjects.filter(s=>s.status==="OFFICIAL_COMPILE_FAILED").length===6);
 ck("original13 blocked",r.subjects.filter(s=>s.status==="BLOCKED_BY_FAILED_SUBJECT").length===13);
 ck("19 exact remaining order",eq(c.current_subjects.map(s=>s.module),b.subjects.filter(s=>!passNames.has(s.module)).map(s=>s.module)));
 const headerRows=[];
 for(const [i,s]of c.current_subjects.entries()){
   const text=exactSources.get(s.module).text,old=oldBy.get(s.module),observed=origBy.get(s.module),repair=repairBy.get(s.module);
   ck("full source pin "+s.module,eq(H.pin(text),s.source));
   const imports=[...text.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
   const ns=text.match(/^namespace\s+(\S+)/m)?.[1];
   const commands=[...text.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
   const prints=commands.map(n=>n.startsWith("W20ScalarT240.")?n:ns+"."+n);
   ck("imports "+s.module,eq(imports,s.imports)&&eq(imports,b.imports[s.module]));
   ck("namespace "+s.module,ns===s.namespace);
   ck("source print lines "+s.module,eq(commands.map(n=>"#print axioms "+n),s.source_print_commands));
   ck("fully qualified prints "+s.module,eq(prints,s.printed_declarations)&&eq(prints,s.axiom_commands));
   ck("preserved old prints "+s.module,eq(prints,old.printed_declarations));
   ck("current order "+s.module,s.order===i);
   ck("original outcome history "+s.module,eq(s.original_native33_record,observed));
   ck("previous source "+s.module,eq(s.previous_source,old.source));
   ck("historical status "+s.module,s.prior_status===observed.status);
   if(repair){ck("repaired source "+s.module,eq(s.source,repair.current_source));ck("repaired old pin "+s.module,eq(old.source,repair.original_source));}
   else ck("seven unchanged blocked sources "+s.module,eq(s.source,old.source)&&observed.status==="BLOCKED_BY_FAILED_SUBJECT");
   if(observed.status==="BLOCKED_BY_FAILED_SUBJECT")ck("blocked has no native execution "+s.module,!observed.execution&&!observed.object);
   headerRows.push({module:s.module,source:s.source,imports,namespace:ns,source_print_commands:s.source_print_commands,printed_declarations:prints,whole_source_bytes:H.pin(text).bytes});
 }
 for(const a of added.value.rows){
   const old=oldBy.get(a.module),observed=origBy.get(a.module);
   ck("original14 source unchanged "+a.module,eq(a.source,old.source)&&eq(a.source,observed.source));
   ck("original14 object "+a.module,eq(a.object,observed.object));
   ck("original14 process "+a.module,eq(a.original_execution,observed.execution));
   ck("original14 axioms "+a.module,eq(a.printed_axioms,observed.axioms));
   ck("original14 success "+a.module,observed.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&observed.execution.returncode===0);
   ck("original14 exact imports "+a.module,eq(added.value.original_import_lists[a.module],b.imports[a.module]));
   ck("original14 mandatory raw verification "+a.module,a.bounded_gzip_and_raw_verification_required===true&&a.raw_verification_completed===false&&a.committed_gzip_readback_completed===true);
   ck("original14 no replay "+a.module,a.new_compile_requested===false&&a.proof_replay_requested===false);
 }
 const originals=[...b.original_objects,...added.value.rows];
 const originalNames=[...b.foundation_bundle.selected.map(x=>x.module),...originals.map(x=>x.module)];
 const selectedNames=c.current_subjects.map(s=>s.module),union=new Set([...originalNames,...selectedNames]);
 ck("foundation104 preserved",b.foundation_bundle.selected.length===104);
 ck("other49 plus14",b.original_objects.length===49&&originals.length===63);
 ck("original167 disjoint",originalNames.length===167&&new Set(originalNames).size===167&&!selectedNames.some(m=>originalNames.includes(m)));
 ck("graph186 identity",union.size===186&&eq([...union].sort(),Object.keys(b.imports).sort()));
 ck("exact unchanged all186 imports",eq(b.imports,baseIndex.value.imports));
 const visited=new Set(),temporary=new Set(),closure=[];
 function visit(m){
  if(visited.has(m))return;
  ck("cycle-free "+m,!temporary.has(m));temporary.add(m);
  const deps=b.imports[m];ck("known import module "+m,!!deps);
  for(const d of deps){if(b.external.includes(d))continue;ck("import binding "+m+" -> "+d,union.has(d));visit(d);}
  temporary.delete(m);visited.add(m);closure.push(m);
 }
 for(const m of selectedNames)visit(m);
 ck("complete exact closure186",visited.size===186&&eq([...visited].sort(),[...union].sort()));
 const selectedOrder=new Map(selectedNames.map((m,i)=>[m,i]));
 for(const s of c.current_subjects)for(const d of s.imports)if(selectedOrder.has(d))ck("subject dependency order "+s.module+" -> "+d,selectedOrder.get(d)<s.order);
 const prints=c.current_subjects.reduce((n,s)=>n+s.printed_declarations.length,0),oldPrints=b.subjects.reduce((n,s)=>n+s.printed_declarations.length,0),passedPrints=b.subjects.filter(s=>passNames.has(s.module)).reduce((n,s)=>n+s.printed_declarations.length,0);
 ck("185 exact remaining prints",prints===185&&oldPrints===200&&passedPrints===15);
 ck("recent24 exact modules",recent.value.original_objects.length===24&&recent.value.selected_modules.length===24);
 for(const old of b.recent_originals){ck("old recent10 exact "+old.module,eq(old,recent.value.original_objects.find(x=>x.module===old.module)));}
 for(const addedRow of added.value.rows){ck("new recent14 exact "+addedRow.module,eq(addedRow,recent.value.original_objects.find(x=>x.module===addedRow.module)));}
 ck("metadata23 pins",Object.keys(recent.value.metadata_bindings).length===23);
 const value={schema:"p196-through36-remaining19-source-import-print-projection-v1",status:"EXACT_METADATA_ONLY_NOT_ACTIVATED",
   predecessor_source_index:baseIndex.pin,predecessor_restoration:baseline.pin,runtime_contract:contract.pin,
   original_native33_result:original.pin,original14_rows:added.pin,repair_peer:load("semantic_remaining19_repair_peer").pin,
   counts:{subjects:19,originals:167,foundation:104,other_originals:63,modules:186,prints:185,observed_failure_repairs:6,blocked_source_inferred_repairs:6,unchanged_blocked:7,excluded_original_successes:14,excluded_original_prints:15},
   subjects:c.current_subjects,headers:headerRows,imports:b.imports,external:b.external,topological_order:closure,
   foundation_bundle:b.foundation_bundle,original_objects:originals,subject_history:history.value,
   original_successes_preserved:added.value.rows,prior_original33_subjects:b.subjects,
   source_reviews:[...b.source_reviews,load("semantic_remaining19_repair_peer").pin],
   qualification:{old153_records_preserved:true,all14_successful_source_pins_unchanged:true,all12_repairs_source_only:true,
     original14_gzip_full_readback:true,original14_raw_verification_completed:false,raw_verification_required_before_install:true,
     qualified_forward_preserved:b.qualified_forward_original,active_native47_changed:false,old_4238:"CONSUMED_UNOBSERVED_NOT_READ_NOT_RETRIED",
     scope_preparation_only:true,controller_or_restoration_freeze_in_this_projection:false},
   execution:{source_invocations:0,controller_invocations:0,fixtures:0,old_object_payload_reads:0,raw_decompressions:0,host_probes:0,ref_actions:0}};
 const serialized=JSON.stringify(value,null,2)+"\n",artifact={text:serialized,pin:H.pin(serialized),value};
 store("semantic_remaining19_projection_artifact",artifact);store("semantic_remaining19_exact_sources",[...exactSources.values()]);
 store("semantic_remaining19_projection_checks",{schema:"p196-through36-remaining19-projection-comparison-v1",checks,counts:{checks:checks.length,failures:0},predicate_or_native_evaluations:0});
 return{pin:artifact.pin,counts:value.counts,checks:checks.length};
}
