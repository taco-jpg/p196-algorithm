function assessSuffixHeaders(input) {
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 const root="P196.W20ScalarT240.Terminal22Selected16ResidualPhase36Reuse",lookup="P196.W20ScalarT240.Terminal22Selected16ResidualThrough36ProviderLookup",p="P196.W20ScalarT240.";
 function check(label,ok){checks.push({label,pass:!!ok});if(!ok)throw Error(label);}
 const external=new Set(input.inventory.external),currentSet=new Set(Object.keys(input.readiness.imports)),accepted=new Set(input.readiness.originals.map(x=>x.module));
 function reach(g,roots){const seen=new Set(),missing=new Set();function go(n){if(external.has(n)||!n.startsWith("P196."))return;if(seen.has(n))return;seen.add(n);if(!g[n]){missing.add(n);return;}for(const d of g[n])go(d);}for(const r of roots)go(r);return {nodes:[...seen].sort(),missing:[...missing].sort()};}
 function scenario(name,adjust){
   const graph=clone(input.inventory.imports);adjust(graph);
   const x=reach(graph,[root]),combined=reach(graph,[root,...input.readiness.subjects.map(x=>x.module)]);
   const added=x.nodes.filter(n=>!currentSet.has(n));
   return {name,graph,...x,combined,added,counts:{suffix_modules:x.nodes.length,combined_modules:combined.nodes.length,missing_headers:x.missing.length,existing_current33_nodes:x.nodes.filter(n=>currentSet.has(n)).length,accepted_originals:x.nodes.filter(n=>accepted.has(n)).length,additional_unaccepted_module_names:added.length,combined_pending:combined.nodes.filter(n=>!accepted.has(n)).length}};
 }
 const variants=[
   scenario("CURRENT_UNSLICED_LOWER_BOUND",()=>{}),
   scenario("DIRECT36_TO52_ONLY_KEEP_FREE65_STOP",g=>{g[root]=[lookup,...Array.from({length:17},(_,i)=>p+"Terminal22Preimage171EarlierStep"+(i+36)),p+"Terminal22Selected16ShorterGuardSupport"];}),
   scenario("DIRECT36_TO52_AND_LOOKUP_SPLIT",g=>{g[root]=[lookup,...Array.from({length:17},(_,i)=>p+"Terminal22Preimage171EarlierStep"+(i+36)),p+"Terminal22Selected16ShorterGuardSupport"];g[lookup]=g[lookup].filter(x=>x!==p+"Terminal22Selected16Free65Stops");})
 ];
 const expected=[[824,825,1,639],[632,633,1,447],[630,631,0,445]];
 variants.forEach((x,i)=>check("scenario_counts:"+x.name,eq([x.nodes.length,x.combined.nodes.length,x.missing.length,x.added.length],expected[i])));
 const final=variants[2],by=new Map(input.addedRecords.map(x=>[x.module,x]));
 check("443_existing_and2_proposed",input.addedRecords.filter(x=>!x.planned_source_change).length===443&&input.addedRecords.filter(x=>x.planned_source_change).length===2);
 for(const n of final.added){
   const r=by.get(n);check("source_pin:"+n,!!r&&/^[0-9a-f]{40}$/.test(r.source.git_blob)&&/^[0-9a-f]{64}$/.test(r.source.sha256));
   check("no_extra_original:"+n,!accepted.has(n)&&r.current_accepted_original_binding===false);
   check("projected_header:"+n,eq(r.projected_imports,final.graph[n]));
   if(r.imports&&!r.planned_source_change)check("inherited_index_header:"+n,eq(r.imports,final.graph[n]));
 }
 for(const [n,deps]of Object.entries(final.graph).filter(([n])=>final.nodes.includes(n))){
   check("all_dependencies_bound:"+n,deps.every(d=>external.has(d)||final.nodes.includes(d)));
   if(currentSet.has(n))check("unchanged_current33_header:"+n,eq(deps,input.readiness.imports[n]));
 }
 for(const s of input.earlierShapes){
   if(s.phase<45)check("earlier_local_nonempty:"+s.phase,s.definitions.some(d=>d.name==="aTree"+s.phase&&d.text.includes(".node")));
   else check("earlier_local_empty:"+s.phase,s.definitions.some(d=>d.name==="aTree"+s.phase&&d.text.trim()==="def aTree"+s.phase+" : PrefixTree :=\n  .empty"));
   check("earlier_inherited_join:"+s.phase,s.definitions.some(d=>d.name==="oneTree"+s.phase&&d.text.includes(".join Terminal22PersistentThreeColumnFourCut.oneTree"+s.phase+" (.leaf aTree"+s.phase+")")));
 }
 for(const s of input.shorterEvidence){if(s.phase<53)check("inherited_nonempty:"+s.phase,s.contains_node===true&&s.first_literal!==null);else check("inherited_terminal_empty53",s.explicit_empty===true);}
 check("20_prior_memberships",input.lookup.results.filter(x=>x.bindings.some(b=>b.name==="W20ScalarT240.Terminal22Preimage171Earlier.oneTree36")).length===20);
 check("20_only_local_or_whole_earlier",input.lookup.results.filter(x=>x.bindings.some(b=>b.name==="W20ScalarT240.Terminal22Preimage171Earlier.oneTree36")).every(x=>x.bindings.every(b=>b.name.startsWith("W20ScalarT240.Terminal22Preimage171Earlier."))));
 check("51_qualified_process_records",input.native195Matches.matches.length===51&&input.native195Matches.different.length===0);
 check("none_qualified_adopted",input.native195Matches.matches.every(x=>x.adopted_as_original===false&&x.qualification.includes("unavailable")));
 return {status:"PASS_READ_ONLY_METADATA_AND_SOURCE_SHAPES",checks:checks.length,complete_checks:checks,scenarios:variants.map(({graph,...x})=>x),unchanged_native33:true,source_mutations:0,predicate_or_query_evaluations:0,old_attempt_access:0};
}