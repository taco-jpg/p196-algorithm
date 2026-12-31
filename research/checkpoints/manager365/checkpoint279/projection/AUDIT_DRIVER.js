return function(projectionBody,lookupBody,forwardBody,treeFiles){
const build=Function(projectionBody)(),lookup=Function(lookupBody)(),forward=Function(forwardBody)();
const result=build(),checks=[];
for(const m of result.modes){
 m.lookups=lookup(treeFiles,m.triples);
 const members=new Set(m.lookups.filter(x=>x.rank!==null).map(x=>x.word.join(",")));
 m.accepted_triples=m.triples.filter(x=>members.has(x.join(",")));
 for(const w of m.correlated){
  const [h,p,g,r]=w.inner_boundaries;
  for(const [input,e,expected] of [[w.oldest,h,w.p.prefix],[w.p.prefix,p,w.g.prefix],[w.g.prefix,g,w.r.prefix]])
   if(JSON.stringify(forward(input,e))!==JSON.stringify(expected))throw Error("literal forward equation mismatch");
  w.s_prefix=forward(w.r.prefix,r);
  if(w.s_prefix.some(x=>x>9))throw Error("full-guard projection image mismatch");
 }
 m.accepted_correlated=m.correlated.filter(x=>members.has(x.oldest.join(",")));
 m.accepted_triple_count=m.accepted_triples.length;m.accepted_case_count=m.accepted_correlated.length;
 const derived=[...new Map(m.accepted_correlated.flatMap(x=>[x.p.prefix,x.g.prefix,x.r.prefix,x.s_prefix]).map(x=>[x.join(","),x])).values()];
 m.derived_unique_lookups=lookup(treeFiles,derived);
 if(m.derived_unique_lookups.some(x=>x.rank===null))throw Error("original closure membership mismatch");
 checks.push({mode:m.mode,local_assignments:m.correlated.length,literal_forward_equation_joins:3*m.correlated.length,small_image_joins:m.correlated.length,selected_correlated:m.accepted_correlated.length,derived_unique_lookup_count:derived.length,all_derived_members:true});
}
return {result,checks};
};