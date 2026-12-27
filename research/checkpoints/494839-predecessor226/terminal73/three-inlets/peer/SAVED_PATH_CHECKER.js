function checkSavedPaths(bindings, original, sourcePin, originalPin) {
 const checks=[]; const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("subject_pin",eq(bindings.source,sourcePin));
 ck("original_pin",eq(bindings.original,originalPin));
 ck("counts",bindings.paths.length===12&&bindings.nodes.length===12&&bindings.edges.length===13);
 ck("no_execution",bindings.physical_predicate_calls===0&&bindings.query_invocations===0&&bindings.native_invocations===0);
 for(const node of bindings.nodes)ck("original_node:"+node.id,eq(node,original.nodes.find(x=>x.id===node.id)));
 for(const edge of bindings.edges)ck("original_edge:"+edge.id,eq(edge,original.edges.find(x=>x.id===edge.id)));
 const expected=[{root:14,prefix:[11,12,14],required:0,wrong:1},{root:15,prefix:[11,12,15],required:1,wrong:0},{root:24,prefix:[11,17,5],required:1,wrong:0}];
 for(const x of expected){
  const ps=bindings.paths.filter(p=>p.root===x.root);
  ck("four_later_bit_combinations:"+x.root,eq(ps.map(p=>p.other_inlets),[[0,0],[0,1],[1,0],[1,1]]));
  const n=original.nodes.find(y=>y.id===x.root);
  ck("source_literal:"+x.root,eq(n.prefix,x.prefix)&&n.phase===73);
  for(const p of ps){
   const tag=x.root+":"+p.other_inlets.join(",");
   ck(tag+":shape",p.nodes.length===4&&p.edges.length===3&&p.wanted===x.required&&p.wrong===x.wrong);
   ck(tag+":first_node",p.nodes[0]===x.root);
   for(let j=0;j<3;j++){
    const edge=original.edges.find(y=>y.id===p.edges[j]);
    const a=original.nodes.find(y=>y.id===p.nodes[j]);
    const z=original.nodes.find(y=>y.id===p.nodes[j+1]);
    ck(tag+":join:"+j,edge.source===a.id&&edge.target===z.id&&edge.phase===73+j&&a.phase===73+j&&z.phase===74+j);
    ck(tag+":literal:"+j,eq(edge.raw,z.prefix)&&eq(edge.destination,z.prefix));
    ck(tag+":inlet:"+j,edge.eta===(j===0?x.wrong:p.other_inlets[j-1]));
   }
   const last=original.nodes.find(y=>y.id===p.nodes[3]);
   ck(tag+":terminal_literal",eq(p.phase76,last.prefix));
   ck(tag+":terminal_pair",eq(p.phase76.slice(0,2),[1,1]));
  }
 }
 return {schema:"p196-three-special-inlets-independent-saved-paths-v1",status:checks.every(x=>x.pass)?"CLOSED_SAVED_RECORDS_ONLY":"BLOCKED",counts:{total:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},checks,method:"Exact whole saved records, phase/source/target IDs, both later-inlet combinations, literal endpoint projection. No transition, rawNext, normalization, guard, query or native evaluation."};
}
