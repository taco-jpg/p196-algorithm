function builder(input){
 const list=w=>"["+w.join(",")+"]",key=w=>JSON.stringify(w),code=w=>w.reduce((a,d)=>19*a+d,1),nodes=input.nodes;
 const byWord=new Map(nodes.map(n=>[key(n.word),n])),tables=new Map();
 for(const t of input.tables)for(const row of t.rows)tables.set(key(row.target),{module:t.module,rowsName:t.rowsName,row});
 for(const n of nodes.filter(n=>n.kind==="new")){if(!n.parents.every(w=>byWord.has(key(w))&&byWord.get(key(w)).rank<n.rank))throw Error("rank closure");if(JSON.stringify(tables.get(key(n.word))?.row.predecessors)!==JSON.stringify(n.parents))throw Error("saved row mismatch");}
 const tree=ns=>{if(!ns.length)return"RankTree.empty";const m=Math.floor(ns.length/2),v=ns[m];return`(RankTree.node ${code(v.word)} ${list(v.word)} ${v.rank}\n    ${tree(ns.slice(0,m))}\n    ${tree(ns.slice(m+1))})`;};
 const shape=ns=>{if(!ns.length)return"True";const m=Math.floor(ns.length/2),v=ns[m];return`(${shape(ns.slice(0,m))} ∧ checkRow rankTree SevenColumn.prefixPredecessors ${list(v.word)} ${v.rank} = true ∧ ${shape(ns.slice(m+1))})`;};
 const proof=ns=>{if(!ns.length)return"True.intro";const m=Math.floor(ns.length/2),v=ns[m],i=nodes.findIndex(n=>key(n.word)===key(v.word));return`⟨${proof(ns.slice(0,m))}, row_${i}, ${proof(ns.slice(m+1))}⟩`;};
 let source=input.prelude+`def ${input.rootName} : List Word := [${input.roots.map(n=>list(n.word)).join(",")}]\n\ndef rankTree : RankTree :=\n  ${tree(nodes)}\n\n`;
 nodes.forEach((n,i)=>{source+=`private theorem row_${i} :\n    checkRow rankTree SevenColumn.prefixPredecessors ${list(n.word)} ${n.rank} = true := by\n`;if(n.kind==="existing"){if(key(n.word)!=="[1,2,18,16,17]"||n.rank!==0)throw Error("unexpected old seed");source+="  simp only [checkRow, existing_zero_empty, List.all_nil]\n\n";}else{const t=tables.get(key(n.word)),ps="["+n.parents.map(list).join(",")+"]";source+=`  have hExact : SevenColumn.prefixPredecessors ${list(n.word)} = ${ps} :=\n    exact_table_row _ _ _ _root_.Direct196Nongrowth.${t.module}.checked_rows\n      (show (${list(n.word)}, ${ps}) ∈\n        _root_.Direct196Nongrowth.${t.module}.${t.rowsName} by decide)\n  simp only [checkRow, hExact] <;> decide\n\n`;}});
 source+=`theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by\n  change ${shape(nodes)}\n  exact ${proof(nodes)}\n`+input.suffix;
 return{source,nodes:nodes.length,roots:input.roots.length,status:"SOURCE_ONLY_UNCOMPILED"};
}
return builder;
