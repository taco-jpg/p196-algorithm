function checkEmittedNecessaryClauses(candidate,corpus,clauses){
 const paths=[[]];for(let i=1;i<corpus.nodes.length;i++){const n=corpus.nodes[i];paths.push(paths[n.parent].concat(n.symbol));}
 const run=p=>p.reduce((a,q)=>candidate.transitions[a][q],0);
 const rows=clauses.map(c=>({id:c.id,pairs:c.pairs.map(([a,b])=>({nodes:[a,b],prefixes:[paths[a],paths[b]],states:[run(paths[a]),run(paths[b])]}))}));
 for(const r of rows)r.satisfied=r.pairs.some(p=>p.states[0]!==p.states[1]);
 return{schema:"new-emitted-necessary-separation-check-v1",rows,pass:rows.every(r=>r.satisfied),scope:"New emitted table only. The original selected branch and all five additional disjunctions are checked without turning either disjunct into an unconditional theorem."};
}
