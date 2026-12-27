function repairTwoCells(corpus,baseTable,initialConflict,inspect,maxEvaluations){
 const table=baseTable.map(r=>r.slice());let evaluations=0,best=null;
 function cells(w){let s=0;const out=[];for(const q of w.pairs){out.push([s,q]);s=table[s][q];}return out;}
 const initialCells=[...new Map(cells(initialConflict.positive).concat(cells(initialConflict.negative)).map(x=>[x.join(","),x])).values()];
 const visited=[];
 for(const [a,q]of initialCells){
  const old=table[a][q];
  for(let t=0;t<21;t++){if(t===old)continue;table[a][q]=t;
   const first=inspect(corpus,table,true);evaluations++;if(first.score===0){best={transitions:table.map(r=>r.slice()),evaluation:first,changes:[{state:a,symbol:q,before:old,after:t}]};break;}
   const candidates=first.conflicts.slice(0,4).flatMap(c=>cells(c.positive).concat(cells(c.negative)));
   const secondCells=[...new Map(candidates.map(x=>[x.join(","),x])).values()].filter(([s,u])=>s!==a||u!==q);
   let tried=0;
   for(const [s,u]of secondCells){const previous=table[s][u];for(let v=0;v<21;v++){if(v===previous)continue;if(evaluations>=maxEvaluations)break;table[s][u]=v;const result=inspect(corpus,table,false);evaluations++;tried++;if(result.score===0){const checked=inspect(corpus,table,true);evaluations++;best={transitions:table.map(r=>r.slice()),evaluation:checked,changes:[{state:a,symbol:q,before:old,after:t},{state:s,symbol:u,before:previous,after:v}]};break;}}table[s][u]=previous;if(best||evaluations>=maxEvaluations)break;}
   visited.push({firstChange:{state:a,symbol:q,after:t},firstScore:first.score,secondEvaluations:tried});
   if(best||evaluations>=maxEvaluations)break;
  }
  table[a][q]=old;if(best||evaluations>=maxEvaluations)break;
 }
 if(best)best.terminals=Array.from({length:21},(_,s)=>best.evaluation.forced.slice(s*11,(s+1)*11).map(Boolean));
 return{schema:"concrete21-bounded-two-cell-repair-v1",maxEvaluations,evaluations,initialCells,visited,best,status:best?"FINITE_CONSTRAINT_MODEL_FOUND_NOT_GLOBAL_CLOSURE":"NO_MODEL_IN_EXAMINED_BOUNDED_NEIGHBORHOOD_NOT_UNSAT"};
}