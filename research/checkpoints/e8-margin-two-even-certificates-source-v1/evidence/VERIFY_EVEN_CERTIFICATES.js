function verifyEvenCertificates(makeGraph, directCheck, fourLayers, witness, seeds) {
 const graph=makeGraph(), checks=[], requests=new Map();
 const check=(name,pass,detail)=>{checks.push({name,pass,detail});if(!pass)throw Error(name);};
 check("four_initial_set",JSON.stringify([...fourLayers[0]].sort((a,b)=>a-b))===JSON.stringify([...seeds[4]].sort((a,b)=>a-b)),fourLayers[0]);
 for(let i=0;i<5;i++){
  const out=new Set();
  for(const u of fourLayers[i]){
   requests.set(u*10+(i%2?5:4),{source:u,label:i%2?5:4,state:graph.decode(u)});
   for(const v of graph.successors(u,i%2?5:4))out.add(v);
  }
  check("exact_four_layer_"+(i+1),JSON.stringify([...out].sort((a,b)=>a-b))===JSON.stringify(fourLayers[i+1]),{from:fourLayers[i].length,to:out.size});
 }
 check("five_empty",fourLayers[5].length===0,0);
 check("witness_seed",seeds[1].includes(witness.codes[0]),witness.codes[0]);
 check("witness_length",witness.n===8&&witness.width===13&&witness.prefix_length===9&&witness.codes.length===12&&witness.labels.length===11,{n:8,width:13});
 for(let i=0;i<witness.codes.length;i++)check("witness_bound_"+i,graph.bounded(graph.decode(witness.codes[i])),graph.decode(witness.codes[i]));
 for(let i=0;i<witness.labels.length;i++){
  const d=i<9?(i%2?8:1):i===9?1:4;
  check("witness_label_"+i,witness.labels[i]===d,d);
  const equations=graph.equations(graph.decode(witness.codes[i]),graph.decode(witness.codes[i+1]),d);
  equations.forEach((ok,j)=>check("witness_equation_"+i+"_"+j,ok,{source:witness.codes[i],target:witness.codes[i+1],label:d}));
  requests.set(witness.codes[i]*10+d,{source:witness.codes[i],label:d,state:graph.decode(witness.codes[i])});
 }
 check("witness_terminal",graph.terminal(graph.decode(witness.codes.at(-1))),witness.codes.at(-1));
 const independentlyChecked=directCheck([...requests.values()]);
 check("catalog_count",independentlyChecked.catalog_count===92416,independentlyChecked.catalog_count);
 for(const row of independentlyChecked.rows)check("complete_successor_row_"+row.source+"_"+row.label,
  JSON.stringify(row.targets)===JSON.stringify(graph.successors(row.source,row.label).slice().sort((a,b)=>a-b)),row);
 return {checks,full_direct_rows:independentlyChecked,compiler_invocations:0,actual_return_claim:false};
}