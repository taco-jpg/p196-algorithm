function constructSixteenthRoots(pump,oneRowExploration,prefixDiagnostic,ordinarySkeleton){
 const roots=[],row=oneRowExploration.results.find(r=>r.growth===0);
 for(const code of[64,67]){const loop=row.cycles.find(x=>x.from===code).paths.find(x=>x.code===code),suffix=row.terminals.find(x=>x.from===code).paths[0];if(!loop||!suffix)throw Error("missing productive loop");
  for(let j=0;j<32;j++)roots.push({vertex:4*pump.cycle[j].from+loop.states[j]-64,vertex15:pump.cycle[j].from,state16:loop.states[j],cycleStartCode:code,rotation:j,loop,suffix});
 }
 const diag=prefixDiagnostic.rows.find(r=>r.growth===0),known=[];
 for(let n=7;n<=19;n++){const v15=n===7?ordinarySkeleton.seed.vertex:pump.prefix[n-1].to,c=diag.layers[n].states[0];if(!Number.isInteger(v15)||!Number.isInteger(c))throw Error("known");known.push({vertex:4*v15+c-64,vertex15:v15,state16:c,prefixColumns:n});}
 return{roots,known};
}
