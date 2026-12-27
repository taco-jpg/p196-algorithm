function twelveAcceptance(base,eleven,neutralTable,lastTable,terminal) {
 const entries=[];
 for(const e of eleven.acceptance)for(let c=0;c<lastTable.count;c++){
  const paths=[],base11=e.vertex;
  for(let path=0;path<e.paths.length;path++){const p=e.paths[path],t=terminal.paths[p.terminalPath],a=neutralTable[base11%16][t.firstInputs[8]][p.firstChoice],b=neutralTable[a.extra][t.secondInputs[8]][p.secondChoice];
   lastTable.table[c][a.inputs[1]].forEach((s,firstChoice)=>lastTable.table[s.next][b.inputs[1]].forEach((z,secondChoice)=>{
    const before=lastTable.offset+s.next,after=lastTable.offset+z.next,low=Math.floor(before%4/2),high=before%2;
    const good=lastTable.h===0?[0,3].includes(z.next):(z.input%2===0&&after%2===low&&Math.floor((z.input+low)/10)===high);
    if(good)paths.push({elevenTerminal:path,firstChoice,secondChoice,oldestCentre:lastTable.h===0?[]:[z.input]});
   }));
  }
  if(paths.length)entries.push({vertex:base11*lastTable.count+c,paths});
 }
 return{h:lastTable.h,entries,terminalPaths:entries.reduce((s,x)=>s+x.paths.length,0)};
}
function advanceTwelve(base,neutralTable,lastTable,good11,frontier,cap=800000) {
 const mark=new Uint8Array(base.states.length*16*lastTable.count),next=[],limit=lastTable.count;let arcs=0;
 for(let pos=0;pos<frontier.length;pos++){const v=frontier[pos],q=Math.floor(v/limit),s=v%limit,id=Math.floor(q/16),e=q%16;
  for(const[to,ins]of base.outgoing[id])for(const z of neutralTable[e][ins[8]]){const b=to*16+z.extra;if(!good11.has(b))continue;for(const a of lastTable.table[s][z.inputs[1]]){arcs++;const w=b*limit+a.next;if(!mark[w]){mark[w]=1;next.push(w);}}}
  if(next.length>cap)return{complete:false,cap,processed:pos+1,arcs,next};
 }
 return{complete:true,arcs,next:next.sort((a,b)=>a-b)};
}
