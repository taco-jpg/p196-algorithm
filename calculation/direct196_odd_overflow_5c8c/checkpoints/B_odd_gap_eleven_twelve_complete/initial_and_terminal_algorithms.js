function twelveInitial(base,makeNine,h){
 const E=makeNine({states:100000,arcs:1000000,choices:2000000}),growth=E.growth.concat([0,0,h]),layers=[];
 let states=[{codes:E.initial.concat([0,0,h===0?0:9]),weight:"1",inputs:[],history:[E.initial.concat([0,0,h===0?0:9])]}];
 for(const y of[11,11,0,0,0,0]){const next=new Map();let arcs=0;
  for(const s of states){const ins=[],cs=[];function visit(j,z){if(j===12){arcs++;const key=cs.join(","),old=next.get(key);if(old)old.weight=(BigInt(old.weight)+BigInt(s.weight)).toString();else next.set(key,{codes:cs.slice(),weight:s.weight,inputs:s.inputs.concat([ins.slice()]),history:s.history.concat([cs.slice()])});return;}for(const[x,c]of E.choices(s.codes[j],growth[j],z)){ins.push(x);cs.push(c);visit(j+1,x);ins.pop();cs.pop();}}visit(0,y);}
  states=[...next.values()];layers.push({y,states:states.length,arcs,weight:states.reduce((a,s)=>a+BigInt(s.weight),0n).toString()});
 }
 const ids=new Map(base.seeds.map(([id])=>[base.states[id].join(","),id])),count=h===0?4:40,offset=h===0?64:68;
 const selected=states.filter(s=>ids.has(s.codes.slice(0,9).join(","))).map(s=>({...s,base11:16*ids.get(s.codes.slice(0,9).join(","))+4*(s.codes[9]-64)+s.codes[10]-64,vertex:count*(16*ids.get(s.codes.slice(0,9).join(","))+4*(s.codes[9]-64)+s.codes[10]-64)+s.codes[11]-offset}));
 return{growth,h,stateCount:count,offset,layers,selected,allInitialStates:states.length,stats:E.stats,complete:true};
}
function oneExtraTable(makeNine,h){
 const E=makeNine({states:100000,arcs:1000000,choices:2000000}),count=h===0?4:40,offset=h===0?64:68,table=[];
 for(let state=0;state<count;state++){const row=[];for(let y=0;y<19;y++)row.push(E.choices(offset+state,h,y).map(([x,t])=>({input:x,next:t-offset})));table.push(row);}
 return{h,count,offset,table,stats:E.stats};
}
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
