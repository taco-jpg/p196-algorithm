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
