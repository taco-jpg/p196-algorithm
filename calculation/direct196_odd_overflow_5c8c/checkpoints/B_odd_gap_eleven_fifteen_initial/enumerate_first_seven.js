function initializeFifteen(tail) {
 if(!["0100","0110","0111","1000"].includes(tail))throw Error("Unselected growth tail");
 const growth=[0,0,0,1,1,0,0,0,1,0,0,...tail.split("").map(Number)],initial=growth.map(g=>g?9:0);
 return{tail,growth,depth:0,records:[{codes:initial,rawWeight:"1",guardedWeight:"1",prefixCode:1,rawInputs:[],rawHistory:[initial],guardedInputs:[],guardedHistory:[initial]}],layers:[],complete:true};
}
function advanceFifteen(run,selected14,lookup,limits={records:100000,arcs:3000000}) {
 const outputs=[11,11,0,0,0,0,0],depth=run.depth,y=outputs[depth];if(y===undefined)throw Error("Seven-column boundary");
 const E=makeRawColumnChoices(),next=new Map(),guardPrefixes=new Map();let arcs=0,weightedArcs=0n,guardRejectedArcs=0,guardRejectedWeight=0n,projectionRejectedArcs=0,projectionRejectedRawWeight=0n,projectionRejectedGuardWeight=0n;
 for(const parent of run.records){const inputs=[],codes=[];
  function visit(j,z){if(j===15){arcs++;if(arcs>limits.arcs)throw Error("Arc cap: no complete claim");weightedArcs+=BigInt(parent.rawWeight);
    const prefixCode=depth<3?19*parent.prefixCode+inputs[14]:parent.prefixCode;
    let guardedWeight=BigInt(parent.guardedWeight);if(depth===2){const admitted=lookup(prefixCode)!==null;const a=guardPrefixes.get(prefixCode)||{code:prefixCode,admitted,arcs:0,weight:"0"};a.arcs++;a.weight=(BigInt(a.weight)+guardedWeight).toString();guardPrefixes.set(prefixCode,a);if(!admitted){guardRejectedArcs++;guardRejectedWeight+=guardedWeight;guardedWeight=0n;}}
    if(depth===5&&!selected14.has(codes.slice(0,14).join(","))){projectionRejectedArcs++;projectionRejectedRawWeight+=BigInt(parent.rawWeight);projectionRejectedGuardWeight+=guardedWeight;return;}
    const key=codes.join(",")+(depth<2?":"+prefixCode:""),old=next.get(key);
    if(old){old.rawWeight=(BigInt(old.rawWeight)+BigInt(parent.rawWeight)).toString();old.guardedWeight=(BigInt(old.guardedWeight)+guardedWeight).toString();if(old.guardedInputs===null&&guardedWeight>0n){old.guardedInputs=parent.guardedInputs.concat([inputs.slice()]);old.guardedHistory=parent.guardedHistory.concat([codes.slice()]);old.guardedPrefixCode=depth<3?prefixCode:parent.guardedPrefixCode;}}
    else{if(next.size>=limits.records)throw Error("State cap: no complete claim");next.set(key,{codes:codes.slice(),rawWeight:parent.rawWeight,guardedWeight:guardedWeight.toString(),prefixCode,rawInputs:parent.rawInputs.concat([inputs.slice()]),rawHistory:parent.rawHistory.concat([codes.slice()]),guardedPrefixCode:guardedWeight>0n?(depth<3?prefixCode:parent.guardedPrefixCode):null,guardedInputs:guardedWeight>0n?parent.guardedInputs.concat([inputs.slice()]):null,guardedHistory:guardedWeight>0n?parent.guardedHistory.concat([codes.slice()]):null});}return;}
   for(const[x,c]of E.choices(parent.codes[j],run.growth[j],z)){inputs.push(x);codes.push(c);visit(j+1,x);inputs.pop();codes.pop();}}
  visit(0,y);
 }
 const records=[...next.values()],layer={column:depth+1,output:y,input_records:run.records.length,raw_records:records.length,raw_states:new Set(records.map(x=>x.codes.join(","))).size,guarded_records:records.filter(x=>BigInt(x.guardedWeight)>0n).length,raw_weight:records.reduce((a,s)=>a+BigInt(s.rawWeight),0n).toString(),guarded_weight:records.reduce((a,s)=>a+BigInt(s.guardedWeight),0n).toString(),arcs,weighted_arcs:weightedArcs.toString(),guard_rejected_arcs:guardRejectedArcs,guard_rejected_weight:guardRejectedWeight.toString(),projection_rejected_arcs:projectionRejectedArcs,projection_rejected_raw_weight:projectionRejectedRawWeight.toString(),projection_rejected_guard_weight:projectionRejectedGuardWeight.toString(),guard_prefixes:[...guardPrefixes.values()].sort((a,b)=>a.code-b.code),choice_stats:E.stats(),complete:true};
 return{...run,depth:depth+1,records,layers:run.layers.concat([layer]),complete:true};
}
