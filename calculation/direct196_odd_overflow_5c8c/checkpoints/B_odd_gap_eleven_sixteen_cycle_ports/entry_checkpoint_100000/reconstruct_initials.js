function reconstructFifteenHistory(parents,endpoint,guarded){const selected=guarded?endpoint.guarded:endpoint.raw;const ref=selected==="raw"?endpoint.raw:selected;if(!ref)throw Error("missing selected history");const p=parents[ref.parent],useGuard=guarded&&selected!=="raw";return {inputs:(useGuard?p.guardedInputs:p.rawInputs).concat([ref.inputs]),states:(useGuard?p.guardedHistory:p.rawHistory).concat([endpoint.codes])};}
function reconstructSixteenthInitials(parents,endpoints,initial50,reconstructFifteenHistory,makeRawColumnChoices,lookup){
 const raw=makeRawColumnChoices(),byCodes=new Map(endpoints.map(e=>[e.codes.join(","),e])),lifted=[];let failed=0,guardRejected=0;
 for(const seed of initial50.selected){const endpoint=byCodes.get(seed.codes.join(","));if(!endpoint)throw Error("seed endpoint");const h=reconstructFifteenHistory(parents,endpoint,true);let paths=[{code:0,inputs:[],states:[0]}];
  for(let n=0;n<7;n++){const next=new Map();for(const p of paths)for(const[x,c]of raw.choices(p.code,0,h.inputs[n][14])){const q={code:c,inputs:p.inputs.concat([x]),states:p.states.concat([c])};if(n===2&&lookup(q.inputs).rank!==0){guardRejected++;continue;}const key=c+(n<2?":"+q.inputs.join(","):"");if(!next.has(key))next.set(key,q);}paths=[...next.values()];}
  if(!paths.length)failed++;for(const p of paths){const inputs=h.inputs.map((xs,n)=>xs.concat([p.inputs[n]])),states=h.states.map((xs,n)=>xs.concat([p.states[n]]));lifted.push({vertex:4*seed.vertex+p.code-64,vertex15:seed.vertex,state16:p.code,prefixColumns:7,history:{inputs,states},oldestPrefixRank:lookup(p.inputs.slice(0,3)).rank});}
 }
 return{lifted,failed,guardRejected};
}

