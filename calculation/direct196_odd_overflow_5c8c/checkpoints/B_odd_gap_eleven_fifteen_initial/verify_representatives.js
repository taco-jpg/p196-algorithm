function verifyFifteenRepresentatives(run,selected14,forwardKeys) {
 const outputs=[11,11,0,0,0,0,0];let histories=0,points=0,guarded=0,failures=[];
 function decode(c,g){return{overflow:g,low:Math.floor((c%4)/2),high:c%2,delay:Math.floor((c%64)/4)-1,started:c>=64};}
 function encode(s){return(s.started?64:0)+4*(s.delay+1)+2*s.low+s.high;}
 function point(before,x,after,y,g){
  const s=decode(before,g),t=decode(after,g),next={overflow:g,low:Math.floor((x+s.low)/10),high:t.high,delay:g===0?-1:(x+t.high)%10,started:true};
  const transition=Number.isInteger(x)&&0<=x&&x<=18&&(s.started||x>0)&&t.high<=1&&Math.floor((x+t.high)/10)===s.high&&encode(next)===after;
  const emitted=g===0?(x+s.low)%10+(x+t.high)%10:(x+s.low)%10+Math.max(0,s.delay);
  return transition&&emitted===y;
 }
 function history(rec,ins,states,isGuard){histories++;if(ins.length!==7||states.length!==8)throw Error("History length");if(states[0].join(",")!==run.growth.map(g=>g?9:0).join(","))throw Error("Initial equality");if(states[7].join(",")!==rec.codes.join(","))throw Error("Endpoint equality");if(!selected14.has(states[6].slice(0,14).join(",")))throw Error("Cut6 projection");
  for(let i=0;i<7;i++){if(ins[i].length!==15||states[i].length!==15||states[i+1].length!==15)throw Error("Whole15 rows");for(let j=0;j<15;j++){points++;if(!point(states[i][j],ins[i][j],states[i+1][j],j===0?outputs[i]:ins[i][j-1],run.growth[j]))throw Error("Literal transition "+i+","+j);}}
  const code=ins.slice(0,3).reduce((c,x)=>19*c+x[14],1);if(isGuard){guarded++;if(!forwardKeys.has(code)||code!==rec.guardedPrefixCode)throw Error("Guarded prefix witness");}else if(code!==rec.prefixCode)throw Error("Raw prefix witness");
 }
 const keys=new Set();for(const rec of run.records){const key=rec.codes.join(",");if(keys.has(key))throw Error("Duplicate full endpoint");keys.add(key);if(BigInt(rec.rawWeight)<BigInt(rec.guardedWeight)||BigInt(rec.rawWeight)<=0n)throw Error("Weight order");history(rec,rec.rawInputs,rec.rawHistory,false);if(BigInt(rec.guardedWeight)>0n)history(rec,rec.guardedInputs,rec.guardedHistory,true);else if(rec.guardedInputs!==null||rec.guardedHistory!==null)throw Error("Zero guarded witness");}
 return{tail:run.tail,complete_endpoints:run.records.length,representative_histories:histories,guarded_histories:guarded,literal_row_points:points,failures,method:"Direct original Transition/nextState/emit formulas; no stepChoices search"};
}