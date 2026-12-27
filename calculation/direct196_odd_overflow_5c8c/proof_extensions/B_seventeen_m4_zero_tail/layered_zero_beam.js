function layeredZeroBeam(factory,growth,initialWord,options={}) {
 const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",F=factory();
 const width=options.width||64,trials=options.trials||8,maxNodes=options.maxNodes||50000,maxLength=options.maxLength||512;
 const decode=(g,c)=>({overflow:g,low:Math.floor((c%4)/2),high:c%2,delay:Math.floor(c/4)-1,started:true});
 const code=s=>4*(s.delay+1)+2*s.low+s.high;
 let beam=[{stream:{prefix:[],cycle:[0]},rows:[]}];const summary=[];
 function one(row,initial,stream,salt) {
  const all=stream.prefix.concat(stream.cycle),P=stream.prefix.length,N=all.length,colors=new Map(),stack=[];let nodes=0;
  function frame(phase,c,incoming) {
   const es=F.choices(decode(growth[row],c),all[phase]).map(z=>({phase:phase+1<N?phase+1:P,c:code(z.state),input:z.x}));
   function priority(z){if(salt===0)return (z.c===c?0:1000)+(z.input===9?0:100)+z.c;
    return ((Math.imul(z.c+1,1103515245)^Math.imul(phase+1,12345)^Math.imul(z.input+salt,2654435761))>>>0);}
   es.sort((a,b)=>priority(a)-priority(b));return {phase,c,incoming,edges:es,pos:0};
  }
  colors.set("0|"+initial,1);stack.push(frame(0,initial,null));nodes++;
  while(stack.length&&nodes<=maxNodes){
   const f=stack[stack.length-1];
   if(f.pos>=f.edges.length){colors.set(f.phase+"|"+f.c,2);stack.pop();continue;}
   const e=f.edges[f.pos++],key=e.phase+"|"+e.c;
   if(colors.get(key)===1){const start=stack.findIndex(z=>z.phase===e.phase&&z.c===e.c),inputs=stack.slice(1).map(z=>z.incoming).concat(e.input);
    if(inputs.length>maxLength)return null;
    return{row,growth:growth[row],initial_code:initial,cycleStart:start,states:stack.map(z=>z.c),phases:stack.map(z=>z.phase),inputs,
     closing_state:e.c,closing_phase:e.phase,salt,nodes,stream:{prefix:inputs.slice(0,start),cycle:inputs.slice(start)}};
   }
   if(colors.get(key)===2)continue;
   colors.set(key,1);stack.push(frame(e.phase,e.c,e.input));nodes++;
  }
  return null;
 }
 for(let row=0;row<growth.length;row++){
  const next=[],seen=new Set();let attempts=0;
  for(const candidate of beam)for(let salt=0;salt<trials;salt++){
   attempts++;const r=one(row,A.indexOf(initialWord[row]),candidate.stream,salt);if(!r)continue;
   const key=r.stream.prefix.join(",")+"|"+r.stream.cycle.join(",");
   if(seen.has(key))continue;seen.add(key);
   next.push({stream:r.stream,rows:candidate.rows.concat(r)});
  }
  next.sort((a,b)=>(a.stream.prefix.length+a.stream.cycle.length)-(b.stream.prefix.length+b.stream.cycle.length));
  summary.push({row,input_candidates:beam.length,attempts,distinct_lassos:next.length,best_length:next.length?next[0].stream.prefix.length+next[0].stream.cycle.length:null});
  if(!next.length)return {status:"BEAM_EXHAUSTED_NOT_AN_EXCLUSION",initialWord,summary,failedRow:row,retained_previous:beam};
  if(next.length<=width)beam=next;
  else {const take=Math.floor(width*3/4),selected=next.slice(0,take);const stride=(next.length-take)/(width-take);for(let k=0;k<width-take;k++)selected.push(next[take+Math.floor(k*stride)]);beam=selected;}
 }
 return{status:"FOUND_LAYERED_ZERO_LASSO",initialWord,summary,candidates:beam};
}