function periodicBlockLasso(factory,growth,initialWord,outputs,maxNodes=250000) {
 const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",F=factory(),cache=new Map(),colors=new Map(),stack=[];
 let nodes=0,edgesSeen=0,choices=0;
 function local(ch,r,y){const c=A.indexOf(ch),key=growth[r]+","+c+","+y;
  if(!cache.has(key)){const s={overflow:growth[r],low:Math.floor((c%4)/2),high:c%2,delay:Math.floor(c/4)-1,started:true};
   cache.set(key,F.choices(s,y).map(z=>({ch:A[4*(z.state.delay+1)+2*z.state.low+z.state.high],x:z.x})));}return cache.get(key);}
 function frame(word,phase,incoming){const out=[],seen=new Set(),ns=[],xs=[];
  function visit(r,y){if(r===growth.length){const w=ns.join("");if(!seen.has(w)){seen.add(w);out.push({word:w,phase:(phase+1)%outputs.length,inputs:xs.join("")});}return;}
   for(const z of local(word[r],r,y)){choices++;ns[r]=z.ch;xs[r]=A[z.x];visit(r+1,z.x);}}
  visit(0,outputs[phase]);nodes++;return{word,phase,incoming,edges:out,pos:0};}
 stack.push(frame(initialWord,0,null));colors.set("0|"+initialWord,1);
 while(stack.length&&nodes<=maxNodes){const top=stack[stack.length-1];if(top.pos===top.edges.length){colors.set(top.phase+"|"+top.word,2);stack.pop();continue;}
  const e=top.edges[top.pos++],key=e.phase+"|"+e.word;edgesSeen++;
  if(colors.get(key)===1){const start=stack.findIndex(x=>x.phase===e.phase&&x.word===e.word);
   return{status:"FOUND_PERIODIC_BLOCK_LASSO",initialWord,growth,outputs,nodes,edgesSeen,choices,cycleStart:start,
    states:stack.map(x=>x.word),phases:stack.map(x=>x.phase),inputs:stack.slice(1).map(x=>x.incoming).concat(e.inputs),closing:e.word,closing_phase:e.phase};}
  if(colors.get(key)===2)continue;colors.set(key,1);stack.push(frame(e.word,e.phase,e.inputs));
 }
 return{status:stack.length?"NODE_CAP":"NO_PERIODIC_BLOCK_PATH",initialWord,growth,outputs,nodes,edgesSeen,choices};
}