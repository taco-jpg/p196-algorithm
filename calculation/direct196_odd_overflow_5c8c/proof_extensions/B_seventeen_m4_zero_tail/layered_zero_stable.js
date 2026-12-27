function layeredZeroLasso(factory, growth, initialWord, maxNodesPerRow=500000) {
 const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",F=factory();
 let stream={prefix:[],cycle:[0]};const rows=[];
 function decode(g,c){return{overflow:g,low:Math.floor((c%4)/2),high:c%2,delay:Math.floor(c/4)-1,started:true};}
 function code(s){return 4*(s.delay+1)+2*s.low+s.high;}
 for(let row=0;row<growth.length;row++) {
  const prefix=stream.prefix,cycle=stream.cycle,all=prefix.concat(cycle),P=prefix.length,N=all.length,colors=new Map(),stack=[];
  let nodes=0,edges=0,found=null;const initial=A.indexOf(initialWord[row]);
  function frame(phase,c,input){const es=F.choices(decode(growth[row],c),all[phase]).map(z=>({phase:phase+1<N?phase+1:P,c:code(z.state),input:z.x}));es.sort((a,b)=>(Number(b.c===c)-Number(a.c===c)) || (Number(b.input===9)-Number(a.input===9)));return{phase,c,input,edges:es,pos:0};}
  const first=frame(0,initial,null);stack.push(first);colors.set("0|"+initial,1);nodes++;
  while(stack.length&&nodes<=maxNodesPerRow) {
   const f=stack[stack.length-1];
   if(f.pos===f.edges.length){colors.set(f.phase+"|"+f.c,2);stack.pop();continue;}
   const e=f.edges[f.pos++],key=e.phase+"|"+e.c;edges++;
   if(colors.get(key)===1){const start=stack.findIndex(z=>z.phase===e.phase&&z.c===e.c);
    found={cycleStart:start,phases:stack.map(z=>z.phase),states:stack.map(z=>z.c),inputs:stack.slice(1).map(z=>z.input).concat(e.input),closing_state:e.c,closing_phase:e.phase};break;}
   if(colors.get(key)===2)continue;
   colors.set(key,1);stack.push(frame(e.phase,e.c,e.input));nodes++;
  }
  if(!found)return{status:stack.length?"ROW_NODE_CAP":"ROW_HAS_NO_INFINITE_PATH",row,nodes,edges,rows,input_stream:stream,initialWord};
  stream={prefix:found.inputs.slice(0,found.cycleStart),cycle:found.inputs.slice(found.cycleStart)};
  rows.push({row,growth:growth[row],initial_code:initial,input_prefix_length:P,input_period:cycle.length,nodes,edges,...found,output_stream:stream});
 }
 return{status:"FOUND_LAYERED_ZERO_LASSO",initialWord,rows,final_stream:stream};
}