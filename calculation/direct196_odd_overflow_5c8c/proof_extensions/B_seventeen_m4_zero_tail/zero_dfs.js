function resumeZeroProductDFS(factory, growth, seeds, saved=null, options={}) {
 const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",F=factory(),cache=new Map();
 const Q=saved||{schema:"p196.zero-product-dfs.v1",status:"RUNNING",nextRoot:0,rootIndex:null,colors:{},stack:[],nodes:0,edges:0,choices:0};
 const maxNewNodes=options.maxNewNodes||5000,maxTotalNodes=options.maxTotalNodes||100000,maxNodeEdges=options.maxNodeEdges||20000;
 let newNodes=0;const startedNodes=Q.nodes;
 function local(ch,r,y) {
  const c=A.indexOf(ch),key=growth[r]+","+c+","+y;
  if(!cache.has(key)){const s={overflow:growth[r],low:Math.floor((c%4)/2),high:c%2,delay:Math.floor(c/4)-1,started:true};
   cache.set(key,F.choices(s,y).map(z=>({ch:A[4*(z.state.delay+1)+2*z.state.low+z.state.high],x:z.x})));
  }
  return cache.get(key);
 }
 function edges(word) {
  const seen=new Set(),out=[],ns=[],xs=[];
  function visit(r,y) {
   if(r===growth.length){const w=ns.join("");if(!seen.has(w)){if(out.length>=maxNodeEdges)throw Error("NODE_EDGE_CAP");seen.add(w);out.push({word:w,inputs:xs.join("")});}return;}
   for(const z of local(word[r],r,y)){Q.choices++;ns[r]=z.ch;xs[r]=A[z.x];visit(r+1,z.x);}
  }
  visit(0,0);return out;
 }
 function push(word,incoming) {
  const e=edges(word);Q.colors[word]=1;Q.nodes++;newNodes++;
  Q.stack.push({word,edges:e,pos:0,incoming});Q.edges+=e.length;
 }
 try {
  while(newNodes<maxNewNodes&&Q.nodes<maxTotalNodes) {
   if(Q.stack.length===0){
    while(Q.nextRoot<seeds.length&&Q.colors[seeds[Q.nextRoot]]===2)Q.nextRoot++;
    if(Q.nextRoot===seeds.length){Q.status="COMPLETE_NO_REACHABLE_ZERO_CYCLE";return Q;}
    Q.rootIndex=Q.nextRoot++;push(seeds[Q.rootIndex],null);continue;
   }
   const top=Q.stack[Q.stack.length-1];
   if(top.pos>=top.edges.length){Q.colors[top.word]=2;Q.stack.pop();continue;}
   const e=top.edges[top.pos++];
   if(Q.colors[e.word]===1){
    const start=Q.stack.findIndex(x=>x.word===e.word);
    if(start<0)throw Error("GRAY_NOT_ON_STACK");
    Q.found={rootIndex:Q.rootIndex,root:Q.stack[0].word,cycleStart:start,
     vertices:Q.stack.map(x=>x.word),inputs:Q.stack.slice(1).map(x=>x.incoming).concat(e.inputs),closing:e.word};
    Q.status="FOUND_REACHABLE_ZERO_CYCLE";return Q;
   }
   if(Q.colors[e.word]===2)continue;
   push(e.word,e.inputs);
  }
  Q.status=Q.nodes>=maxTotalNodes?"TOTAL_NODE_CAP":"YIELDED_NODE_BUDGET";
 }catch(e){if(e.message!=="NODE_EDGE_CAP")throw e;Q.status="NODE_EDGE_CAP";Q.error=e.message;}
 Q.lastBatch={nodes:Q.nodes-startedNodes,cache_entries:cache.size};return Q;
}