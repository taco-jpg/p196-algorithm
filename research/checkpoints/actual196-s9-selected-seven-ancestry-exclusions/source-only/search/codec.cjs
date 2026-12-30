module.exports = (function(){
 const code=w=>w.reduce((n,d)=>19*n+d,1);
 function word(n){if(!Number.isSafeInteger(n)||n<0)throw Error("bad word code");const w=Array(7);for(let i=6;i>=0;i--){w[i]=n%19;n=Math.floor(n/19);}if(n!==1)throw Error("wrong seven-word prefix");return w;}
 function pack(state,chunkSize=16000){
  if(JSON.stringify(state.queue)!==JSON.stringify(state.nodes.map(n=>n.key)))throw Error("queue is not node order");
  const index=new Map(state.nodes.map((n,i)=>[n.key,i]));
  const rows=state.nodes.map(n=>{
   const f=n.status==="PENDING"?0:n.status==="SYMMETRIC_BOUNDARY_BLOCKED"?1:n.status==="EXPANDED"?2:n.status==="CLOSED"?3+n.rank:-1;
   if(f<0)throw Error("unknown node status");
   const r=[code(n.word),f];
   if(f>=2){if(!n.inverse)throw Error("expanded node without inverse");for(const mode of ["nongrowing","growing"])r.push(n.inverse[mode].map(w=>{const i=index.get(w.join(","));if(i===undefined)throw Error("missing child");return i;}));}
   return r;
  });
  const {nodes,queue,...metadata}=state,chunks=[];for(let i=0;i<rows.length;i+=chunkSize)chunks.push(rows.slice(i,i+chunkSize));
  return{manifest:{schema:"root95-s9-seven-lossless-code-index-v1",node_count:rows.length,queue_is_node_order:true,metadata,chunk_lengths:chunks.map(r=>r.length)},chunks};
 }
 function unpack(manifest,chunks){
  if(manifest.schema!=="root95-s9-seven-lossless-code-index-v1"||manifest.queue_is_node_order!==true)throw Error("bad manifest");
  if(JSON.stringify(chunks.map(c=>c.length))!==JSON.stringify(manifest.chunk_lengths))throw Error("chunk length mismatch");
  const rows=chunks.flat();if(rows.length!==manifest.node_count)throw Error("node count mismatch");
  const nodes=rows.map(r=>{const w=word(r[0]),f=r[1];if(!Number.isInteger(f)||f<0||(f<2?r.length!==2:r.length!==4))throw Error("bad node");return{key:w.join(","),word:w,status:f===0?"PENDING":f===1?"SYMMETRIC_BOUNDARY_BLOCKED":f===2?"EXPANDED":"CLOSED",parents:[]};});
  if(new Set(nodes.map(n=>n.key)).size!==nodes.length)throw Error("duplicate node");
  function child(i){if(!Number.isInteger(i)||i<0||i>=nodes.length)throw Error("bad child index");return nodes[i];}
  rows.forEach((r,i)=>{if(r[1]<2)return;const n=nodes[i],ng=r[2].map(j=>child(j).word),g=r[3].map(j=>child(j).word);n.inverse={nongrowing:ng,growing:g,all:ng.concat(g)};n.children=[...new Set(n.inverse.all.map(w=>w.join(",")))];for(const j of [...new Set([...r[2],...r[3]])])child(j).parents.push(n.key);if(r[1]>=3)n.rank=r[1]-3;});
  const state={...manifest.metadata,nodes,queue:nodes.map(n=>n.key)};
  if(!Number.isInteger(state.cursor)||state.cursor<0||state.cursor>nodes.length)throw Error("bad cursor");
  return state;
 }
 return{pack,unpack};
})();
