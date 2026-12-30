function diagnoseEighthSCC(S) {
 const nodes=S.nodes,N=nodes.length,seen=new Uint8Array(N),order=[],rev=Array.from({length:N},()=>[]);
 for(let i=0;i<N;i++)if(!nodes[i].closed)for(const j of nodes[i].edges||[])if(!nodes[j].closed)rev[j].push(i);
 for(let s=0;s<N;s++){if(nodes[s].closed||seen[s])continue;seen[s]=1;const st=[[s,0]];
  while(st.length){const f=st[st.length-1],edges=nodes[f[0]].edges||[];if(f[1]<edges.length){const j=edges[f[1]++];if(!nodes[j].closed&&!seen[j]){seen[j]=1;st.push([j,0]);}}else{order.push(f[0]);st.pop();}}}
 const ids=new Int32Array(N).fill(-1),groups=[];
 for(let p=order.length-1;p>=0;p--){const s=order[p];if(ids[s]>=0)continue;const id=groups.length,g=[],st=[s];ids[s]=id;while(st.length){const i=st.pop();g.push(i);for(const j of rev[i])if(ids[j]<0){ids[j]=id;st.push(j);}}groups.push(g);}
 const cycles=[];for(let id=0;id<groups.length;id++){const g=groups[id],cycle=g.length>1||((nodes[g[0]].edges||[]).includes(g[0]));if(cycle){const outgoing=[...new Set(g.flatMap(i=>(nodes[i].edges||[]).filter(j=>!nodes[j].closed&&ids[j]!==id)))],unexpanded=g.filter(i=>nodes[i].edges===null);cycles.push({id,members:g,words:g.map(i=>nodes[i].word),outgoing,unexpanded,closed_predecessor_component:outgoing.length===0&&unexpanded.length===0});}}
 return{schema:"p196.constrained-eighth-existing-graph-scc.v1",version:S.version,inverse_calls:S.inverse_calls,nodes:N,open_components:groups.length,cycles,root_components:S.roots.map(r=>({word:r.word,closed:nodes[r.id].closed,component:ids[r.id]})),new_inverse_calls:0,qualification:"Existing-graph diagnostic only. A cycle would require actual-time induction plus all boundary and outgoing-edge conditions before it could become an exclusion theorem."};
}