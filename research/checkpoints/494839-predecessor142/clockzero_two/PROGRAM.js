function clockZeroTwoRowSuffixGraph() {
 const code=(L,H,l,h)=>8*L+4*H+2*l+h,edges=[];
 for(let q=0;q<19;q++)for(let L=0;L<2;L++)for(let l=0;l<2;l++)for(let Hn=0;Hn<2;Hn++)for(let hn=0;hn<2;hn++){
  const H=Math.floor((q+Hn)/10),Ln=Math.floor((q+L)/10),R=(q+L)%10+(q+Hn)%10,h=Math.floor((R+hn)/10),ln=Math.floor((R+l)/10);
  edges.push({q,L,H,l,h,Ln,Hn,ln,hn,R,source:code(L,H,l,h),target:code(Ln,Hn,ln,hn)});
 }
 const endpoints=[];
 for(let s=0;s<2;s++)for(let t=0;t<2;t++){
  const end=code(s,s,t,t),paths=new Map([[end,[]]]),layers=[[end]];let last=[end];
  while(last.length){const next=[];for(let i=0;i<edges.length;i++){const e=edges[i];if(paths.has(e.source)||!last.includes(e.target))continue;paths.set(e.source,[i,...paths.get(e.target)]);next.push(e.source);}if(!next.length)break;layers.push(next.sort((a,b)=>a-b));last=next;}
  const states=[...paths.keys()].sort((a,b)=>a-b);
  for(const [v,p]of paths){let cur=v;for(const ei of p){if(edges[ei].source!==cur)throw Error("path start");cur=edges[ei].target;}if(cur!==end)throw Error("path endpoint");}
  const closed=edges.every(e=>!paths.has(e.target)||paths.has(e.source));if(!closed)throw Error("closure");
  endpoints.push({source_scalar:s,target_scalar:t,endpoint:end,admitted:states,rejected:Array.from({length:16},(_,i)=>i).filter(x=>!paths.has(x)),layers,witnesses:[...paths].sort((a,b)=>a[0]-b[0]).map(([state,path])=>({state,path,cells:path.map(i=>edges[i].q)})),predecessor_closed:closed});
 }
 return{schema:"p196-clock-zero-two-row-suffix-graph-v1",status:"FINITE_RELATION_COMPUTED_ACTUAL_BINDING_PENDING",state_bits:["source_low","source_high","target_low","target_high"],state_code:"8*L+4*H+2*l+h",edges,endpoints,counts:{states:16,cell_assignments:edges.length,endpoints:endpoints.length},transition_model_calls:0,Lean_invocations:0};
}
