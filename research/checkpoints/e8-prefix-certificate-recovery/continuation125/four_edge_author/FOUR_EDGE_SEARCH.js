// New four-edge finite witness construction only. No network, original artifact, compiler, or hosted execution.
const buildFourEdgeGraph = function(){
 const N=1216,M=76;
 const decode3=u=>({a:Math.floor(u/64),l3:Math.floor(u/32)%2,h3:Math.floor(u/16)%2,l4:Math.floor(u/8)%2,h4:Math.floor(u/4)%2,l5:Math.floor(u/2)%2,h5:u%2});
 const encode3=s=>64*s.a+32*s.l3+16*s.h3+8*s.l4+4*s.h4+2*s.l5+s.h5;
 const e3=Array.from({length:19},()=>Array.from({length:9},()=>[]));
 let count3=0;
 for(let u=0;u<N;u++){
  const a=decode3(u),A4=(a.a+a.l3)%10+(a.a+a.h3)%10;
  for(let b=0;b<=18;b++)for(let h3=0;h3<=1;h3++){
   if(a.h3!==Math.floor((b+h3)/10))continue;
   const l3=Math.floor((a.a+a.l3)/10),l4=Math.floor((A4+a.l4)/10),B4=(b+l3)%10+(b+h3)%10;
   for(let h4=0;h4<=1;h4++){
    if(a.h4!==Math.floor((A4+h4)/10))continue;
    const A5=(B4+l4)%10+(A4+h4)%10,l5=Math.floor((A5+a.l5)/10);
    for(let h5=0;h5<=1;h5++){
     if(a.h5!==Math.floor((A5+h5)/10))continue;
     const A6=(A5+a.l5)%10+(A5+h5)%10,d=A6%9;
     const v=encode3({a:b,l3,h3,l4,h4,l5,h5});e3[a.a][d].push([u,v]);count3++;
    }
   }
  }
 }
 const e2=[];
 for(let u=0;u<M;u++){
  const a=Math.floor(u/4),l=Math.floor(u/2)%2,h=u%2,ln=Math.floor((a+l)/10);
  for(let b=0;b<=18;b++)for(let hn=0;hn<=1;hn++){
   if(h!==Math.floor((a+hn)/10))continue;
   const v=4*b+2*ln+hn,output=(b+ln)%10+(a+hn)%10;
   e2.push([u,v,output]);
  }
 }
 const edgeByD=Array.from({length:9},()=>[]);
 for(const[x,y,a]of e2)for(let d=0;d<9;d++)for(const[u,v]of e3[a][d])edgeByD[d].push([x*N+u,y*N+v]);
 return {state_count:M*N,phase2_scan_edges:e2.length,three_edge_transitions_used_only_for_composition:count3,edgeByD};
};

const findCycles = function(g){
 const N=g.state_count,result=[];
 for(const d of[1,3,4]){
  const adj=Array.from({length:2*N},()=>[]);
  for(let parity=0;parity<2;parity++)for(const[u,v]of g.edgeByD[parity===0?d:9-d])adj[2*u+parity].push(2*v+1-parity);
  const color=new Uint8Array(2*N),position=new Int32Array(2*N);position.fill(-1);
  let cycle=null;
  for(let start=0;start<2*N&&!cycle;start++){
   if(color[start])continue;
   const nodes=[start],next=[0];color[start]=1;position[start]=0;
   while(nodes.length&&!cycle){
    const top=nodes.length-1,u=nodes[top];
    if(next[top]>=adj[u].length){color[u]=2;position[u]=-1;nodes.pop();next.pop();continue;}
    const v=adj[u][next[top]++];
    if(color[v]===0){color[v]=1;position[v]=nodes.length;nodes.push(v);next.push(0);}
    else if(color[v]===1)cycle=nodes.slice(position[v]);
   }
  }
  if(!cycle)throw Error("No witness found for "+d);
  if(cycle[0]%2===1)cycle=[...cycle.slice(1),cycle[0]];
  const states=cycle.map(u=>Math.floor(u/2));
  result.push({d,states,period:states.length});
  result.push({d:9-d,states:[...states.slice(1),states[0]],period:states.length});
 }
 return result.sort((a,b)=>a.d-b.d);
};

const graph = buildFourEdgeGraph();
const witnesses = findCycles(graph);
console.log(JSON.stringify({state_count:graph.state_count,witnesses},null,2));
