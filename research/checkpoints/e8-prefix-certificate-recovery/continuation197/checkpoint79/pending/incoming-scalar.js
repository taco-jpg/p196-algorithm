function analyzeRingIncoming(){
 const ports=[[1,0,5],[0,0,0],[1,1,5],[0,1,0],[1,0,6],[1,1,0],[0,0,8],[1,1,0],[0,0,2],[1,0,0],[0,1,2],[0,0,0]],edges=[];
 for(let t=0;t<12;t++){
  const [ql,qh,qd]=ports[t],e=[];
  for(let x=0;x<=18;x++)for(let a=0;a<=1;a++){
   const b=Math.floor((x+qh)/10),u=(x+a)%10,v=(x+qh)%10;
   if(Math.floor((x+a)/10)!==ql)continue;
   for(let A=0;A<=9;A++)for(let y=0;y<=18;y++){
    const clock=t%2===0?1:0,advance=t%4===0?1:0;
    if(clock===0&&A!==0)continue;
    if(u+(clock===0?v:advance===1?0:A)!==(advance===1?A:y))continue;
    if(advance===1?v+qd!==y:clock===0?qd!==0:qd!==v)continue;
    e.push({x,y,p:[a,b,A]});
   }
  }
  edges.push(e);
 }
 const reachable=(start,n)=>{let s=new Set([start]);for(let t=0;t<n;t++)s=new Set(edges[t%12].filter(e=>s.has(e.x)).map(e=>e.y));return s;};
 const transitions=[];for(let x=0;x<=18;x++)transitions.push([...reachable(x,12)]);
 const cycle=Array.from({length:19},(_,i)=>i).filter(x=>reachable(x,240).has(x));
 const allowed=Array.from({length:12},()=>new Set(Array.from({length:19},(_,i)=>i)));
 let changed=true;
 while(changed){changed=false;for(let t=0;t<12;t++){
  const good=new Set(edges[t].filter(e=>allowed[t].has(e.x)&&allowed[(t+1)%12].has(e.y)).map(e=>e.x));
  for(const x of allowed[t])if(!good.has(x)){allowed[t].delete(x);changed=true;}
  const back=new Set(edges[(t+11)%12].filter(e=>allowed[(t+11)%12].has(e.x)&&allowed[t].has(e.y)).map(e=>e.y));
  for(const x of allowed[t])if(!back.has(x)){allowed[t].delete(x);changed=true;}
 }}
 const reduced=edges.map((es,t)=>es.filter(e=>allowed[t].has(e.x)&&allowed[(t+1)%12].has(e.y)));
 return {schema:"root197-ring-incoming-period12-scalar-evidence-v1",status:"COMPUTATIONAL_ONLY_PENDING_LEAN",target_ports:ports,edges,period12_transitions:transitions,closed240_start_values:cycle,pruned_phase_values:allowed.map(s=>[...s]),pruned_edges:reduced,native_calls:0,scope:"Original Step scalar equations only. No physical donor cap or complete compact certificate."};
}
