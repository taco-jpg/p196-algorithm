function predLayer(target){
 const edges=[];
 for(let t=0;t<12;t++){
  const es=[],clock=t%2===0?1:0,advance=t%4===0?1:0;
  for(const q of target[t])for(let x=0;x<=18;x++)for(let a=0;a<=1;a++){
   const [ql,qh,qd]=q,b=Math.floor((x+qh)/10),u=(x+a)%10,v=(x+qh)%10;
   if(Math.floor((x+a)/10)!==ql)continue;
   for(let A=0;A<=9;A++)for(let y=0;y<=18;y++){
    if(clock===0&&A!==0)continue;
    if(u+(clock===0?v:advance===1?0:A)!==(advance===1?A:y))continue;
    if(advance===1?v+qd!==y:clock===0?qd!==0:qd!==v)continue;
    es.push({x,y,p:[a,b,A],q});
   }
  }edges.push(es);
 }
 const allowed=Array.from({length:12},()=>new Set(Array.from({length:19},(_,i)=>i)));
 let changed=true;while(changed){changed=false;for(let t=0;t<12;t++){
  const good=new Set(edges[t].filter(e=>allowed[t].has(e.x)&&allowed[(t+1)%12].has(e.y)).map(e=>e.x));
  for(const x of allowed[t])if(!good.has(x)){allowed[t].delete(x);changed=true;}
  const back=new Set(edges[(t+11)%12].filter(e=>allowed[(t+11)%12].has(e.x)&&allowed[t].has(e.y)).map(e=>e.y));
  for(const x of allowed[t])if(!back.has(x)){allowed[t].delete(x);changed=true;}
 }}
 const reduced=edges.map((es,t)=>es.filter(e=>allowed[t].has(e.x)&&allowed[(t+1)%12].has(e.y)));
 const pred=reduced.map(es=>[...new Set(es.map(e=>JSON.stringify(e.p)))].map(s=>JSON.parse(s)));
 const qUsed=reduced.map(es=>[...new Set(es.map(e=>JSON.stringify(e.q)))].map(s=>JSON.parse(s)));
 return{edges:reduced,allowed:allowed.map(s=>[...s]),pred,qUsed};
}
