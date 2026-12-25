function searchLongControl(g,j=17){
 const mod=n=>(n%99+99)%99, key=(s,r)=>s.join(",")+"|"+r;
 let cur=new Map(),counts=[];
 for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  const p=[11,5+9*a,2+9*b,14,9],r=mod(p.reduce((t,x,i)=>t+(i%2?10*x:x),0));
  cur.set(key(g.start,r),{state:g.start,residue:r,path:p,initial:[a,b]});
 }
 counts.push({column:4,states:cur.size});
 for(let i=5;i<j;i++){
  const nx=new Map();
  for(const v of cur.values()){const id=g.states.findIndex(s=>s.join(",")===v.state.join(","));
   for(const e of g.edges)if(e.from===id){const s=g.states[e.to],r=mod(v.residue+(i%2?10:1)*e.coefficient[0]);
    const k=key(s,r);if(!nx.has(k))nx.set(k,{state:s,residue:r,path:v.path.concat(e.coefficient[0]),initial:v.initial});}
  }cur=nx;counts.push({column:i,states:cur.size});
 }
 {const nx=new Map();for(const v of cur.values()){
  const id=g.states.findIndex(s=>s.join(",")===v.state.join(","));
  for(const e of g.marker)if(e.from===id){const s=e.next,r=mod(v.residue+(j%2?10:1)*e.coefficient[0]),k=key(s,r);
   if(!nx.has(k))nx.set(k,{state:s,residue:r,path:v.path.concat(e.coefficient[0]),initial:v.initial,marker:{column:j,from:id,coefficient:e.coefficient}});}
 }cur=nx;counts.push({column:j,states:cur.size});}
 const markerFrontier=cur.size,h=j+6;
 for(let i=j+1;i<=h;i++){
  const nx=new Map(),central=i===h;
  for(const v of cur.values()){const s=v.state;
   for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
    if(s[2]!==Math.floor((x+a)/10))continue;
    const R=(x+s[1])%10+(s[0]+s[2])%10;
    if(s[4]!==Math.floor((R+b)/10))continue;
    const P=(R+s[3])%10+(R+b)%10;
    if(s[6]!==Math.floor((P+c)/10))continue;
    const ns=[x,Math.floor((x+s[1])/10),a,Math.floor((R+s[3])/10),b,Math.floor((P+s[5])/10),c];
    if(central&&(x%2||ns[1]!==Math.floor((x+ns[2])/10)||ns[3]!==ns[4]||ns[5]!==ns[6]))continue;
    const r=mod(v.residue+(i%2?10:1)*(central?x/2:x)),k=key(ns,r);
    if(!nx.has(k))nx.set(k,{state:ns,residue:r,path:v.path.concat(x),initial:v.initial,marker:v.marker});
   }
  }cur=nx;counts.push({column:i,states:cur.size,central});
 }
 return {j,sourceWidth:2*h+1,followingWidth:2*h+2,counts,markerFrontier,finalStates:cur.size,result:Array.from(cur.values()).find(v=>v.residue%11===0&&v.residue%3!==0)||null};
}
