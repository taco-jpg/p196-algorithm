function buildT240ThirdProjection() {
 const scalar=[8,16,14,10,2,4];
 const domains=[[4,8,13,17],[12,16],[5,14],[10,12,15],[2,6,11],[4,8],[8,17],[12,16],[5,14],[10],[2],[2,4,6,8]];
 const nodes=[],index=new Map();
 for(let p=0;p<12;p++) for(const x of domains[p]) for(let z=0;z<19;z++){
  index.set(`${p}:${z}:${x}`,nodes.length);nodes.push({p,z,x});
 }
 const edges=nodes.map(()=>[]);
 const witnesses={};
 for(let id=0;id<nodes.length;id++){
  const {p,z,x}=nodes[id], s=scalar[p%6],c=Math.floor(s/10),np=(p+1)%12;
  for(let b=0;b<2;b++){
   const a=Math.floor((z+b)/10),h=Math.floor((x+c)/10),l=Math.floor((x+a)/10);
   const dx=(x+a)%10,ex=(x+c)%10,dz=(z+b)%10,ez=(z+h)%10,ds=(s+l)%10;
   const add=(zz,xx,v,d)=>{
    const j=index.get(`${np}:${zz}:${xx}`);
    if(j!==undefined){edges[id].push(j);(witnesses[`${id}:${j}`]??=[]).push({b,v,d});}
   };
   if(p%2===1){ if(l===c)add(dz+ez,dx+ex,null,null); }
   else if(p%4===0){add(dx+ez,ds+ex,null,null);}
   else if(ds+ex===scalar[np%6]){
    const k=Math.floor((z+h)/10);
    for(let v=0;v<19;v++) for(let d=0;d<2;d++)if(b===Math.floor((v+d)/10)) add(dz+(v+k)%10,dx+ez,v,d);
   }
  }
  edges[id]=[...new Set(edges[id])].sort((a,b)=>a-b);
 }
 let next=0;const ix=nodes.map(()=>-1),low=nodes.map(()=>0),on=nodes.map(()=>false),stack=[],scc=[];
 function visit(v){ix[v]=low[v]=next++;stack.push(v);on[v]=true;
  for(const w of edges[v])if(ix[w]<0){visit(w);low[v]=Math.min(low[v],low[w]);}else if(on[w])low[v]=Math.min(low[v],ix[w]);
  if(low[v]===ix[v]){const cs=[];let w;do{w=stack.pop();on[w]=false;cs.push(w);}while(w!==v);scc.push(cs);}
 }
 for(let i=0;i<nodes.length;i++)if(ix[i]<0)visit(i);
 const cyclic=scc.filter(c=>c.length>1 || edges[c[0]].includes(c[0]));
 const cycset=new Set(cyclic.flat());
 const cyclicDomains=Array.from({length:12},(_,p)=>({
  p,x:[...new Set([...cycset].filter(i=>nodes[i].p===p).map(i=>nodes[i].x))].sort((a,b)=>a-b),
  z:[...new Set([...cycset].filter(i=>nodes[i].p===p).map(i=>nodes[i].z))].sort((a,b)=>a-b),
  pairs:[...cycset].filter(i=>nodes[i].p===p).map(i=>[nodes[i].z,nodes[i].x]).sort((a,b)=>a[0]-b[0]||a[1]-b[1])
 }));
 const relaxed=[4,12,5,10,2,4,8,12,5,10,2,2];
 let starts=nodes.map((n,i)=>i).filter(i=>nodes[i].p===0&&nodes[i].x===relaxed[0]);
 const restrictedPaths=[];
 for(const start of starts){
  let curr=new Map([[start,[start]]]);
  for(let step=0;step<12;step++){
   const nc=new Map();
   for(const [v,path]of curr)for(const w of edges[v])if(nodes[w].x===relaxed[(step+1)%12]&&!nc.has(w))nc.set(w,[...path,w]);
   curr=nc;
  }
  if(curr.has(start))restrictedPaths.push(curr.get(start));
 }
 return{scope:"COMPUTED_ONLY necessary next-inner-column relaxation; no physical witness or Lean proof",scalar,domains,nodes,edges,witnesses,cyclic,cyclicDomains,relaxed,relaxedClosedPaths:restrictedPaths};
}
module.exports = { buildT240ThirdProjection };
if (require.main === module) console.log(JSON.stringify(buildT240ThirdProjection(), null, 2));
