function suffixFrontiers(initial,outputs){
 const key=s=>s.join(","),frontiers=[initial],layers=[];
 let cur=new Map(initial.map(s=>[key(s),s]));
 for(const out of outputs){
  const nx=new Map(),edges=[];
  for(const s of cur.values())for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
   if(s[2]!==Math.floor((x+a)/10))continue;
   const R=(x+s[1])%10+(s[0]+s[2])%10;
   if(s[4]!==Math.floor((R+b)/10))continue;
   const P=(R+s[3])%10+(R+b)%10;
   if(s[6]!==Math.floor((P+c)/10))continue;
   if((P+s[5])%10+(P+c)%10!==out)continue;
   const ns=[x,Math.floor((x+s[1])/10),a,Math.floor((R+s[3])/10),b,Math.floor((P+s[5])/10),c];
   nx.set(key(ns),ns);edges.push({state:s,input:[x,a,b,c],rowR:R,rowP:P,next:ns});
  }
  layers.push({output:out,edges});cur=nx;frontiers.push(Array.from(cur.values()));
 }
 return {outputs,frontiers,layers,counts:frontiers.map(x=>x.length),solutions:cur.size};
}
