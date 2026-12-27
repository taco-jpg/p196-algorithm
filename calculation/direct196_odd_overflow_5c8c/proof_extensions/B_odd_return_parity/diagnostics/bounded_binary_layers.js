function boundedBinaryLayers(initial, maxDepth, caps={states:10000,arcs:100000,candidatePairs:10000000}) {
 const growth=[0,0,0,1,1],alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const stats={rowCalls:0,candidatePairs:0,productCalls:0};
 const key=ss=>ss.map((s,r)=>{if(s[0]!==growth[r]||s[4]!==true||s[1]>1||s[2]>1)throw Error("state invariant");let c=4*(s[3]+1)+2*s[1]+s[2];if(c<0||c>63)throw Error("codec");return alphabet[c];}).join("");
 const rowCache=new Map();
 function choices(s,y){const k=JSON.stringify([s,y]);if(rowCache.has(k))return rowCache.get(k);stats.rowCalls++;const a=[];
  for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){
   if(++stats.candidatePairs>caps.candidatePairs)throw Error("candidate-pair cap");
   const t=[s[0],Math.floor((x+s[1])/10),b,s[0]===0?-1:(x+b)%10,true];
   const transition=(s[4]||x>0)&&Math.floor((x+b)/10)===s[2];
   const emitted=s[0]===0?(x+s[1])%10+(x+b)%10:(x+s[1])%10+Math.max(0,s[3]);
   if(transition&&emitted===y)a.push([x,t]);
  }rowCache.set(k,a);return a;
 }
 function product(ss,y){stats.productCalls++;if(ss.length===0)return[[[],[]]];const out=[];
  for(const[x,t]of choices(ss[0],y))for(const[xs,ts]of product(ss.slice(1),x)){
   out.push([[x,...xs],[t,...ts]]);if(out.length>caps.arcs)throw Error("local arc cap");
  }return out;
 }
 let level=initial.map((state,j)=>({key:key(state),state,roots:[j]}));const levels=[level],arcs=[];
 for(let depth=0;depth<maxDepth;depth++){
  const next=new Map(),edge=[];
  for(const s of level)for(const y of [0,11])for(const z of product(s.state,y)){
   const k=key(z[1]);if(!next.has(k))next.set(k,{key:k,state:z[1],roots:[]});const n=next.get(k);
   for(const r of s.roots)if(!n.roots.includes(r))n.roots.push(r);
   edge.push({from:s.key,output:y,inputs:z[0],to:k});
   if(next.size>caps.states||edge.length>caps.arcs)throw Error("frontier cap");
  }
  level=[...next.values()];levels.push(level);arcs.push(edge);
 }
 return {caps,stats,levels,arcs,complete:true};
}
