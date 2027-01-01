// Exact regression and head-relation verifier; no finite-seed existence claim.
function rootedFluxCheck(){
 const mod=(x,m)=>((x%m)+m)%m,eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const raw=n=>{const d=String(n).split("").reverse().map(Number);return d.map((x,i)=>x+d[d.length-1-i])};
 const reverse=n=>BigInt(String(n).split("").reverse().join(""));
 const normalize=q=>{const c=[0],d=[];for(const x of q){const y=x+c.at(-1);d.push(y%10);c.push(Math.floor(y/10))}const g=c.at(-1);if(g)d.push(g);return {c,d,g,r:d.map((x,i)=>x+d[d.length-1-i])}};
 function macro(s,h){
  const M=2**h,K=s.length,L=K+1,first=normalize(s);if(first.g!==1)return null;
  const H=first.c.concat(0).map(x=>M*x);let r=first.r,safe=!eq(first.d,first.d.slice().reverse()),opp=0;
  for(let t=0;t<h;t++){const f=normalize(r);if(f.g!==0)return null;
   for(let i=0;i<L;i++)if(r[i]===9&&f.c[i]!==f.c[L-1-i])opp++;
   for(let j=0;j<=L;j++)H[j]+=2**(h-1-t)*f.c[j];
   safe&&=!eq(f.d,f.d.slice().reverse());r=f.r}
  return {r,H,safe,opp};
 }
 function decode(r,h,left,residues){
  const M=2**h,L=r.length,m=Math.floor(L/2),A=[0],B=[0],p=[];
  if(left.length!==m||residues.length!==m)return null;
  for(let i=0;i<m;i++){const a=left[i],prev=p.at(-1)??0;
   if(a<0||a>=2*M)return null;
   const b=mod(r[i]-A[i]+10*(a+B[i])-M*(residues[i]+prev),3*M);
   if(b>=2*M)return null;
   const x=(r[i]-A[i]-b+10*(a+B[i]))/M-prev;
   if(!Number.isInteger(x)||x<0||x>18||mod(x,3)!==residues[i])return null;
   A.push(a);B.push(b);p.push(x)}
  if(p[0]<=0||B[1]<M)return null;
  if(L%2===0&&(A[m]!==B[m]||p[m-1]%2))return null;
  if(L%2===1&&r[m]!==2*M*p[m-1]+2*A[m]-20*B[m])return null;
  const s=p.concat((L%2===0?p.slice(0,-1):p.slice()).reverse()),H=Array(L+1).fill(0);
  for(let j=0;j<=m;j++){H[j]=A[j];H[L-j]=B[j]}
  const out=macro(s,h);if(!out||!eq(out.r,r)||!eq(out.H,H))return null;
  return {s,H,safe:out.safe};
 }
 const edges=[],rel=[];
 for(let x=10;x<=18;x++)for(let h=1;h<=4;h++){const M=2**h;
  for(let b=0;b<M;b+=3){const y=M*(x-9)+b;if(y<10||y>18)continue;
   edges.push([x,y,h,b]);
   for(let z0=0;z0<=18;z0++)for(const high of z0===9?[0,1]:[+(z0>=10)]){
    let zs=[(z0+1)%10+x-10+high];
    for(let t=0;t<h;t++){const b1=(b>>(h-1-t))&1;
     zs=[...new Set(zs.flatMap(z=>[0,1].filter(b2=>Math.floor((z+b2)/10)===b1).map(b2=>z%10+(z+b2)%10)))]}
    for(const z of zs)if(mod(z,3)===mod(M*(x+z0),3))rel.push([x,z0,y,z])
   }
  }
 }
 const forbidden=[[10,14,10],[10,16,14,10],[11,16,14,10],[11,11,11],[12,15,12,12],[12,15,12,15],[18,18,18]];
 for(const path of forbidden){let q=Array.from({length:19},(_,i)=>i);
  for(let i=0;i<path.length-1;i++)q=[...new Set(rel.filter(e=>e[0]===path[i]&&e[2]===path[i+1]&&q.includes(e[1])).map(e=>e[3]))];
  assert(q.length===0,"second-column forbidden path "+path)}
 const e12=rel.filter(e=>e[0]===12&&e[2]===12),chain=e12.flatMap(a=>e12.filter(b=>a[3]===b[1]).map(b=>[a[1],a[3]]));
 assert(chain.length&&chain.every(e=>e[0]===9&&e[1]===9),"12 chain");
 forbidden.push([12,12,12,12]);
 let paths=Array.from({length:9},(_,i)=>[i+10]),pathCounts=[];
 for(let k=1;k<=8;k++){paths=paths.flatMap(p=>edges.filter(e=>e[0]===p.at(-1)).map(e=>p.concat(e[1]))).filter(p=>!forbidden.some(f=>eq(p.slice(-f.length),f)));pathCounts.push(paths.length)}
 assert(paths.length===0,"8 internal edges");
 let state=1127;const rnd=m=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%m};
 let macros=0,columns=0,opp=0,oddCenters=0,evenCenters=0,safeMacros=0,maxPure=0,hist=[0,0,0,0,0],nonzeroFlux=0;
 for(let j=0;j<360;j++){
  let n=BigInt(String(1+rnd(9))+Array.from({length:5+rnd(30)},()=>rnd(10)).join(""));
  let rows=[n];for(let t=0;t<80;t++){n+=reverse(n);rows.push(n)}
  let pureRun=0;
  for(let t=0;t<rows.length-1;){
   if(String(rows[t+1]).length===String(rows[t]).length){t++;continue}
   let h=0;while(t+1+h<rows.length-1&&String(rows[t+2+h]).length===String(rows[t+1+h]).length)h++;
   const s=raw(rows[t]),r=raw(rows[t+1+h]),L=r.length,M=2**h,out=macro(s,h);
   assert(h<=4&&out&&eq(out.r,r),"literal bigint macro");
   for(let i=0;i<L;i++){
    const z=M*((s[i]??0)+(s[i-1]??0))+out.H[i]+out.H[L-1-i]-10*(out.H[i+1]+out.H[L-i]);
    assert(z===r[i],"combined exact identity");
    const flux=out.H[i+1]-out.H[L-i-1],prev=out.H[i]-out.H[L-i];
    assert(mod(r[i]-M*((s[i]??0)+(s[i-1]??0))-prev+flux,9)===0,"mod9 flux");columns++}
   const m=Math.floor(L/2),d=decode(r,h,out.H.slice(1,m+1),s.slice(0,m).map(x=>x%3));
   assert(d&&eq(d.s,s)&&eq(d.H,out.H)&&d.safe===out.safe,"CRT inverse "+JSON.stringify({s,h,r,H:out.H,d}));
   const prefixPure=[1,2].every(k=>mod(out.H[k]-out.H[L-k],3)===0);
   pureRun=prefixPure?pureRun+1:0;maxPure=Math.max(maxPure,pureRun);assert(pureRun<=8,"pure prefix run");
   if(!prefixPure)nonzeroFlux++;
   macros++;opp+=out.opp;hist[h]++;if(L%2)oddCenters++;else evenCenters++;if(out.safe)safeMacros++;
   t+=1+h;
  }
 }
 return {macros,columns,opp,oddCenters,evenCenters,safeMacros,maxPure,nonzeroFlux,hist,headEdges:edges,secondColumnRelations:rel.length,pathCounts};
}
console.log(JSON.stringify(rootedFluxCheck(),null,2));
