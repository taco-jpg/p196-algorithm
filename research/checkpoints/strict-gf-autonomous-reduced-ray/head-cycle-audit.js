// Exact two-column exterior relation, not a finite-width/cap search.
function verify(log) {
  const pair=(x,y)=>x===y||(x===0&&y===9)||(x===9&&y===0);
  const states=[];
  for(let a=0;a<10;a++)for(let b=0;b<12;b++){
    let f=a<9?[a,a]:[0,9],s=b<10?[b,b]:b===10?[0,9]:[9,0];
    states.push([...f,...s]);
  }
  const key=s=>s.join(),idx=new Map(states.map((s,i)=>[key(s),i]));
  function next(s,d,h) {
    const [x,l,y,z]=s;
    const a0=(l+2)%10,a1=(l+z+Math.floor((l+2)/10))%10;
    const b1=(x+y+d)%10,b0=x+1+Math.floor((x+y+d)/10);
    if(b0>=10)return null;
    const q0=a0+b0,q1=a1+b1,c0=Math.floor(q0/10),c1=Math.floor((q1+c0)/10);
    const h1=Math.floor((q1+h)/10),h0=Math.floor((q0+h1)/10);
    const t=[q0-9*c0,q0-9*h0,q1-9*c1,q1-9*h1];
    if(t[0]>8)return null;
    if(!pair(t[0],t[1])||!pair(t[2],t[3])||!idx.has(key(t)))throw Error("pair");
    return idx.get(key(t));
  }
  const adj=states.map(s=>{const z=new Set();for(let d=0;d<2;d++)for(let h=0;h<2;h++){let t=next(s,d,h);if(t!==null)z.add(t)}return [...z]});
  let live=new Set(states.map((_,i)=>i)),rank=states.map(()=>7),drops=[];
  for(let r=0;;r++){let rm=[...live].filter(i=>!adj[i].some(j=>live.has(j)));drops.push(rm.length);if(!rm.length)break;for(const i of rm){live.delete(i);rank[i]=r}}
  if(drops.join()!=="27,25,22,9,8,4,2,0"||adj.reduce((z,a)=>z+a.length,0)!==205||live.size!==23)throw Error("local relation");
  const cyc=[13,64,57,43],cd=new Set(cyc),memo=new Map(),vis=new Set();
  function dist(i){if(cd.has(i))return 0;if(memo.has(i))return memo.get(i);if(vis.has(i))throw Error("noncycle live SCC");vis.add(i);const v=1+Math.max(...adj[i].filter(j=>live.has(j)).map(dist));vis.delete(i);memo.set(i,v);return v;}
  if(Math.max(...[...live].map(dist))!==7||rank[66]!==4)throw Error("rank");
  for(let k=0;k<4;k++){
    const s=cyc[k],t=cyc[(k+1)%4];
    if(adj[s].filter(j=>live.has(j)).join()!==String(t))throw Error("cycle");
    for(let d=0;d<2;d++)for(let h=0;h<2;h++)if(next(states[s],d,h)===t&&d!==Number(k>=2))throw Error("affine cut");
  }
  log("PASS exact local relation120/205, live23, unique cycle4, maximum transient7, head56 dead rank4");
  // One selected literal padded ray: repair a centered alternating strip
  // by placing its opposite single middle digit. No further trajectory.
  const K=6,p=[5,6,...Array(K).fill(8),2,2,5,2,2,...Array(K).fill(8),...Array(K).fill(2),6,9,6,0,1,0,...Array.from({length:2*K},(_,i)=>i%2?0:4)];
  const r=[...p,4,...p.slice().reverse()],D=BigInt(r.slice().reverse().join("")),B=10n**BigInt(r.length);
  const J=B+11n*D+2n,js=[...String(J)].reverse().map(Number),q=js.map((v,i)=>v+js[js.length-1-i]);
  const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));
  const rr=q.map((v,i)=>v-9*c[q.length-i]),m=Math.floor(rr.length/2),D1=BigInt(rr.slice().reverse().join(""));
  if(11n*D+2n>=9n*B||11n*D1+2n>=90n*B||rr.slice(m-5,m+5).some(v=>v!==8)||
     [rr[rr.length-1],rr[0],rr[rr.length-2],rr[1]].join()!=="5,5,3,3")throw Error("literal center");
  log("PASS one exact padded ray macro, width87→88, first two 56→53, ten centered8, first two gates hold");
}
verify(console.log);
