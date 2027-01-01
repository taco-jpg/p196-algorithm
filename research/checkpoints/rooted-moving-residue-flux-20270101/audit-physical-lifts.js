// Audited physical inverse and Frobenius lift receipts. Execute with Node.js.
function auditPhysicalLifts(){
  const mod=(x,m)=>((x%m)+m)%m, key=JSON.stringify, eq=(a,b)=>key(a)===key(b);
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const reverse=n=>BigInt(String(n).split("").reverse().join(""));
  const raw=n=>{const d=Array.from(String(n),Number).reverse();return d.map((v,i)=>v+d[d.length-1-i])};
  function norm(q){
    const c=[0],d=[];for(const x of q){const y=x+c.at(-1);d.push(y%10);c.push(Math.floor(y/10))}
    const g=c.at(-1);if(g)d.push(g);
    return {c,d,g,r:d.map((x,i)=>x+d[d.length-1-i]),safe:!eq(d,d.slice().reverse())};
  }
  function canonical(q){
    const m=q.length>>1,p=q.slice(0,m),d=p.map(x=>Math.max(0,x-9));
    if(q.length%2)d.push(q[m]/2);
    d.push(...p.map(x=>Math.min(x,9)).reverse());
    return BigInt(d.reverse().join(""));
  }
  function macro(q,h){
    let o=norm(q);if(o.g!==1)return null;
    let safe=o.safe,r=o.r;
    for(let j=0;j<h;j++){o=norm(r);if(o.g!==0)return null;safe&&=o.safe;r=o.r}
    return {r,safe};
  }
  function fstep(a,b,r){
    const bp=mod(r-a,2),out=[];
    for(let ap=0;ap<2;ap++){
      const s=(r-a-bp+10*(ap+b))/2,l=s+a-10*ap,u=s+bp-10*b;
      if(s>=0&&s<=18&&l>=0&&l<=9&&u>=0&&u<=9)out.push([ap,bp,s,+(l!==u)]);
    }
    return out;
  }
  function gstep(a,b,prev,r,first){
    const w=r-prev-a+10*b;
    const opts=w===-1?[[1,0,9]]:w===10?[[0,1,9]]:w>=0&&w<=9?[[0,0,w],[1,1,w+9]]:[];
    const out=[];
    for(const [ap,bp,s] of opts){
      if(first&&(bp!==1||s===0))continue;
      const l=s+a-10*ap,u=prev+bp-10*b;
      if(s>=0&&s<=18&&l>=0&&l<=9&&u>=0&&u<=9)out.push([ap,bp,s,+(l!==u)]);
    }
    return out;
  }
  const start=h=>[Array(2*h).fill(0),0,0,0,0];
  function step(h,st,r,res=-1,first=false){
    const [F,a,b,prev,mask]=st;
    let opts=[[[],r,mask]];
    for(let j=0;j<h;j++)opts=opts.flatMap(([f,z,ma])=>fstep(F[2*j],F[2*j+1],z).map(([ap,bp,s,bad])=>[f.concat(ap,bp),s,ma|(bad<<j)]));
    return opts.flatMap(([f,z,ma])=>gstep(a,b,prev,z,first).filter(([, ,s])=>res<0||s%3===res).map(([ap,bp,s,bad])=>[f,ap,bp,s,ma|(bad<<h)]));
  }
  function close(h,st,center=null,safe=true){
    const [F,a,b,p,mask]=st;
    if(safe&&mask!==2**(h+1)-1)return false;
    if(center===null)return a===b&&p%2===0&&Array.from({length:h},(_,j)=>F[2*j]===F[2*j+1]).every(Boolean);
    let r=center;
    for(let j=0;j<h;j++){
      if(r%2)return false;
      r=r/2-F[2*j]+10*F[2*j+1];
      if(r<0||r>18||r%2)return false;
    }
    const d=p+a-10*b;
    return d>=0&&d<=9&&r===2*d;
  }
  function rank3(q){
    let a=q.map(x=>mod(x,3)),k=0;if(a.every(x=>x===0))return Infinity;
    while(a.length>1){
      const b=[];let p=0;
      for(const x of a.slice(0,-1)){p=mod(x-p,3);b.push(p)}
      if(mod(a.at(-1)-p,3))break;
      a=b;k++;
    }
    return k;
  }
  function fromHalf(p,odd){return p.concat((odd?p.slice(0,-1):p.slice()).reverse())}
  function literal(q,flags){
    let n=canonical(q);assert(eq(raw(n),q),"canonical raw");
    const seq=[String(n)];
    for(const g of flags){
      const p=n+reverse(n),o=norm(raw(n));
      assert(o.g===g&&o.safe&&eq(o.r,raw(p))&&p!==reverse(p),"literal physical safe step");
      n=p;seq.push(String(n));
    }
    return seq;
  }
  const witness=[10,4,8,8,4,10],witnessSeq=literal(witness,[1,0,0,0]);
  let p=norm(witness).r,base=p.slice(),E=Array(p.length).fill(0);
  for(let h=0;h<3;h++){
    const o=norm(p);assert(o.c.slice(1).every((x,i)=>x===o.c[p.length-i]),"matched");
    E=E.map((x,i)=>2*x+o.c[i+1]);p=o.r;
  }
  for(let i=0;i<p.length;i++)assert(p[i]===8*base[i]+(E[i-1]??0)+(E[i+1]??0)-20*E[i],"corrected aggregate");
  assert(eq(E,[0,2,5,6,5,2,0])&&mod(p[2]-E[1],8)===2&&mod(p[2]-E[1]+20*E[2],8)===6,"omission counterexample");
  const branch=[];
  for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let r=0;r<=18;r++)if(fstep(a,b,r).length>1)branch.push([a,b,r]);
  assert(eq(branch,[[0,1,9],[1,0,9]]),"exact flat branch classification");
  let seed=1127;const rnd=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%m};
  let checks=0,growthResidues=0,odd=0,even=0,allSafe=0,checkedOpp=0;
  // Independent ordinary BigInt orbit; a local inverse trace must exist for its full raw source.
  for(let j=0;j<120;j++){
    let n=BigInt(String(1+rnd(9))+Array.from({length:5+rnd(10)},()=>rnd(10)).join(""));
    for(let t=0;t<35;t++){
      const q=raw(n),first=norm(q),n1=n+reverse(n);assert(eq(first.r,raw(n1)),"literal normalization");
      if(first.g){
        let r=first.r,h=0,safe=first.safe;
        while(h<4){const z=norm(r);if(z.g)break;r=z.r;safe&&=z.safe;h++}
        let states=new Map([[key(start(h)),start(h)]]);
        for(let i=0;i<Math.floor(r.length/2);i++){
          const nx=new Map;
          for(const st of states.values())for(const ns of step(h,st,r[i],q[i]%3,i===0))
            if(ns[3]===q[i])nx.set(key(ns),ns);
          states=nx;
        }
        assert([...states.values()].some(st=>close(h,st,r.length%2?r[r.length>>1]:null,false)&&((st[4]===2**(h+1)-1)===safe)),"actual source inverse trace");
        let v=0;for(let i=0;i<q.length;i++){
          const u=first.r[i]-v,ap=first.c[i+1],bp=first.c[q.length-i];
          assert(u===q[i]-10*ap+bp,"growth signature u");
          v=u===-1?10:u===10?-1:u;
          assert(v===q[i]+ap-10*bp,"growth signature v");
          assert((u===-1||u===10?q[i]===9:mod(q[i],3)===mod(u,3)),"signature residue");
          checkedOpp+=+(ap!==bp);growthResidues++;
        }
        assert(v===first.r.at(-1),"growth terminal signature");
        checks++;odd+=r.length%2;even+=1-r.length%2;allSafe+=+safe;
      }
      n=n1;
    }
  }
  // Exact neutral-nine true-center obstruction: exhaust only the last two local columns,
  // allowing every possible incoming physical port and alternating nonzero source residue.
  const neutral=[];
  for(let h=1;h<=4;h++){
    const states=[],es=[];
    for(let z=0;z<2**(2*h);z++){
      const F=Array.from({length:2*h},(_,j)=>(z>>j)&1);
      for(let e=0;e<2;e++)for(const w of [1,2,4,5,7,8])states.push([F,e,e,w+9*e,0]);
    }
    for(const st of states)for(const ns of step(h,st,9,mod(-st[3],3)))es.push([key(st),key([ns[0],ns[1],ns[2],ns[3],0])]);
    let ends=new Set(states.filter(st=>close(h,st,null,false)).map(key)),counts=[ends.size];
    for(let k=0;k<2;k++){ends=new Set(es.filter(([,v])=>ends.has(v)).map(([u])=>u));counts.push(ends.size)}
    assert(ends.size===0,"neutral true center exclusion");neutral.push([h,counts]);
  }
  function single(N,B){
    const m=(N+1)/2,w=[6,5,1];for(let i=3;i<=m;i++)w.push(i%2?B-1:1);
    const p=[15,...w.slice(1,m),w[m]+9*(w[m]%2)],q=fromHalf(p,true);
    const s=literal(q,[1,0]),r=macro(q,1).r;
    assert(rank3(q)===N-1&&rank3(r)>=N&&norm(r).g===1,"single Frobenius rank");
    return {N,B,width:q.length,rankSource:rank3(q),rankTarget:rank3(r),head:r.slice(0,5),literalDigits:s.map(x=>x.length)};
  }
  function double(N){
    const P=[3,8,13,17,10,8,15,...Array(N-7).fill(15),15,10,5,4];
    const p=fromHalf(P,true),w=[];
    for(const x of P.slice(0,-1))w.push(x-(w.at(-1)??0));
    assert(w.every(x=>x>=1&&x<=9)&&2*w.at(-1)===P.at(-1),"true growth center");
    const q=fromHalf([12,...w.slice(1).map(x=>x===9?18:x)],false);
    assert(eq(norm(q).r,p),"double growth");
    const seq=literal(q,[1,0,0]),f=norm(p),r=norm(f.r);
    assert(f.g===0&&r.g===0&&norm(r.r).g===1&&rank3(q)===2*N-1&&rank3(r.r)>=2*N,"double rank");
    assert(p.concat(f.r).every(x=>x!==9),"strict macro");
    const E=p.map((x,i)=>2*+(x>=10)+ +(f.r[i]>=10));
    assert(eq(E.slice(0,7),[0,1,2,3,2,1,3])&&eq(E.slice(N,N+7),[3,2,1,0,1,2,3]),"double carry stack");
    return {N,width:q.length,sourceRank:rank3(q),targetRank:rank3(r.r),head:r.r.slice(0,8),center:r.r.slice(N,N+4),literalDigits:seq.map(x=>x.length)};
  }
  const singleCases=[],doubleCases=[];
  for(const N of [3,9,27,81,243,729]){
    for(const B of [3,6])singleCases.push(single(N,B));
    if(N>=9)doubleCases.push(double(N));
  }
  function addState(M,st,path){const k=key(st);if(!M.has(k))M.set(k,{st,path})}
  function fibExtend(h,M,ws,rs,head,first=false){
    for(let i=0;i<ws.length;i++){
      const next=new Map,w=ws[i];
      for(const {st,path} of M.values()){
        for(const z of first&&i===0?[head]:[w,w+9])
          for(const ns of step(h,st,z,rs[i],first&&i===0))addState(next,ns,path.concat([[z,ns[3]]]));
      }
      M=next;if(!M.size)break;
    }
    return M;
  }
  const init=h=>new Map([[key(start(h)),{st:start(h),path:[]}]]);
  function coeff(P,i){
    let a=0;for(let j=0;j<P.length&&j<=i;j++)a+=P[j]*(i-j+1)*((i-j)%2?-1:1);
    return mod(a,3);
  }
  // Source rank N-2, degree-2 quotient: failure on first five columns of either
  // explicit single-Frobenius target growth fiber, for every N>=9.
  const singlePrefix=[];
  for(const B of [3,6])for(let h=0;h<=4;h++){
    const counts=Array(5).fill(0);
    for(let a=0;a<3;a++)for(let b=0;b<3;b++){
      const P=[a,b,a],ws=[6,5,1,B-1,1];let M=init(h);
      for(let i=0;i<5;i++){
        M=fibExtend(h,M,[ws[i]],[coeff(P,i)],15,i===0);counts[i]+=M.size;
      }
    }
    assert(counts.at(-1)===0,"single no rank predecessor");singlePrefix.push([B,h,counts]);
  }
  // Source rank 2N-2, degree-6 quotient: use every one of its 81 symmetric
  // possibilities, never a cap-width scan. First seven columns suffice.
  const head=[3,5,8,9,1,7,8],tail=[7,3,2],doublePrefix=[];
  for(let h=0;h<=4;h++){
    const counts=Array(7).fill(0);
    for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++){
      const P=[a,b,c,d,c,b,a];let M=init(h);
      for(let i=0;i<7;i++){
        M=fibExtend(h,M,[head[i]],[coeff(P,i)],12,i===0);counts[i]+=M.size;
      }
    }
    assert(counts.at(-1)===0,"double no rank predecessor");doublePrefix.push([h,counts]);
  }
  // Unrestricted rank, FULL physical growth fiber for the double construction.
  // Shadow 9 at index3 may use raw9 or raw18. Raw9 requires both adjacent
  // columns low, which is exactly the additional local check below.
  function fullPrefix(h){
    let M=new Map([[key([start(h),null]),{st:start(h),prev:null,path:[]}]]);
    const ws=head.concat(7,8);
    for(let i=0;i<ws.length;i++){
      const next=new Map;
      for(const {st,prev,path} of M.values())for(const z of i===0?[12]:[ws[i],ws[i]+9]){
        if(i===3&&z===9&&prev>=10||i===4&&prev===9&&z>=10)continue;
        for(const ns of step(h,st,z,-1,i===0)){
          const k=key([ns,z]);if(!next.has(k))next.set(k,{st:ns,prev:z,path:path.concat([[z,ns[3]]])});
        }
      }
      M=next;
    }
    const P=new Map;for(const {st,path} of M.values())addState(P,st,path);return P;
  }
  const prefixCounts=[];
  for(let h=0;h<=4;h++){prefixCounts.push(fullPrefix(h).size);if(h!==1)assert(prefixCounts.at(-1)===0,"unrestricted non-GF prefix")}
  const P=fullPrefix(1),nodes=new Map(P),queue=[...P.keys()],edges=new Map,posts=new Map;
  for(let i=0;i<queue.length;i++){
    const k=queue[i],st=nodes.get(k).st,Z=new Map([[k,{st,path:[]}]]);
    const block=fibExtend(1,Z,[7,8],[-1,-1],12);
    const ends=fibExtend(1,Z,tail,[-1,-1,-1],12);
    for(const x of ends.values())if(close(1,x.st,null)){posts.set(k,x.path);break}
    edges.set(k,block);
    for(const [j,x] of block)if(!nodes.has(j)){nodes.set(j,x);queue.push(j)}
  }
  const subsetKey=S=>key([...S].sort());
  let R=new Set(P.keys()),sets=[],seen=new Map,mu,period;
  while(!seen.has(subsetKey(R))){
    seen.set(subsetKey(R),sets.length);sets.push(R);
    R=new Set([...R].flatMap(k=>[...edges.get(k).keys()]));
  }
  mu=seen.get(subsetKey(R));period=sets.length-mu;
  const acceptIndices=sets.map((S,i)=>[i,[...S].filter(k=>posts.has(k)).length]).filter(([,x])=>x);
  assert(eq(acceptIndices,[[0,6],[1,2]])&&mu===3&&period===1,"unrestricted full-fiber eventual no lift");
  const k=[...P.keys()].find(k=>posts.has(k)),path=P.get(k).path.concat(posts.get(k));
  const target=fromHalf(path.map(x=>x[0]),false),src=fromHalf(path.map(x=>x[1]),true);
  assert(eq(macro(src,1),{r:target,safe:true})&&macro(target,2).safe,"base physical two-macro lift");
  const depth2=literal(src,[1,0,1,0,0]);
  return {witnessSeq,E,branch,actualInverseMacros:checks,growthResidues,checkedOpp,odd,even,allSafe,neutral,singleCases,doubleCases,singlePrefix,doublePrefix,unrestricted:{prefixCounts,nodes:nodes.size,edges:[...edges.values()].reduce((a,b)=>a+b.size,0),accepts:posts.size,mu,period,acceptIndices,depth2Width:src.length,depth2Seq:depth2}};
}
console.log(JSON.stringify(auditPhysicalLifts(),null,2));
