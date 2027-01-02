// Independent exact finite sanity checks. The all-parameter proof is Lean.
"use strict";
const assert=require("node:assert/strict");
const rev=n=>BigInt(String(n).split("").reverse().join(""));
const step=n=>n+rev(n);
function setup(r){
  assert(r>=44&&r%2===0);
  const t=r+1,T=10n**BigInt(t),N=24*r;
  const P=Array(N+1).fill(0);P[0]=2;P[N]=12;
  for(let l=1;l<=23;l++){const s=l%2?-1:1;P[l*r]=s*(l%2?2:20);P[l*r-1]=s*210}
  let u=0;const Q=[];for(let i=0;i<N;i++){u-=P[i];Q.push(u)}assert.equal(u,12);
  const slots=Array(7).fill(0),pairs=[];
  const at=g=>2*g*r+2+2*slots[g]++;
  for(let g=0;g<6;g++)for(let n=0;n<11-2*g;n++){
    const i=at(g),k=at(g+1),j=N-1-i,l=N-1-k;
    assert(i<k&&i<l&&k<j);
    pairs.push([i,k,j,l]);
    for(let a=i;a<l;a++)Q[a]-=9;
    for(let a=k;a<j;a++)Q[a]+=9;
    Q[i]+=54;Q[l]-=54;Q[k]+=46;Q[j]-=46;
  }
  assert.deepEqual(slots,[11,20,16,12,8,4,1]);
  assert.equal(pairs.length,36);
  // Proved central plateau and coarse uniform bound.
  for(let g=0;g<24;g++)for(let i=g*r+42;i+42<=(g+1)*r;i++)
    assert.equal(Q[i],g%2?111:-101);
  assert(Q.every(v=>Math.abs(v)<=12934));
  return {r,t,T,N,P,Q,pairs};
}
function literal(r){
  const {t,T,N,P,Q,pairs}=setup(r);
  const evalPoly=cs=>cs.reduceRight((a,b)=>a*T+BigInt(b),0n);
  const Y=11n*evalPoly(P);
  const A=506n*T-605n,B=594n*T-495n;
  assert.equal(String(A).padStart(t+3,"0").split("").reverse().join(""),String(B).padStart(t+3,"0"));
  const d=String(Y).split("").reverse().map(Number),orig=d.slice(),used=new Set();
  function flip(i,cap,sign){
    const ds=String(cap).padStart(t+3,"0").split("").reverse().map(Number);
    for(let h=0;h<ds.length;h++){
      const pos=i*t+h;
      assert(pos>0&&pos<d.length-1&&!used.has(pos));
      used.add(pos);
      assert.equal(d[pos],sign>0?0:9);
      d[pos]+=sign*ds[h];
    }
  }
  let delta=0n;
  for(const [i,k,j,l] of pairs){
    flip(i,B,1);flip(j,A,-1);flip(k,A,1);flip(l,B,-1);
    delta+=B*(T**BigInt(i)-T**BigInt(l))+A*(T**BigInt(k)-T**BigInt(j));
  }
  const flat=BigInt(d.slice().reverse().join(""));
  assert.equal(String(flat).length,N*t+3);
  assert.equal(flat-Y,delta);
  assert(d.every((di,i)=>di+d[d.length-1-i]===orig[i]+orig[d.length-1-i]));
  assert.equal(step(flat),step(Y));
  assert(Y!==rev(Y)&&flat!==rev(flat)&&step(flat)!==rev(step(flat)));
  assert.equal(flat%(11n*(T-1n)),0n);
  assert.equal(flat,11n*(T-1n)*evalPoly(Q));
  console.log("PASS", {r,width:d.length,windows:4*pairs.length,min:Math.min(...Q),max:Math.max(...Q)});
}
literal(44);literal(46);
// Verify a genuinely nonempty central plateau without materializing the larger integer.
for(const r of [84,86,100,146]){const {Q}=setup(r);console.log("PASS signed coefficient table",{r,min:Math.min(...Q),max:Math.max(...Q)})}
