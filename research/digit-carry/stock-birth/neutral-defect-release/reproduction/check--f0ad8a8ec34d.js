"use strict";
const fs=require("node:fs");
const assert=require("node:assert/strict");
const path=require("node:path");
const rev=s=>[...s].reverse().join("");
function canonical(q,c){
  return q.map(x=>Math.min(9,x)).join("")+(c===null?"":String(c/2))+q.slice().reverse().map(x=>Math.max(0,x-9)).join("");
}
function fold(s){
  const q=Array.from({length:Math.floor(s.length/2)},(_,i)=>Number(s[i])+Number(s[s.length-1-i]));
  return {q,c:s.length%2?2*Number(s[s.length>>1]):null};
}
function actualPorts(s){
  const n=s.length,m=n>>1,c=Array(n+1).fill(0),D=[];
  const a=Array.from(s).reverse().map(Number);
  for(let i=0;i<n;i++){const x=a[i]+a[n-1-i]+c[i];D.push(x%10);c[i+1]=Math.floor(x/10);}
  const g=c[n],l=Array.from({length:m+1},(_,i)=>c[i]),h=Array.from({length:m+1},(_,i)=>c[n-i]);
  const p=Array.from({length:m+1},(_,i)=>20*l[i]+10*h[i]+(g?(i?D[n-i]:1):0));
  return {g,p,l,h};
}
function pump(q,cuts,x,cols){
  q=q.slice();for(let k=cuts.length-1;k>=0;k--)q.splice(cuts[k],0,...Array(x[k]).fill(cols[k]));return q;
}
function check(P){
  const H=P.clock.length, colors=[18,0,18,0], tests=[[0,0,0,0],[1,0,0,0],[0,2,0,0],[0,0,3,0],[0,0,0,4],[3,5,7,11],[2,1,0,6]];
  let loops=0,clocks=0,rows=[];
  let num=BigInt(canonical(P.source.q,P.source.c));
  for(let t=0;t<=H;t++){
    let s=num.toString(),r=fold(s),p=actualPorts(s);rows.push(r);
    assert.notEqual(s,rev(s));
    if(t===H){assert.deepEqual(r.q,P.target.q);assert.equal(r.c,P.target.c);break}
    assert.equal(p.g,P.clock[t]);for(let k=0;k<P.cuts.length;k++){
      let i=P.cuts[k];assert.equal(r.q[i],9);assert.equal(p.p[i],p.p[i+1]);assert.equal(p.p[i],P.loops[k][t]);
      if(t===H-1){assert.equal(p.p[i],P.finalPorts[k]);assert.equal(r.q.slice(0,i).reduce((a,b)=>(a+b)%9,0),0)}loops++;
    }
    num+=BigInt(rev(s));
  }
  for(const x of tests){
    let q=pump(P.source.q,P.cuts,x,[9,9,9,9]),n=BigInt(canonical(q,P.source.c));for(let t=0;t<=H;t++){
      const s=n.toString(),r=fold(s),expect=pump(rows[t].q,P.cuts,x,t===H?colors:[9,9,9,9]);
      assert.deepEqual(r.q,expect);assert.equal(r.c,rows[t].c);assert.notEqual(s,rev(s));
      if(t<H){n+=BigInt(rev(s));clocks++}
    }
  }
  console.log("PASS",H,"clocks",loops,"base physical selfloops",clocks,"literal pumped clocks");
}
for(const f of ["neutral-release.json","ancestral-neutral-release.json"])check(JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")));
