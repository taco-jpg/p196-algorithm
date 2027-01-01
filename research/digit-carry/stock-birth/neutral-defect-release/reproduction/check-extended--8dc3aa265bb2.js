"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const rev=s=>s.split("").reverse().join("");
function canonical(q,c){return q.map(x=>Math.min(9,x)).join("")+(c===null?"":String(c/2))+q.slice().reverse().map(x=>Math.max(0,x-9)).join("")}
function actual(s){const n=s.length,m=n>>1,C=[0],D=[],a=rev(s).split("").map(Number);for(let i=0;i<n;i++){let x=a[i]+a[n-1-i]+C[i];D.push(x%10);C.push(Math.floor(x/10))}let g=C[n],q=Array.from({length:m},(_,i)=>a[i]+a[n-1-i]),l=C.slice(0,m+1),h=Array.from({length:m+1},(_,i)=>C[n-i]),p=l.map((x,i)=>20*x+10*h[i]+(g?(i?D[n-i]:1):0));return{q,c:n%2?2*Number(s[m]):null,p,g}}
function run(P){const H=P.clock.length,m=P.cuts.length,rows=[];let n=BigInt(canonical(P.source.q,P.source.c)),loops=0,steps=0;
for(let t=0;t<=H;t++){let s=n.toString(),r=actual(s);assert.notEqual(s,rev(s));rows.push(r);if(t===H){assert.deepEqual(r.q,P.target.q);assert.equal(r.c,P.target.c);break}assert.equal(r.g,P.clock[t]);for(let k=0;k<m;k++){let i=P.cuts[k];assert.equal(r.q[i],P.letters?P.letters[k][t]:9);assert.equal(r.p[i],r.p[i+1]);assert.equal(r.p[i],P.loops[k][t]);if(t===H-1){assert.equal(r.p[i],P.finalPorts[k]);assert.equal(r.q.slice(0,i).reduce((a,b)=>(a+b)%9,0),0)}loops++}n+=BigInt(rev(s))}
function pump(r,x){let q=r.q.slice();for(let k=m-1;k>=0;k--)q.splice(P.cuts[k],0,...Array(x[k]).fill(r.q[P.cuts[k]]));return q}
const V=[...P.tests.map(t=>t.ps),Array.from({length:m},(_,i)=>i%3+2)];for(let x of V){let n=BigInt(canonical(pump(rows[0],x),rows[0].c));for(let t=0;t<=H;t++){let s=n.toString(),r=actual(s);assert.deepEqual(r.q,pump(rows[t],x));assert.equal(r.c,rows[t].c);assert.notEqual(s,rev(s));if(t<H){n+=BigInt(rev(s));steps++}}}
console.log("PASS",H,"clocks",m,"independent cuts",loops,"base physical singleton loops",steps,"literal pumped clocks")
}
for(const f of ["nine-clock-ancestral-neutral-release.json","eight-stock-neutral-release.json"])run(JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")));
