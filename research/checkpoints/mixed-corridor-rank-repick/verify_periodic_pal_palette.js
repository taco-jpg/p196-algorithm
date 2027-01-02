"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)};
const R=x=>BigInt(x.toString().split("").reverse().join(""));
const F=x=>x+R(x);
const spec=s=>{const X=10n**BigInt(s),M=X-1n;return [
 [[0n,M],[M,M,0n,0n,M],[M,M],0,0],
 [[M,X-2n],[M,0n,1n,M,X-2n],[M,0n],1,1],
 [[0n,X-11n],[M,M,10n,0n,X-11n],[M,M],2,10],
 [[X-99n,X-12n],[M,98n,11n,X-99n,X-12n],[M,98n],2,11],
 [[X-88n,X-23n],[M,87n,22n,X-88n,X-23n],[M,87n],2,22],
 [[X-66n,X-45n],[M,65n,44n,X-66n,X-45n],[M,65n],2,44],
 [[X-22n,X-89n],[M,21n,88n,X-22n,X-89n],[M,21n],2,88],
 [[66n,X-176n],[M,X-67n,175n,66n,X-176n],[M,X-67n],3,175]
]};
const val=(s,c,[lo,mid,hi,d,a])=>BigInt((d?String(a):"")+hi.slice().reverse().map(x=>String(x).padStart(s,"0")).join("")+mid.slice().reverse().map(x=>String(x).padStart(s,"0")).join("").repeat(c)+lo.slice().reverse().map(x=>String(x).padStart(s,"0")).join(""));
const marks=[[4,0,-5],[14,0,-5],[24,0,-5],[8,0,-1],[18,0,-1],[28,0,-1],[10,0,-1],[4,2,6],[14,2,6],[24,2,6],[10,2,1],[1,0,5],[11,0,5],[21,0,5],[3,0,4],[3,2,-5],[13,2,-5],[23,2,-5],[11,2,-4]];
const strips=[[10,1],[20,1],[3,-1],[13,-1]];
let cases=0,columns=0;
for(let s=3;s<=24;s++)for(let c of [12,14,20,32]){
 const X=10n**BigInt(s),H=X*X-1n,rows=spec(s),k=5*c+4;
 const p=rows.map(z=>val(s,c,z));
 for(let i=0;i<p.length;i++){ck(p[i].toString().length===k*s+rows[i][3],"width");ck(p[i]!==R(p[i]),"pal");if(i)ck(F(p[i-1])===p[i],"step");columns+=p[i].toString().length}
 const old=p[7],d=old.toString().split("").reverse().map(Number),L=d.length;
 const set=(i,delta)=>{const j=L-1-i;ck(i<j,"fold");const a=d[i]+delta,b=d[j]-delta;ck(a>=0&&a<=9&&b>=0&&b<=9,"digit");d[i]=a;d[j]=b};
 for(const [b,sign] of strips)for(let o=3;o<s;o++)set(b*s+o,9*sign);
 for(const [b,o,v] of marks)set(b*s+o,v);
 const w=BigInt(d.reverse().join(""));
 ck(w.toString().length===L,"repick width");ck(F(w)===F(old),"same next");ck(w!==R(w),"repick pal");ck(F(w)!==R(F(w)),"common palindrome");ck(w%H===0n,"rank");
 ck(old%H===(H-242n*(X-1n))%H,"old residue");
 let Q=0n;const base=[-66,171,-66,-267,-836,-333,-660,-333,-593,-509,242,61,242,-373,-528,-439,-352,-439,-285,-615,649,-445,649,121,-122,55,54,55,121,-121,55,55,55,121,-121,55,-45,55,21,-121,-539,50,-539,-384,-714,-450,-638,-450,-572,-626,-132,-456,-132,-894,-406,-960,-330,-960,-264,-1136,176,-566,176,0];const coeff=base.slice(0,32).concat(Array.from({length:c-12},()=>[55,121,-121,55,55]).flat(),base.slice(32));for(let a of [...coeff].reverse())Q=Q*X+BigInt(a);
 ck(w===Q*H,"quotient polynomial");cases++;columns+=2*L;
}
console.log("PASS",cases,columns,"digits");
