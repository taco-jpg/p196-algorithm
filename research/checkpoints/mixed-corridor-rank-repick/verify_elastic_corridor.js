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
const marks=[[4,0,-5],[14,0,-5],[24,0,-5],[10,0,-6],[20,0,-6],[30,0,-6],[8,0,-1],[18,0,-1],[28,0,-1],[4,2,2],[1,0,5],[11,0,5],[21,0,5],[31,0,5],[3,0,6],[13,0,6],[23,0,6]];
const strips=[[10,1],[20,1],[3,-1],[13,-1]];
let cases=0,columns=0;
for(let s=3;s<=40;s++){
 const X=10n**BigInt(s),H=X*X-1n,rows=spec(s),c=12;
 const p=rows.map(z=>val(s,c,z));
 for(let i=0;i<p.length;i++){ck(p[i].toString().length===64*s+rows[i][3],"width");ck(p[i]!==R(p[i]),"pal");if(i)ck(F(p[i-1])===p[i],"step");columns+=p[i].toString().length}
 const old=p[7],d=old.toString().split("").reverse().map(Number),L=d.length;
 const set=(i,delta)=>{const j=L-1-i;ck(i<j,"fold");const a=d[i]+delta,b=d[j]-delta;ck(a>=0&&a<=9&&b>=0&&b<=9,"digit");d[i]=a;d[j]=b};
 for(const [b,sign] of strips)for(let o=3;o<s;o++)set(b*s+o,9*sign);
 for(const [b,o,v] of marks)set(b*s+o,v);
 const w=BigInt(d.reverse().join(""));
 ck(w.toString().length===L,"repick width");ck(F(w)===F(old),"same next");ck(w!==R(w),"repick pal");ck(F(w)!==R(F(w)),"common palindrome");ck(w%H===0n,"rank");
 ck(old%H===(H-242n*(X-1n))%H,"old residue");
 let Q=0n;const coeff=[-66,171,-66,-769,-436,-835,-260,-835,-193,-1011,747,-841,747,-1781,577,-1847,753,-1847,820,-2023,1760,-1853,1760,-1793,1589,-1859,1765,-1859,1832,-2035,1772,-1864,1772,-1298,996,-1364,1072,-1364,1138,-1540,572,-764,572,-1198,-203,-1264,-127,-1264,-61,-1440,373,-665,373,-1099,-402,-1165,-326,-1165,-260,-1341,176,-566,176,0];for(let a of [...coeff].reverse())Q=Q*X+BigInt(a);
 ck(w===Q*H,"quotient polynomial");cases++;columns+=2*L;
}
console.log("PASS",cases,columns,"digits");
