'use strict';
const assert=require('node:assert/strict');
// (L,H,Z,LF,HF) by phase and spatial position, from exact cyclic body carries.
const P=[
 [[1,0,9,0,1],[0,1,1,1,1],[0,1,0,1,0],[1,0,8,0,0]],
 [[1,0,7,1,0],[0,0,1,1,0],[0,1,2,0,1],[1,1,8,0,1]],
 [[1,0,2,0,0],[1,0,9,0,1],[0,1,7,1,1],[0,1,0,1,0]],
 [[0,0,5,0,1],[0,1,6,1,0],[1,1,4,1,0],[1,0,3,0,1]]
];
const digit=x=>0<=x&&x<=9;
function edges(j,t){
 let es=[],[L,H,Z,LF,HF]=P[t][j];
 for(let q1=0;q1<=18;q1++)for(let h1=0;h1<2;h1++)for(let h2=0;h2<2;h2++)for(let v=0;v<2;v++){
 let B=q1+h2-10*h1,r1=(q1+1)%10+7+h1,C=r1+v-10;if(!digit(B)||!digit(C))continue;
 let l2=Math.floor((q1+1)/10),lf2=Math.floor(r1/10),q2=Z-H+10*h2;
 if(q2<0||q2>18||Math.floor((q2+l2)/10)!==L)continue;
 let r2=(q2+l2)%10+B,C2=r2+HF-10*v;if(!digit(C2)||Math.floor((r2+lf2)/10)!==LF)continue;
 es.push({from:[q1,q2],to:[r1%10+C,(r2+lf2)%10+C2]});
 }return es;
}
const expected=[[8,15,8,4],[1,3,8,11],[8,12,13,9],[0,2,8,6]];
let got=[];
for(let j=0;j<4;j++){let es=[0,1,2,3].map(t=>edges(j,t));assert(!es[0].some(a=>es[1].some(b=>a.to[0]===b.from[0]&&a.to[1]===b.from[1])));got.push(es.map(x=>x.length))}
assert.deepEqual(got,expected);console.log(JSON.stringify({result:'PASS',offsets:4,edgeCounts:got}));
