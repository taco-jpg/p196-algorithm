'use strict';
const assert=require('node:assert/strict');
const q=[[0,9,18,9],[1,1,17,17],[9,6,9,12],[5,13,13,5]],
 r=[[10,10,8,8],[9,2,9,16],[2,16,16,2],[10,9,8,9]];
function normalize(a){
 let all=[];
 for(let l0=0;l0<2;l0++)for(let h0=0;h0<2;h0++){
 let l=[l0],h=Array(5);h[4]=h0;
 for(let i=0;i<4;i++)l.push(Math.floor((a[i]+l[i])/10));
 for(let i=3;i>=0;i--)h[i]=Math.floor((a[i]+h[i+1])/10);
 if(l[4]===l0&&h[0]===h0)all.push({l:l.slice(0,4),h:h.slice(0,4),L:a.map((x,i)=>(x+l[i])%10),H:a.map((x,i)=>(x+h[i+1])%10)});
 } assert.equal(all.length,1);return all[0];
}
const body=q.map((a,t)=>({g:normalize(a),f:normalize(r[t])}));
for(let t=0;t<4;t++){let {g,f}=body[t];assert.deepEqual(g.L.map((x,j)=>x+g.H[(j+3)%4]),r[t]);assert.deepEqual(f.L.map((x,j)=>x+f.H[j]),q[(t+1)%4]);}
const oldQ=[0,11,17,14],oldG=[0,1,1,1],oldF=[0,0,1,1],digit=x=>0<=x&&x<=9;
function edges(rot,j,t){
 let es=[],{g,f}=body[(t+rot)%4];
 for(let q3=0;q3<=18;q3++)for(let h3=0;h3<2;h3++)for(let h4=0;h4<2;h4++)for(let v=0;v<2;v++){
 let z3=oldQ[t]+h3-10*oldG[t],B3=q3+h4-10*h3;if(!digit(z3)||!digit(B3))continue;
 let l4=Math.floor((q3+oldG[t])/10),r3=(q3+oldG[t])%10+z3,C3=r3+v-10*oldF[t];if(!digit(C3))continue;
 let q3n=(r3+oldF[t])%10+C3,lf4=Math.floor((r3+oldF[t])/10);
 let q4=g.H[(j+3)%4]-g.h[j]+10*h4;
 if(q4<0||q4>18||Math.floor((q4+l4)/10)!==g.l[j])continue;
 let r4=(q4+l4)%10+B3,C4=r4+f.h[j]-10*v;if(!digit(C4)||Math.floor((r4+lf4)/10)!==f.l[j])continue;
 let q4n=(r4+lf4)%10+C4;es.push({from:[q3,q4],to:[q3n,q4n]});
 }return es;
}
const expected=[[9,10,8,0,0,0],[0,1,8,9,0,0],[9,15,13,9,0,0],[1,4,8,0,0,2],[14,14,4,5,0,0],[0,8,11,1,0,0],[17,7,9,5,0,0],[3,7,6,0,2,0],[13,9,8,11,0,2],[9,5,1,3,1,0],[10,2,8,6,0,0],[9,12,0,0,0,0],[9,8,15,2,2,0],[8,1,3,5,0,0],[6,7,12,11,0,0],[11,2,0,5,0,0]];
let got=[];
for(let rot=0;rot<4;rot++)for(let j=0;j<4;j++){
 let es=[0,1,2,3].map(t=>edges(rot,j,t));
 let compat=[0,1].map(t=>es[t].filter(e=>es[t+1].some(f=>e.to[0]===f.from[0]&&e.to[1]===f.from[1])).length);
 assert(compat[0]===0||compat[1]===0);got.push(es.map(x=>x.length).concat(compat));
}
assert.deepEqual(got,expected);console.log(JSON.stringify({result:'PASS',rotations:got.length,rows:got}));
