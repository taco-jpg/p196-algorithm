const assert = require('node:assert/strict');
// Exact outer two-pair projection of decimal reverse-add.
function step(A,B,h2) {
  const q=A.map((x,i)=>x+B[i]), l1=+(q[0]>=10), l2=+(q[1]+l1>=10);
  const h1=+(q[1]+h2>=10), g=+(q[0]+h1>=10);
  return {g,C:[q[0]+h1-10*g,q[1]+h2-10*h1],D:[q[0]-10*l1,q[1]+l1-10*l2]};
}
// Verify adapter directly using full literal widths, actual low-to-high carries.
let sanity=0;
for(let n=1000;n<10000;n++) {
  let x=String(n).split('').map(Number),r=x.slice().reverse(),carry=0, out=[],ci=[0];
  for(let i=0;i<x.length;i++){let q=x[i]+r[i]+carry;out.push(q%10);carry=Math.floor(q/10);ci.push(carry)}
  let z=step(x.slice(0,2),r.slice(0,2),ci[x.length-2]);
  assert.equal(z.g,carry);assert.deepEqual(z.D,out.slice(0,2));assert.deepEqual(z.C,out.slice(-2).reverse());
  assert.equal(BigInt(n)+BigInt(r.join('')),BigInt((carry?[carry]:[]).concat(out.reverse()).join('')));sanity++;
}
const states=[],edges=[];
for(let a=0;a<=9;a++)for(let b=0;b<=9;b++) for(let u of [a,(a+9)%10]) for(let v of [a,(a+9)%10]) states.push([a,b,u,v]);
for(let [a,b,u,v] of states){
  const Q=[{A:[1,a],B:[u,v],f:0}];
  for(let {A,B,f} of Q)for(let h2 of [0,1]){
    const {g,C,D}=step(A,B,h2);
    if(g){
      if(C[0]===a&&C[1]===b&&D[1]===u&&[a,(a+9)%10].includes(D[0]))
        edges.push({s:[a,b,u,v].join(','),t:[a,b,D[0],u].join(','),f});
    } else if(f<4) Q.push({A:C,B:D,f:f+1});
  }
}
let S=new Set(states.map(x=>x.join(','))), rounds=[S.size];
while(true){let T=new Set(edges.filter(e=>S.has(e.s)&&S.has(e.t)).map(e=>e.s));rounds.push(T.size);if(T.size===S.size)break;S=T}
assert.equal(S.size,0);
console.log(JSON.stringify({sanity,states:states.length,edges:edges.length,rounds,edgeList:edges}));
