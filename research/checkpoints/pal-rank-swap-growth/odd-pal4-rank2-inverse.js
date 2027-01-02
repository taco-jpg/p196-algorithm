'use strict';
const assert=require('node:assert/strict');
const initial=[0,0,0,0,0,1,1];
function next([a,b,l,h,L,H,d],out,last=false){
  const E=[];
  for(let z=0;z<10;z++){
    if(last&&z!==b)continue;
    const q=a+z,ln=Math.floor((q+l)/10);
    for(let hn=0;hn<=1;hn++){
      if(Math.floor((q+hn)/10)!==h)continue;
      const u=(q+l)%10+(q+hn)%10,Ln=Math.floor((u+L)/10);
      if((u+L)%10+d!==out)continue;
      for(let Hn=0;Hn<=1;Hn++)
        if(Math.floor((u+Hn)/10)===H)E.push([b,z,ln,hn,Ln,Hn,(u+Hn)%10]);
    }
  }
  return E;
}
const adv=(S,q,last=false)=>S.flatMap(x=>next(x,q,last));
const walk=(S,word)=>word.reduce((x,q)=>adv(x,q),S);
const odd=(S,c)=>S.some(([a,b,l,h,L,H,d])=>l===h&&L===H&&2*d===c);
const even=(S,q)=>S.some(([a,b,l,h,L,H,d])=>{
  const c=2*a;
  if(Math.floor((c+l)/10)!==h)return false;
  const u=2*((c+l)%10);
  return Math.floor((u+L)/10)===H&&(u+L)%10+d===q;
});
const S0=walk([initial],[1,9,17]),S1=walk(S0,[18,18]);
assert.equal(S0.length,2);assert.equal(S1.length,2);
assert.deepEqual(walk(S1,[18,18]),S0);
const results=[];
for(const S of [S0,S1]){
  const pre=walk(S,[15,8,6]),mid=adv(pre,12);
  assert.equal(odd(adv(pre,12,true),16),false); // ell=5
  assert.equal(even(mid,17),false);           // ell=6
  assert.equal(odd(adv(mid,17,true),18),false);// ell=7
  assert.deepEqual(adv(mid,17),[]);          // every ell>=8
  results.push({states:S,pre,mid,terminals:0});
}
console.log(JSON.stringify({status:'PASS',outerPeriod:2,results,scope:'rank2 Pal5 FG inverse of Q only'}));
