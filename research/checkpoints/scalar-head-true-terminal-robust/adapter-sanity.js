'use strict';
const assert=require('node:assert/strict');
const Q=19,H=18,Z=11,N=H*Z*Q*Q;
const id=(h,z,a,b)=>(((h-1)*Z+z+1)*Q+a)*Q+b;
function decode(i){let b=i%Q;i=(i-b)/Q;let a=i%Q;i=(i-a)/Q;let z=i%Z-1,h=(i-(z+1))/Z+1;return {h,z,a,b}}
const rev=n=>BigInt(String(n).split('').reverse().join(''));
function terminal(z,a,b,l){
 let L=[l,Math.floor((a+l)/10)];L.push(Math.floor((b+L[1])/10));
 let high=[0,0,z<0?L[2]:Math.floor((2*z+L[2])/10)];
 high[1]=Math.floor((b+high[2])/10);high[0]=Math.floor((a+high[1])/10);
 let q=[a,b],d=q.map((v,i)=>v+L[i]-10*L[i+1]),e=q.map((v,i)=>v+high[i+1]-10*high[i]);
 let c=z<0?-1:2*z+L[2]-10*high[2];
 return {d,e,c}
}
let rng=123456,cases=0;for(let k=0;k<1000;k++){
 rng=(Math.imul(rng,1664525)+1013904223)>>>0;let w=8+(rng%7),d=[];for(let i=0;i<w;i++){rng=(Math.imul(rng,1664525)+1013904223)>>>0;d.push(i===w-1?1+rng%9:rng%10)}
 let n=BigInt(d.slice().reverse().join('')),rr=rev(n),nn=n+rr,cs=[0],out=[];
 for(let i=0;i<w;i++){let z=d[i]+d[w-1-i]+cs[i];out.push(z%10);cs.push(Math.floor(z/10))}
 if(cs.at(-1))out.push(1);assert.equal(BigInt(out.slice().reverse().join('')),nn);
 let m=Math.floor(w/2),q=i=>d[i]+d[w-1-i],h=q(0),z=w%2?d[m]:-1,a=q(m-2),b=q(m-1),l=cs[m-2],u=cs[w-1],g=cs[w],{d:dl,e:eh,c}=terminal(z,a,b,l);
 assert.equal(dl[0],out[m-2]);assert.equal(dl[1],out[m-1]);assert.equal(eh[0],out[w-1-(m-2)]);assert.equal(eh[1],out[w-1-(m-1)]);
 let no=out.length,mm=Math.floor(no/2),qq=i=>out[i]+out[no-1-i],nh=g?1+h%10:2*h+u;
 assert.equal(nh,qq(0));let aa,bb,zz,tm;
 if(!g){aa=dl[0]+eh[0];bb=dl[1]+eh[1];zz=c;tm=dl.some((x,i)=>x!==eh[i])}
 else if(z>=0){aa=dl[1]+eh[0];bb=c+eh[1];zz=-1;tm=dl[1]!==eh[0]||c!==eh[1]}
 else {let p=out[w-1-(m-3)];aa=dl[0]+p;bb=dl[1]+eh[0];zz=eh[1];tm=dl[0]!==p||dl[1]!==eh[0]}
 assert.equal(aa,qq(mm-2));assert.equal(bb,qq(mm-1));assert.equal(zz,no%2?out[mm]:-1);
 if((g?h%10!==1:u!==0)||tm)assert(nn!==rev(nn));cases++;
}
console.log(JSON.stringify({cases,scope:'deterministic actual literal width8..14 adapter sanity; general proof in README'}));