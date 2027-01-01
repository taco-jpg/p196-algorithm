'use strict';
const assert=(x,m)=>{if(!x)throw Error(m)};
function prefixes(qs,mode){let states=[{p:mode===0?[0,0,0,1,1]:[0,1,0,0,1],out:[]}];for(let q of qs){let ns=[];for(let {p,out} of states){let [l,h,L,H,d]=p;for(let s=0;s<2;s++){if(Math.floor((q+s)/10)!==h)continue;let u=(q+l)%10,v=(q+s)%10,ln=Math.floor((q+l)/10),r=mode===0?u+v:u+d;for(let t=0;t<2;t++){if(Math.floor((r+t)/10)!==H)continue;let U=(r+L)%10,V=(r+t)%10,o=mode===0?U+d:U+V;ns.push({p:[ln,s,Math.floor((r+L)/10),t,mode===0?V:v],out:[...out,o]})}}}states=ns}return new Set(states.map(x=>x.out.join(",")))}
function graph(head){let mode=head>=17?1:0, cache=new Map(),V=[],E=[];for(let q1=0;q1<=18;q1++)for(let q2=0;q2<=18;q2++)cache.set(q1*19+q2,prefixes([head,q1,q2],mode));let key=(a,b)=>a.reduce((z,x)=>10*z+x,0)*1000+b.reduce((z,x)=>10*z+x,0);let decode=z=>[Math.floor(z/1000),z%1000].map(x=>[Math.floor(x/100),Math.floor(x/10)%10,x%10]);let ins=(a,p,d)=>[...a.slice(0,p),d,...a.slice(p)].slice(0,3);
for(let a0=1;a0<=9;a0++){let b0=head-a0;if(b0<0||b0>9)continue;for(let a1=0;a1<=9;a1++)for(let a2=0;a2<=9;a2++)for(let b1=0;b1<=9;b1++)for(let b2=0;b2<=9;b2++){
 let a=[a0,a1,a2],b=[b0,b1,b2],z=key(a,b);V.push(z);
 let outs=cache.get((a1+b1)*19+a2+b2);if(!outs.size)continue;
 for(let side=0;side<2;side++)for(let p=0;p<3;p++)for(let d of [0,9]){if(side===0&&p===0&&!d)continue;let aa=side===0?ins(a,p,d):a,bb=side===1?ins(b,p,d):b;if(aa[0]+bb[0]!==head)continue;let qn=aa.map((x,i)=>x+bb[i]).join(",");if(!outs.has(qn))continue;E.push([z,key(aa,bb),side,p,d])}
}}
let S=new Set(V),sizes=[S.size];while(true){let T=new Set(E.filter(e=>S.has(e[0])&&S.has(e[1])).map(e=>e[0]));if(T.size===S.size)break;S=T;sizes.push(S.size)}
let el=E.filter(e=>S.has(e[0])&&S.has(e[1]));return {head,v:V.length,e:E.length,live:S.size,el:el.length,sizes,examples:el.slice(0,20).map(e=>[decode(e[0]),decode(e[1]),...e.slice(2)]),data:{V,E,live:[...S]}}}

for(let [head,v,e,s] of [[8,80000,4219,[80000,3616,80,0]],[9,90000,1406,[90000,1296,0]],[17,20000,854,[20000,700,76,0]],[18,10000,52,[10000,26,0]]]){
 // The four stationary first-three impossibilities in both true macro orders.
 let mode=head>=17?1:0;
 let paths=0;
 for(let q1=0;q1<=18;q1++)for(let q2=0;q2<=18;q2++)
   if(prefixes([head,q1,q2],mode).has([head,q1,q2].join(",")))paths++;
 assert(paths===0,"stationary first-three");
 let x=graph(head);
 assert(x.v===v&&x.e===e&&x.live===0&&x.sizes.join(",")===s.join(","),"near-end cap graph counts");
 console.log("PASS head",head,"states",v,"arcs",e,"live layers",x.sizes.join(","));
}
function R(n){return BigInt(String(n).split("").reverse().join(""))}
function F(n){return n+R(n)}
function raw(n){let s=String(n);return Array.from({length:Math.floor(s.length/2)},(_,i)=>+s[i]+ +s[s.length-1-i])}
let x=123456789,tests=0;
for(let i=0;i<20000;i++){
 x=(Math.imul(1664525,x)+1013904223)>>>0;
 let n=1000000n+BigInt(x%8999999),n1=F(n),n2=F(n1);
 let g1=String(n1).length-String(n).length,g2=String(n2).length-String(n1).length;
 if(g1+g2!==1)continue;
 let q=raw(n).slice(0,3),o=raw(n2).slice(0,3);
 assert(prefixes(q,g1?1:0).has(o.join(",")),"actual two-clock prefix");
 tests++;
}
console.log("PASS literal two-clock prefix diagnostics",tests);
