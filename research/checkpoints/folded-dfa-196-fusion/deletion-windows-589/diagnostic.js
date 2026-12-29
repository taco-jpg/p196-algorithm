"use strict";
// Standalone JavaScript. Run with node diagnostic.js.
const {step,bad,death,del,orbit,graph}=(()=>{
const step=w=>{const n=w.length,d=[];let c=0;for(let i=0;i<n;i++){let a=w[i]+c;c=+(a>9);d.push(a-c*10)}if(c)d.push(1);return d.map((a,i)=>a+d[d.length-1-i])};
const bad=w=>w[0]>0&&(w.every(a=>a<=9)||w[0]==11&&w.every(a=>a==0||a==11));
const death=(w,h=100)=>{if(w.length==0||w[0]==0)return null;for(let r=0;r<=h;r++){if(bad(w))return r;w=step(w)}return null};
const del=(w,i,j)=>w.slice(0,i).concat(w.slice(j,w.length-j),w.slice(w.length-i));
const orbit=(n)=>{let w=[7,18,7],res=[w];for(let i=0;i<n;i++){w=step(w);res.push(w)}return res};
const graph=(w,h=60,m=1,maxwidth=1e6)=>{let k=w.length>>1,E=[],adj=Array.from({length:k+1},()=>[]),clique=[[]];for(let i=m;i<k;i++)for(let j=i+1;j<=k;j++)if(w.length-2*(j-i)<=maxwidth){let d=death(del(w,i,j),h);if(d!=null){adj[i].push(j);E.push([i,j,d])}}function extend(xs,ps){if(xs.length>clique[0].length)clique=[xs];else if(xs.length==clique[0].length)clique.push(xs);for(let i of ps)if(xs.length+ps.length>=clique[0].length)extend(xs.concat(i),adj[i].filter(j=>ps.includes(j)))}extend([],Array.from({length:k+1-m},(_,i)=>i+m));return {E,clique}};return {step,bad,death,del,orbit,graph}})();
function check(b){if(!b) throw Error("replay mismatch")}
const add=n=>n+BigInt(String(n).split("").reverse().join(""));
const fold=n=>Array.from(String(n),(d,i)=>Number(d)+Number(String(n)[String(n).length-1-i]));
const same=(a,b)=>a.join(",")==b.join(",");
function actualDelay(w,h){
  check(w.length>0&&w[0]>0);
  let a=w.slice(0,w.length>>1).map(x=>Math.min(9,x));
  let b=w.slice(0,w.length>>1).reverse().map(x=>Math.max(0,x-9));
  let n=BigInt(a.concat(w.length%2?[w[w.length>>1]/2]:[],b).join(""));
  for(let j=0;j<=h;j++){
    check(same(fold(n),w));
    n=add(n);
    let pal=String(n)==String(n).split("").reverse().join("");
    check(pal==bad(w));
    if(pal)return j;
    w=step(w);
  }
  return null;
}
const rows=orbit(190);
let n=196n;
for(let w of rows){
  check(same(fold(n),w));n=add(n);
}
let largest=0,at=[];
for(let t=0;t<rows.length;t++){
  let {clique}=graph(rows[t],40,0);
  let size=clique[0].length;
  if(size>largest){largest=size;at=[]}
  if(size==largest)at.push(t);
}
check(largest==5&&same(at,[14,17,19,21]));
const w=rows[23];
function gap(x){return del(w,x[0],x[1])}
function list(a){
  let facts=[];
  for(let i=a;i<a+3;i++)for(let j=i+1;j<=a+3;j++){
    let t=gap([i,j]),d=actualDelay(t,40);
    check(d===death(t,40));
    facts.push([i,j,d]);
  }
  return facts;
}
const left=list(0),right=list(3),mixed=[];
for(let a of left)for(let b of right){
  if(a[2]===null&&b[2]===null){
    let t=del(gap(b),a[0],a[1]),d=actualDelay(t,40);
    check(d!==null&&d===death(t,40));
    mixed.push([a.slice(0,2),b.slice(0,2),d]);
  }
}
check(mixed.length==3&&same(mixed.map(x=>x[2]),[7,15,7]));
console.log(JSON.stringify({rows:rows.length,lastTime:190,badHorizon:40,largest,at,
  t23:{pairs:w.slice(0,6),center:null,left,right,mixed}},null,2));
