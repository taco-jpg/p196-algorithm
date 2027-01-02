'use strict';
// Local relation audit and named literal examples. No cap/depth search.
const assert=(p,msg)=>{if(!p)throw Error(msg)};
const bits=[0,1], carries=(q,a,b)=>0<=q+a-10*b&&q+a-10*b<=9;
let pairCount=0,edgeCount=0;
for(let x=0;x<=9;x++)for(let y=0;y<=9;y++)for(const l of bits)for(const h of bits)for(const L of bits)for(const H of bits){
 const q=x+9*h;
 const physical=q>=0&&q<=18&&y===q-9*L&&carries(q,l,L)&&carries(q,H,h);
 const grammar=(x===y&&x>=1&&x<=8&&L===h)||
   (x===0&&y===9&&l===0&&h===1&&L===0&&H===1)||
   (x===9&&y===0&&l===1&&h===0&&L===1&&H===0)||
   (x===0&&y===0&&((h===0&&L===0)||(l===1&&h===1&&L===1&&H===1)))||
   (x===9&&y===9&&((l===0&&h===0&&L===0&&H===0)||(h===1&&L===1)));
 assert(physical===grammar,'pair mismatch');pairCount++;if(physical)edgeCount++;
 if(physical&&l===0&&h===1)assert(y>0,'leading zero');
}
let centerCount=0;
for(let x=0;x<=9;x++)for(const l of bits)for(const h of bits){
 const q=x+9*h;
 assert((q>=0&&q<=18&&q%2===0&&carries(q,l,h))===(x%2===h),'center');
 centerCount++;
}
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const step=n=>n+rev(n);
const digs=n=>String(n).split('').reverse().map(Number);
const val=a=>BigInt(a.slice().reverse().join(''));
function check(n){
 const a=digs(n),m=a.length,q=a.map((x,i)=>x+a[m-1-i]),e=[0];
 q.forEach(x=>e.push(Math.floor((x+e.at(-1))/10)));
 assert(e.at(-1)===1,'selected n growth');
 const d=q.map((x,i)=>x-9*e[m-i]);
 assert(d.every(x=>x>=0&&x<=9)&&d.at(-1)>0,'true reduced width');
 const D=val(d), y=step(n), yy=step(y);
 assert(String(y).length===m+1&&yy===11n*D,'original arithmetic');
 let c=0,C=0,slips=0;
 for(let i=0;i<m;i++){
  c=Math.floor((d[i]+(i?d[i-1]:0)+c)/10); C+=c;
  const j=m-1-i;
  if(d[i]===9&&d[j]===0){
   slips++;
   assert(i>0&&d[i-1]>0&&c===1,'asymmetric9 own carry');
  }
 }
 assert(C>=slips&&(yy===rev(yy))===(C===0),'literal hit/count');
 return {n:String(n),y:String(y),D:String(D),next:String(yy),C,slips};
}
const cases=[5n,99n,887n,891n,1089n,9099n,59n,605n].map(check);
assert(step(891n)===1089n&&step(step(59n))===605n,'actual consecutive growth-linked roots');
if(typeof console!=='undefined')console.log(JSON.stringify({pairCount,edgeCount,centerCount,cases}));
