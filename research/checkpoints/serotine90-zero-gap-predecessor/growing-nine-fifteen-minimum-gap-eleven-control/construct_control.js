"use strict";
// Direct construction and full forward checks only; no inverse or orbit census.
function constructControl() {
  const halfA=[6,12,14,6,9,9,9,9,9,9,9,9,9,9,9,9,14,10,12,10,9,14,3,6];
  const halfB=[13,5,9,14,9,9,9,9,9,9,9,9,9,9,9,9,9,2,6,2,0,9,7,12];
  const halfP=[4,9,15,4,4,9,9,9,9,9,9,9,9,9,9,9,9,12,8,8,2,9,16,10];
  const blocks={a:[12,4,4,17,4,4],b:[4,9,9,14,9,9],p:[14,14,9,4,4,9]};
  const grow=(h,block)=>h.slice(0,6).concat(Array.from({length:5},()=>block).flat(),h.slice(6));
  const odd=h=>h.concat(h.slice(0,-1).reverse());
  const even=h=>h.concat(h.slice().reverse());
  const a=odd(grow(halfA,blocks.a));
  const b=odd(grow(halfB,blocks.b));
  const p=even(grow(halfP,blocks.p));
  function advance(q) {
    const carries=[0],output=[];
    for(const x of q){const s=x+carries[carries.length-1];output.push(s%10);carries.push(Math.floor(s/10));}
    const terminal=carries[q.length],digits=terminal?output.concat([terminal]):output;
    return {carries,terminal,output,digits,width:digits.length,
      next:digits.map((x,i)=>x+digits[digits.length-1-i])};
  }
  const equal=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const require=(b,msg)=>{if(!b)throw new Error(msg);};
  const value=q=>q.reduceRight((v,x)=>10n*v+BigInt(x),0n);
  const admissible=q=>q.length>0&&q[0]>0&&q.every((x,i)=>x<=18&&x===q[q.length-1-i])&&
    (q.length%2===0||q[Math.floor(q.length/2)]%2===0);
  const rows=[a,b,p],edges=[];
  require(equal(advance(a).next,b),"a -> b");
  require(equal(advance(b).next,p),"b -> p");
  while(rows.length<9)rows.push(advance(rows[rows.length-1]).next);
  for(let t=0;t<8;t++)edges.push(advance(rows[t]));
  const seed=Array(a.length).fill(0);
  for(let i=0;i<Math.floor(a.length/2);i++){
    seed[i]=Math.min(9,a[i]);seed[a.length-1-i]=a[i]-seed[i];
  }
  seed[0]=a[0]-1;seed[a.length-1]=1;seed[Math.floor(a.length/2)]=a[Math.floor(a.length/2)]/2;
  const digits=[seed,...edges.map(e=>e.digits)];
  const numbers=digits.map(value);
  require(equal(rows.map(r=>r.length),[107,107,108,108,109,110,110,110,110]),"widths");
  require(equal(edges.map(e=>e.terminal),[0,1,0,1,1,0,0,0]),"clocks");
  require(rows.every(admissible),"all admissible");
  for(let t=0;t<9;t++){
    require(digits[t].length===rows[t].length&&digits[t].at(-1)>0&&digits[t].every(d=>d>=0&&d<=9),"canonical "+t);
    require(equal(digits[t].map((d,i)=>d+digits[t][digits[t].length-1-i]),rows[t]),"representation "+t);
    require(numbers[t]%11n===0n&&numbers[t]%3n!==0n,"numeric moduli "+t);
    require(value(rows[t])%11n===0n&&value(rows[t])%3n!==0n,"pair moduli "+t);
    require(numbers[t]+value(digits[t].slice().reverse())===value(rows[t]),"numeric pair clock "+t);
    if(t<8)require(value(rows[t])===numbers[t+1],"next numeral "+t);
  }
  const T=rows[3],E=rows[5],M=rows[8],j=47,v=54;
  require(equal(T.slice(0,3),[9,9,10])&&T.slice(3,j).every(x=>x===9),"complete target prefix");
  require(equal(T.slice(j,v),[4,17,16,5,9,13,2]),"complete target suffix");
  require(E[j+1]===8&&E.slice(j+2,v).every(x=>x===9)&&E[v]===10,"F8 and first exit10");
  require(M.every(x=>x<=9),"final complete low row");
  require(numbers[0]!==196n,"different explicit seed");
  return {status:"DIRECT_FINITE_ARITHMETIC_NOT_LEAN_ACCEPTANCE",j,v,rows,digits,
    numbers:numbers.map(String),pair_values:rows.map(r=>String(value(r))),edges,
    widths:rows.map(r=>r.length),clocks:edges.map(e=>e.terminal)};
}
const constructedControl=constructControl();
