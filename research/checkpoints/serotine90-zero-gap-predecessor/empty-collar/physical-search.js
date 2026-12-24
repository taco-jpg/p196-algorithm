"use strict";
// Exact decimal folded-word search; no native proof acceptance is claimed.
function nextPair(q) {
  let c=0;
  const digits=[];
  for(const a of q) {
    const v=a+c;
    digits.push(v%10);
    c=Math.floor(v/10);
  }
  const carry=c;
  if(c!==0) digits.push(c);
  const L=digits.length;
  return {carry, q:digits.map((a,i)=>a+digits[L-1-i])};
}
function trial(half) {
  let q=[...half,...half.slice().reverse()];
  const states=[q];
  const carries=[];
  for(let t=0;t<5;t++) {
    const r=nextPair(q);
    carries.push(r.carry);
    q=r.q;
    states.push(q);
  }
  return {half, carries, widths:states.map(q=>q.length), states,
    ok:carries.join(",")==="1,1,0,0,0" && q.every(a=>a<=9)};
}
function search() {
  const found={};
  const counts={};
  for(let x=0;x<=8;x++) {
    let tested=0, result=null;
    outer: for(let a=0;a<=18;a++)
      for(let b=0;b<=18;b++)
        for(let c=0;c<=18;c++) {
          const r=trial([9,9,10,9,9,x,a,b,...Array(7).fill(c)]);
          tested++;
          if(r.ok) {result=r;break outer;}
        }
    counts[x]=tested;
    if(result) found[x]=result;
  }
  return {width:30,pattern:"[9,9,10,9,9,x,a,b,c,c,c,c,c,c,c] ++ reverse", counts,found};
}

function extendedSearch(initial) {
  const extra = {pattern:"[9,9,10,9,9,x,a,b,c,d,d,d,d,d,d] ++ reverse",
    counts:{},found:{}};
  for (const x of [0,1,2,3,4,5,6,7,8].filter(x=>!initial.found[x])) {
    let tested=0,hit=null;
    outer: for(let a=0;a<=18;a++)
      for(let b=0;b<=18;b++)
        for(let c=0;c<=18;c++)
          for(let d=0;d<=18;d++) {
            const r=trial([9,9,10,9,9,x,a,b,c,...Array(6).fill(d)]);
            tested++;
            if(r.ok) {hit=r;break outer;}
          }
    extra.counts[x]=tested;
    if(hit)extra.found[x]=hit;
  }
  return extra;
}
const initial = search();
const extra = extendedSearch(initial);
console.log(JSON.stringify({schema:"p196-empty-collar-physical-search-v1",
  status:"Computational evidence only; bounded failures do not prove nonexistence.",
  initial,extra},null,2));
