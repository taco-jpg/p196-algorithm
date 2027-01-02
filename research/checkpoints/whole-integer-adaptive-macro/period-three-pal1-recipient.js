// Exact original decimal replay of the existing B+A macro and its static Pal1 recipient.
// No horizon beyond the already verified B+A clock count, except the shared next.
const rev=n=>BigInt([...String(n)].reverse().join(""));
const f=n=>n+rev(n);
const raw=n=>{const d=[...String(n)].map(Number),m=Math.floor(d.length/2);
  return {q:d.slice(0,m).map((x,i)=>x+d[d.length-1-i]),c:d.length%2?2*d[m]:null};};
const rep=(a,t)=>Array.from({length:t},()=>a).flat();
const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
const ok=(b,m)=>{if(!b)throw Error(m)};
let cases=[];
for(const t of [3,4,5,6,8,9,14,20,31,50,100,200]){
  const q=[1,4,7,...rep([5,10,12],t),3,9,11,1];
  const hi=q.map(x=>Math.min(9,x)),lo=q.map((x,i)=>x-hi[i]).reverse();
  let n=BigInt(hi.concat(lo).join("")), clock="";
  ok(same(raw(n),{q,c:null}),"source raw");
  const W=6*t+14;
  ok(String(n).length===W,"source width");
  for(let i=0;i<9;i++){
    ok(n!==rev(n),"unsafe before macro");
    const m=f(n);
    clock+=String(m).length===String(n).length?"F":"G";
    n=m;
  }
  ok(clock==="FFFGGFFFG","actual calendar");
  const Q=[1,4,5,6,6,8,7,8,7,...rep([2,9,7],t-3),5,14,16,9,4,6,12,8];
  const X="132426170"+"270".repeat(t-3)+"59722480";
  const P=BigInt(X+[...X].reverse().join(""));
  const alias=10n*P;
  ok(String(n).length===W+3&&String(alias).length===W+3,"true endpoint widths");
  ok(same(raw(n),{q:Q,c:0})&&same(raw(alias),{q:Q,c:0}),"actual samefold");
  ok(n!==rev(n)&&alias!==rev(alias),"source safety");
  ok(f(n)===f(alias)&&f(alias)===11n*P,"exact common future");
  ok(f(n)!==rev(f(n)),"common future nonpal");
  cases.push({t,width:W+3,clock});
}
console.log(JSON.stringify({result:"PASS",cases}));
