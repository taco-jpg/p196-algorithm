"use strict";
// Only the two complete width-32 targets from Lean source blob
// 0a7f3781fce0f0c0c12c2c2706ff04bf2acaad71 are searched.
// One representative is retained per carry state; this is not a count
// or classification of all predecessors. Lean certification is separate.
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

function inverseFixedWord(q) {
  if(q.length!==32 || q.some((v,i)=>v!==q[31-i])) throw new Error("Expected a symmetric width-32 word.");
  let frontier = new Map([["0,0",{low:0,high:0,half:[],ports:[[0,0]]}]]);
  const layers=[{position:0,states:[...frontier.keys()]}];
  for(let i=0;i<16;i++) {
    const next=new Map();
    for(const item of frontier.values()) {
      for(let p=0;p<=18;p++) {
        if(i===0 && p===0) continue;
        const lowNext=Math.floor((p+item.low)/10);
        for(let highNext=0;highNext<=1;highNext++) {
          if(item.high!==Math.floor((p+highNext)/10)) continue;
          const emission=2*p+item.low+highNext-10*(lowNext+item.high);
          if(emission!==q[i]) continue;
          const key=lowNext+","+highNext;
          if(!next.has(key)) next.set(key,{low:lowNext,high:highNext,
            half:[...item.half,p],ports:[...item.ports,[lowNext,highNext]]});
        }
      }
    }
    frontier=next;
    layers.push({position:i+1,states:[...frontier.keys()]});
  }
  const finishes=[...frontier.values()].filter(s=>s.low===s.high);
  return {q,layers,finishes:finishes.map(s=>({...s,p:[...s.half,...s.half.slice().reverse()]}))};
}
const originalRows=[[[9,9,10,9,9,9,4,5,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,2,5,4,9,9,9,10,9,9],[10,9,0,0,9,9,14,9,7,9,14,14,14,14,14,14,14,14,14,14,14,14,14,9,7,9,14,9,9,0,0,9,10],[1,0,10,0,10,9,4,4,17,17,4,10,10,10,10,10,10,10,10,10,10,10,10,4,17,17,4,4,9,10,0,10,0,1],[2,1,0,2,0,9,9,9,15,15,10,1,2,2,2,2,2,2,2,2,2,2,1,10,15,15,9,9,9,0,2,0,1,2],[4,2,0,4,1,9,9,9,11,12,1,3,4,4,4,4,4,4,4,4,4,4,3,1,12,11,9,9,9,1,4,0,2,4],[8,4,0,8,3,9,9,9,3,5,3,6,8,8,8,8,8,8,8,8,8,8,6,3,5,3,9,9,9,3,8,0,4,8]],[[9,9,10,9,9,9,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,9,9,10,9,9],[10,9,0,0,9,9,17,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,17,9,9,0,0,9,10],[1,0,10,0,10,9,7,15,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,15,7,9,10,0,10,0,1],[2,1,0,2,0,9,16,10,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,10,16,9,0,2,0,1,2],[4,2,0,4,1,9,13,2,11,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,11,2,13,9,1,4,0,2,4],[8,4,0,8,3,9,6,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,6,6,9,3,8,0,4,8]]];
const searchResults=originalRows.map((rows,a)=>({marker:a===0?4:7,...inverseFixedWord(rows[0])}));
const controls=searchResults.map((result,a)=>{
  const inverse=result.finishes.find(s=>s.low===0&&s.high===0)??result.finishes[0];
  if(!inverse) throw new Error("No inverse witness for one fixed target.");
  const p=inverse.p;
  let numeric=null;
  outer:for(let b=0;b<=9;b++)for(let c=0;c<=3;c++){
    const d=p.map((v,i)=>i<16?Math.max(v-9,0):Math.min(v,9));
    d[0]+=1;d[31]-=1;d[1]+=b;d[30]-=b;d[2]+=c;d[29]-=c;
    if(d.some(v=>v<0||v>9)||d[31]===0)continue;
    let n=0n,pow=1n;
    for(const digit of d){n+=BigInt(digit)*pow;pow*=10n;}
    if(n%11n===0n){numeric={n:n.toString(),digits:d,pair_shifts:[1,b,c]};break outer;}
  }
  if(!numeric)throw new Error("No requested realization within the fixed three-pair split.");
  let n=BigInt(numeric.n);
  const orbit=[],palindrome_flags=[];
  for(let t=0;t<=7;t++){
    orbit.push(n.toString());
    const reversed=BigInt(n.toString().split("").reverse().join(""));
    palindrome_flags.push(n===reversed);n+=reversed;
  }
  const rows=[p,...originalRows[a]],carries=[],transitions=[];
  for(let t=0;t<6;t++){
    const r=nextPair(rows[t]);carries.push(r.carry);
    transitions.push(JSON.stringify(r.q)===JSON.stringify(rows[t+1]));
  }
  return {marker:result.marker,selected_inverse:inverse,numeric,rows,
    widths:rows.map(q=>q.length),carries,transitions,orbit,palindrome_flags};
});
console.log(JSON.stringify({schema:"p196-two-fixed-controls-one-inverse-v1",
  status:"Computational evidence only; Lean acceptance is a separate gate.",
  scope:"One nongrowing inverse of each of two exact width-32 paired words; no further inverse layer.",
  original_control_source:"0a7f3781fce0f0c0c12c2c2706ff04bf2acaad71",
  searchResults,controls},null,2));
