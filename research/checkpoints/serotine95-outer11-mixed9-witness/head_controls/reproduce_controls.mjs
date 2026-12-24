/* Reproduce the two actual finite witness searches. No claim of exhaustiveness beyond the reported widths. */
function transition(q) {
  let c=0; const digits=[];
  for(const x of q) { const s=x+c; digits.push(s%10); c=Math.floor(s/10); }
  if(c) digits.push(c);
  return {q:digits.map((x,i)=>x+digits[digits.length-1-i]),growth:c,digits,
    palindrome:digits.every((x,i)=>x===digits[digits.length-1-i])};
}
function representative(q,requireDiv11) {
  const L=q.length,d=Array(L).fill(0);
  for(let i=0;i<Math.floor(L/2);i++) {
    d[L-1-i]=Math.min(9,q[i]); d[i]=q[i]-d[L-1-i];
  }
  if(L%2) d[Math.floor(L/2)]=q[Math.floor(L/2)]/2;
  function number() { return BigInt(d.slice().reverse().join("")); }
  if(!requireDiv11) return {digits:d,n:number()};
  if(L%2) {const n=number();return n%11n===0n?{digits:d,n}:null;}
  for(let a=Math.max(0,q[0]-9);a<=Math.min(9,q[0]-1);a++) {
    d[0]=a; d[L-1]=q[0]-a;
    for(let b=Math.max(0,q[1]-9);b<=Math.min(9,q[1]);b++) {
      d[1]=b; d[L-2]=q[1]-b; const n=number();
      if(n%11n===0n&&n%3n!==0n) return {digits:d.slice(),n};
    }
  }
  return null;
}
function searchEarlier(maxWidth,limit,desiredSecond) {
  let witness=null,examined=0,stopped=false; const counts=[],clock=[0,1,0,1,0,0,0];
  for(let L=4;L<=maxWidth;L++) {
    const q=Array(L).fill(0),half=Math.ceil(L/2); let count=0,branchCount=0;
    function visit(i) {
      if(witness||stopped)return;
      if(i===half) {
        if(examined>=limit){stopped=true;return;}
        count++;examined++;
        const first=transition(q);
        if(first.q[0]!==7||first.q[1]!==desiredSecond||first.palindrome)return;
        let current=first.q, pairs=[q.slice(),current],growths=[first.growth],outputs=[first.digits];
        for(let t=0;t<7;t++) {
          const s=transition(current);current=s.q;
          pairs.push(current);growths.push(s.growth);outputs.push(s.digits);
          if(s.growth!==clock[t])return;
          if(t===2&&(current[0]!==11||current[1]!==9))return;
          if(t<6&&s.palindrome)return;
          if(t===6&&!s.palindrome)return;
        }
        branchCount++;
        const rep=representative(q,true);if(!rep)return;
        const ns=[rep.n,...outputs.map(a=>BigInt(a.slice().reverse().join("")))];
        if(ns.some(n=>n%11n!==0n||n%3n===0n))return;
        const numericCheck=ns.slice(0,-1).every((n,j)=>n+BigInt(n.toString().split("").reverse().join(""))===ns[j+1]);
        const firstHitCheck=ns.every((n,j)=>(n.toString()===n.toString().split("").reverse().join(""))===(j===8));
        if(!numericCheck||!firstHitCheck)return;
        witness={width:L,pairs,growths,digits:[rep.digits,...outputs],numbers:ns.map(String),numeric_check:numericCheck,
          first_hit_check:firstHitCheck,all_divisible_by_11:true,residues_mod9:ns.map(n=>Number(n%9n))};return;
      }
      const choices=i===0?[3,16]:Array.from({length:19},(_,j)=>j);
      for(const v of choices){if(L%2&&i===half-1&&v%2)continue;q[i]=q[L-1-i]=v;visit(i+1);if(witness||stopped)return;}
    }
    visit(0);counts.push({width:L,examined:count,physical_branches:branchCount});if(witness||stopped)break;
  }
  return {status:"COMPUTATIONAL_ONLY",examined,counts,stopped,witness};
}
const result=[searchEarlier(10,1000000,2),searchEarlier(10,1000000,9)];
console.log(JSON.stringify(result,null,2));