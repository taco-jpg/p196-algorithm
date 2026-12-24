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
function search(requireDiv11) {
  let witness=null,examined=0; const counts=[],clock=[0,1,0,1,0,0,0];
  for(const L of [4,5,6,7,8,9,10,11,12]) {
    const q=Array(L).fill(0),half=Math.ceil(L/2);
    q[0]=q[L-1]=7;let count=0,physical=0;
    function visit(i) {
      if(witness)return;
      if(i===half) {
        count++;examined++;let current=q.slice();
        const pairs=[current],growths=[],outputs=[];
        for(let t=0;t<7;t++) {
          const s=transition(current);current=s.q;
          pairs.push(current);growths.push(s.growth);outputs.push(s.digits);
          if(s.growth!==clock[t])return;
          if(t===2&&(current[0]!==11||current[1]!==9))return;
          if(t<6&&s.palindrome)return;
          if(t===6&&!s.palindrome)return;
        }
        physical++;const rep=representative(q,requireDiv11);if(!rep)return;
        const digits=[rep.digits,...outputs];
        const numbers=[rep.n.toString(),...outputs.map(a=>BigInt(a.slice().reverse().join("")).toString())];
        const ns=numbers.map(BigInt);
        const numericCheck=ns.slice(0,-1).every((n,j)=>
          n+BigInt(n.toString().split("").reverse().join(""))===ns[j+1]);
        const firstHitCheck=ns.every((n,j)=>
          (n.toString()===n.toString().split("").reverse().join(""))===(j===7));
        if(!numericCheck||!firstHitCheck)throw Error("Independent numeric validation failed");
        witness={width:L,pairs,growths,digits,numbers,numeric_check:numericCheck,
          first_hit_check:firstHitCheck,divisible_by_11:rep.n%11n===0n,residue_mod9:Number(rep.n%9n)};
        return;
      }
      const choices=i===1?[2,6,9]:Array.from({length:19},(_,j)=>j);
      for(const v of choices) {
        if(L%2&&i===half-1&&v%2)continue;
        q[i]=q[L-1-i]=v;visit(i+1);if(witness)return;
      }
    }
    visit(1);counts.push({width:L,examined:count,physical_branches:physical});
    if(witness)break;
  }
  if(!witness)throw Error("No witness within the recorded search");
  return {status:"COMPUTATIONAL_ONLY",examined,counts,witness};
}
const result={basic:search(false),divisible11:search(true)};
if(typeof console!=="undefined")console.log(JSON.stringify(result,null,2));
