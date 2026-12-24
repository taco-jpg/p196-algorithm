"use strict";
// Computational refinement only. Lean acceptance is a separate gate.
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

const badWord = q => q.every(v=>v<=9) ||
  (q[0]===11 && q.every(v=>v===0 || v===11));
let selected=null,count=0;
outer: for(let a=0;a<=18;a++) for(let b=0;b<=18;b++) for(let c=0;c<=18;c++) {
  const r=trial([9,9,10,9,9,0,a,b,...Array(7).fill(c)]);
  count++;
  if(r.ok && r.states.slice(0,5).every(q=>!badWord(q))) {
    selected=r; break outer;
  }
}
const numericControls={
  "0": {
    "digits": [
      2,
      0,
      1,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      7,
      7,
      7,
      7,
      7,
      7,
      7,
      0,
      0,
      0,
      9,
      9,
      9,
      9,
      7
    ],
    "n": "799990007777777000000000000102",
    "leading": 7,
    "adjustments": [
      2,
      0
    ]
  },
  "1": {
    "digits": [
      1,
      2,
      1,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      8,
      8,
      8,
      8,
      8,
      8,
      8,
      1,
      6,
      1,
      9,
      9,
      9,
      7,
      8
    ],
    "n": "879991618888888000000000000121",
    "leading": 8,
    "adjustments": [
      1,
      2
    ]
  },
  "2": {
    "digits": [
      1,
      0,
      1,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      7,
      7,
      7,
      7,
      7,
      7,
      7,
      0,
      0,
      2,
      9,
      9,
      9,
      9,
      8
    ],
    "n": "899992007777777000000000000101",
    "leading": 8,
    "adjustments": [
      1,
      0
    ]
  },
  "4": {
    "digits": [
      1,
      5,
      1,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      4,
      4,
      4,
      4,
      4,
      4,
      4,
      5,
      0,
      4,
      9,
      9,
      9,
      4,
      8
    ],
    "n": "849994054444444000000000000151",
    "leading": 8,
    "adjustments": [
      1,
      5
    ]
  },
  "5": {
    "digits": [
      1,
      3,
      1,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      3,
      3,
      3,
      3,
      3,
      3,
      3,
      0,
      1,
      5,
      9,
      9,
      9,
      6,
      8
    ],
    "n": "869995103333333000000000000131",
    "leading": 8,
    "adjustments": [
      1,
      3
    ]
  },
  "7": {
    "digits": [
      1,
      6,
      1,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      7,
      9,
      9,
      9,
      3,
      8
    ],
    "n": "839997000000000000000000000161",
    "leading": 8,
    "adjustments": [
      1,
      6
    ]
  }
};
const traces={};
for(const [x,row] of Object.entries(numericControls)) {
  let n=BigInt(row.n);
  const orbit=[],palindrome_flags=[];
  for(let t=0;t<=6;t++) {
    orbit.push(n.toString());
    const reversed=BigInt(n.toString().split("").reverse().join(""));
    palindrome_flags.push(n===reversed);
    n+=reversed;
  }
  traces[x]={initial:row,orbit,palindrome_flags};
}
console.log(JSON.stringify({schema:"p196-empty-collar-first-hit-refinement-v1",
  status:"Computational evidence only; Lean source requires verification.",
  count,selected,traces},null,2));
