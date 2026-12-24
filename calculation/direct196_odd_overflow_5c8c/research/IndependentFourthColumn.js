"use strict";
// Independent fixed-prefix scalar audit. No orbit or product-graph search.
const stages = [
  {
    "name": "O_in",
    "g": 1,
    "src": [
      10,
      9,
      2
    ],
    "dst": [
      1,
      0,
      12
    ]
  },
  {
    "name": "N1",
    "g": 0,
    "src": [
      1,
      0,
      12
    ],
    "dst": [
      2,
      1,
      4
    ]
  },
  {
    "name": "N2",
    "g": 0,
    "src": [
      2,
      1,
      4
    ],
    "dst": [
      4,
      2,
      8
    ]
  },
  {
    "name": "N3",
    "g": 0,
    "src": [
      4,
      2,
      8
    ],
    "dst": [
      8,
      4,
      16
    ]
  },
  {
    "name": "N4",
    "g": 0,
    "src": [
      8,
      4,
      16
    ],
    "dst": [
      16,
      9,
      13
    ]
  },
  {
    "name": "O_out",
    "g": 1,
    "src": [
      16,
      9,
      13
    ],
    "dst": [
      7,
      7,
      4
    ]
  }
];
for (const s of stages) {
  s.afterThree=[];
  for (let b=0;b<=1;b++) {
    const H=[0,0,0,b], C=[0];
    for (let i=2;i>=0;i--) H[i]=Math.floor((s.src[i]+H[i+1])/10);
    for (let i=0;i<3;i++) C.push(Math.floor((s.src[i]+C[i])/10));
    const y=s.src.map((a,i)=>s.g===0?(a+C[i])%10+(a+H[i+1])%10:i===0?a%10+1:(a+C[i])%10+(s.src[i-1]+H[i])%10);
    if(H[0]===s.g && y.every((v,i)=>v===s.dst[i])) s.afterThree.push({low:C[3],high:b,delay:s.g?(s.src[2]+b)%10:null,C,H,y});
  }
}
let paths=Array.from({length:19},(_,a)=>({coefficients:[a],ports:[],states:[]}));
const counts=[];
for (const s of stages) {
  const next=[];
  for(const p of paths) for(const st of s.afterThree) for(let b=0;b<=1;b++) {
    const a=p.coefficients[p.coefficients.length-1];
    if(Math.floor((a+b)/10)!==st.high) continue;
    const y=s.g===0?(a+st.low)%10+(a+b)%10:(a+st.low)%10+st.delay;
    next.push({coefficients:[...p.coefficients,y],ports:[...p.ports,b],states:[...p.states,st]});
  }
  paths=next;
  counts.push({name:s.name,count:paths.length,outputs:[...new Set(paths.map(p=>p.coefficients[p.coefficients.length-1]))].sort((a,b)=>a-b)});
}
const valid=paths.filter(p=>[9,14].includes(p.coefficients[6]));
if(counts[3].count!==0 || valid.length!==0) throw new Error("fourth-column obstruction did not reproduce");
console.log(JSON.stringify({method:"Independent direct carry recurrence on prescribed six row prefixes; scalar fourth-column enumeration only.",stages,counts,paths,valid},null,2));
