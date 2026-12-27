const paths = [
  {
    "fourth": 11,
    "labels": [
      1,
      3,
      10,
      11,
      17,
      11,
      10,
      3,
      1
    ],
    "states": [
      0,
      16,
      33,
      19,
      23,
      43,
      35,
      18,
      32,
      0
    ]
  },
  {
    "fourth": 16,
    "labels": [
      1,
      3,
      10,
      16,
      17,
      16,
      10,
      3,
      1
    ],
    "states": [
      0,
      16,
      33,
      23,
      31,
      47,
      43,
      18,
      32,
      0
    ]
  }
];
const low = s => Math.floor(s / 2), high = s => s % 2;
const track = (s,j) => Math.floor(s / (4 ** j)) % 4;
for (const p of paths) {
  p.edges = p.labels.map((x,i) => {
    let value=x; const outputs=[], guards=[];
    for(let j=0;j<3;j++) {
      const a=track(p.states[i],j), b=track(p.states[i+1],j);
      guards.push(Math.floor((value+low(a))/10)===low(b));
      guards.push(Math.floor((value+high(b))/10)===high(a));
      value=(value+low(a))%10+(value+high(b))%10;
      outputs.push(value);
    }
    return {i,x,from:p.states[i],to:p.states[i+1],outputs,guards,pass:guards.every(Boolean)&&value<=9};
  });
  p.pass=p.edges.every(e=>e.pass)&&p.states[0]===0&&p.states[9]===0&&p.labels.every((x,i)=>x===p.labels[8-i]);
  if(!p.pass) throw Error("specified witness failed");
}
console.log(JSON.stringify(paths,null,2));
