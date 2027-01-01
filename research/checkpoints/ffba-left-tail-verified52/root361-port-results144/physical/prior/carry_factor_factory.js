/* P196: bounded construction of a carry-parity Moore factor.
   Pure JavaScript; at most 256 function pairs, no word census or depth increase. */
function buildCarryParityFactor() {
  const at = (f,c) => (f >> (2*c)) & 3;
  const identity = 4;
  const letter = x => x < 9 ? 0 : x === 9 ? 12 : 15;
  function compose(f,g) {
    let out = 0;
    for (const c of [0,1]) {
      const a = at(f,c), b = at(g,a & 1);
      out += ((b & 1) + 2*((a >> 1) ^ (b >> 1))) << (2*c);
    }
    return out;
  }
  const states = [[identity,identity]], index = new Map([["4/4",0]]), table = [];
  for (let i=0; i<states.length; i++) {
    if (states.length > 256) throw Error("finite function-pair universe exceeded");
    const [f,r] = states[i];
    table.push([0,9,10].map(x => {
      const a=letter(x), s=[compose(f,a),compose(a,r)], key=s.join("/");
      if (!index.has(key)) { index.set(key,states.length); states.push(s); }
      return index.get(key);
    }));
  }
  const finish=states.map(([f,r]) => [null,0,10].map(center =>
    at(compose(compose(f,center===null ? identity : letter(center)),r),0) >> 1));
  let projection=[], groups=new Map();
  for (const row of finish) {
    const key=row.join("");
    if (!groups.has(key)) groups.set(key,groups.size);
    projection.push(groups.get(key));
  }
  const rounds=[groups.size];
  for (let iteration=0; ; iteration++) {
    if(iteration>states.length) throw Error("finite partition bound exceeded");
    groups=new Map();
    const next=table.map((row,i)=>{
      const key=projection[i]+"/"+row.map(j=>projection[j]).join(",");
      if(!groups.has(key)) groups.set(key,groups.size);
      return groups.get(key);
    });
    if(next.every((x,i)=>x===projection[i])) break;
    projection=next; rounds.push(groups.size);
  }
  const count=new Set(projection).size;
  const representatives=Array.from({length:count},(_,i)=>projection.indexOf(i));
  const quotient={
    states:count,start:projection[0],projection,representatives,
    table:representatives.map(i=>table[i].map(j=>projection[j])),
    finish:representatives.map(i=>finish[i]),rounds
  };
  function run(word) {
    let s=quotient.start;
    for(const c of word.slice(0,-1)) {
      const a=c.charCodeAt(0)-97;
      if(a<0 || a>18) throw Error("invalid pair letter");
      s=quotient.table[s][a<9?0:a===9?1:2];
    }
    const slot=word.charCodeAt(word.length-1)-65;
    if(slot<0 || slot>10) throw Error("invalid center slot");
    return {state:s,bit:quotient.finish[s][slot===0?0:2*(slot-1)<9?1:2]};
  }
  return {states,table,finish,quotient,run};
}
