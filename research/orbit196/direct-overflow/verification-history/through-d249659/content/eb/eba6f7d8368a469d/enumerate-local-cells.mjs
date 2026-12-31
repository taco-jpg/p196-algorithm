export function enumerate() {
  const carry=(x,c)=>Math.floor((x+c)/10), low=(x,c)=>(x+c)%10;
  const cells=(incomingLow,incomingFar,output)=>{
    const rows=[];
    for(let x=0;x<=18;x++)for(let nextFar=0;nextFar<=1;nextFar++){
      const nextLow=carry(x,incomingLow);
      if(nextLow<=1&&carry(x,nextFar)===incomingFar&&low(x,incomingLow)+low(x,nextFar)===output)
        rows.push({x,nextLow,nextFar});
    }
    return rows;
  };
  const ng=out=>{
    let rows=[{source:[],lower:[],far:[],lo:0,hi:0}];
    for(const y of out)rows=rows.flatMap(r=>cells(r.lo,r.hi,y).map(c=>({
      source:r.source.concat(c.x),lower:r.lower.concat(c.nextLow),far:r.far.concat(c.nextFar),lo:c.nextLow,hi:c.nextFar
    })));
    return rows.map(({lo,hi,...r})=>r);
  };
  const growing=out=>{
    let rows=[{source:[out[0]+9],lower:[1],far:[1],lo:1,hi:1}],layers=[rows.length];
    for(const y of out.slice(1)){
      const next=[];
      for(const r of rows)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){
        const previous=r.source[r.source.length-1];
        if(carry(previous,z)===r.hi&&low(x,r.lo)+low(previous,z)===y)
          next.push({source:r.source.concat(x),lower:r.lower.concat(carry(x,r.lo)),far:r.far.concat(z),lo:carry(x,r.lo),hi:z});
      }
      rows=next;layers.push(rows.length);
    }
    return {relaxed_layers:layers,terminal_rows:rows.filter(r=>[0,1].some(z=>carry(r.source[r.source.length-1],z)===r.hi)).map(({lo,hi,...r})=>r)};
  };
  return {
    schema:"p196.ng49151.independent-scalar.v1",
    equations:{carry:"floor((x+c)/10)",digit:"(x+c)%10",ng:"reverse carry and two remainders; source x in 0..18; both carry bits in 0..1",g:"all OverflowTail transitions plus final outer-carry existence; no physical lift asserted"},
    ng241710:ng([2,4,17,10]),
    low1_far0_output0:cells(1,0,0),
    low1_far0_output2:cells(1,0,2),
    ng49151:ng([4,9,15,1]),
    ng491511:ng([4,9,15,1,1]),
    ng491516:ng([4,9,15,1,6]),
    growing128150:growing([1,2,8,15,0]),
    neutral_ng009:cells(0,0,9),
    qualification:"Local necessary equations only. Actual canonical rows, equal widths, clocks, and supplier theorem applications are reviewed separately.",
    native_actions:0
  };
}
