function replicateSixthValues(input) {
  // Independent arithmetic model: base-ten integer assembly and digit extraction.
  // This does not invoke Lean, imported code, certificate code, or author diagnostics.
  const normalize=(xs,incoming)=>{
    let place=1n,total=BigInt(incoming);
    for(const x of xs){total+=BigInt(x)*place;place*=10n;}
    const digits=[];let divisor=1n;
    for(let i=0;i<xs.length;i++){digits.push(Number(total/divisor%10n));divisor*=10n;}
    return {digits,exit:Number(total/divisor)};
  };
  const exterior=(t)=>{
    const r=input.leftRows[t%8],j=Math.floor((t+3)/4);
    const lowSeed=normalize(r.concat(r),0).exit;
    const low=normalize(r.slice(0,j%20),lowSeed).exit;
    const rev=r.slice().reverse(),highSeed=normalize(rev.concat(rev),0).exit;
    const position=(j+19)%20;
    const after=normalize(r.slice((j+20)%20).reverse(),highSeed).exit;
    const highDigit=(r[position]+after)%10;
    return {low,highDigit};
  };
  const edge=(t,row,inward)=>{
    const e=exterior(t),low=normalize(row,e.low).digits;
    const high=normalize(row.slice().reverse(),inward).digits.reverse();
    const cells=low.map((digit,i)=>digit+(t%2===1?high[i]:i===0?e.highDigit:high[i-1]));
    return t%4===0?cells.slice(1):cells;
  };
  const window=(start,row,bits)=>{
    const images=[];let q=row;
    for(let i=0;i<4;i++){q=edge(start+i,q,bits[i]);images.push(q);}
    return images;
  };
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const prefix=(row,p)=>eq(row.slice(0,p.length),p);
  const bitTuples=[];
  for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++)bitTuples.push([a,b,c,d]);
  const gates={
    5:(w,r)=>prefix(r[0],w===6?[15,0,17,12]:[15,0,17,14])&&prefix(r[1],w===6?[10,6,8,11]:[10,6,8,13])&&prefix(r[2],w===6?[1,13,17,2]:[1,13,17,6])&&prefix(r[3],w===6?[5,12,10]:[5,12,14]),
    9:(w,r)=>prefix(r[0],w===6?[11,5,1]:[11,5,10])&&prefix(r[1],[1,7,6])&&(r[1][3]??0)<=7&&prefix(r[2],[3,14,12])&&prefix(r[3],[8,8]),
    13:(_,r)=>prefix(r[0],[17,16])&&prefix(r[1],[8,15])&&prefix(r[2],[17,11])&&prefix(r[3],[10]),
    17:(_,r)=>prefix(r[0],[1])&&(prefix(r[1],[6,7,9])||prefix(r[1],[6,7,14]))&&prefix(r[2],[12,15,9])&&prefix(r[3],[9,5])
  };
  const excluded=[];
  for(let k=0;k<4;k++)for(let y=0;y<19;y++)if(!input.allowed[k].includes(y))excluded.push({k,w:input.pairs[k][0],x:input.pairs[k][1],y});
  const layers=[],seams={};let states=excluded.map(p=>({label:p.w,row:[7,10,8,p.w,p.x,p.y]}));
  const invariantFailures=[],certificateCounterexamples=[];
  for(const start of [5,9,13,17]){
    let cases=0,passing=0;const outputs=new Map();
    const name="seam"+(start+4);
    const expected=start===17?new Set():new Set(input.authored_seams[name].map(x=>JSON.stringify(x)));
    for(const [index,state]of states.entries())for(const bits of bitTuples){
      cases++;
      const images=window(start,state.row,bits);
      if(images.some(q=>q.some(v=>!Number.isInteger(v)||v<0||v>18)))invariantFailures.push({start,index,bits,images});
      if(!gates[start](state.label,images))continue;
      passing++;
      const row=images[3],value=start===5?[state.label,row]:row,key=JSON.stringify(value);
      outputs.set(key,{label:start===5?state.label:null,row});
      if(start===17||!expected.has(key))certificateCounterexamples.push({start,index,bits,images,value});
    }
    const values=[...outputs.keys()].map(JSON.parse);
    seams[name]=values;
    const actualSet=[...outputs.keys()].sort(),expectedSet=[...expected].sort();
    layers.push({start,end:start+4,inputs:cases,passing,outputs:outputs.size,table_exact_as_set:start===17?outputs.size===0:eq(actualSet,expectedSet)});
    states=[...outputs.values()];
  }
  return {schema:"P196_SIXTH_VALUES_INDEPENDENT_ARITHMETIC_REPLICATION_V1",method:"Independent BigInt positional normalization, fresh four-edge maps and direct gate comparisons. Authored seam values are used only as comparison targets.",source:input.source,excluded_triples:excluded.map(p=>[p.w,p.x,p.y]),full_phase5_quantified_tuples:4*19*16,phase5_nonvacuous_tuples:excluded.length*16,layers,total_window_cases:layers.reduce((n,x)=>n+x.inputs,0),generated_seams:seams,invariant_failures:invariantFailures,counterexamples:certificateCounterexamples,lean_invocations:0,provider_invocations:0,author_diagnostic_invocations:0};
}
