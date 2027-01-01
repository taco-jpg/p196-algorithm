// Fixed-data verification only. No state-bank growth, orbit exploration, or census.
// Pass the complete B581_FIXED_DEPTH_TWO_COLLISIONS_COMPLETE_INPUTS_V1 JSON.
export function verifyFixedData(input) {
  const recipe = JSON.parse(input.fixed_input.original_physical_recipe.full_text).tables;
  const report = JSON.parse(input.fixed_input.report.full_text);
  const rows = input.fixed_input.finite_prefix_join.rows;
  const physical = recipe.image481;
  const banks = report.concrete_weighted_banks;
  const rowMap = new Map(rows.map(r => [r.depth + ":" + r.source + ":" + r.input, r.target]));
  const checks = [];
  const check = (name, ok) => { if (!ok) throw Error(name); checks.push(name); };
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const norm = a => [...new Map(a.map(x => [JSON.stringify(x), x])).values()]
    .sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  function unpack(n) {
    const c = n % 3; n = Math.floor(n / 3);
    const r = n % 11; n = Math.floor(n / 11);
    const m = n % 9; n = Math.floor(n / 9);
    const i = n % 481; n = Math.floor(n / 481);
    return [Math.floor(n / 30), n % 30, i, m, r, c];
  }
  function baseStep(n, x) {
    const [s,g,i,m,r,c] = unpack(n);
    return (((((recipe.safe3.table[s][x] % 523) * 30 +
      recipe.guard30.table[g][x] % 30) * 481 + recipe.image481.table[i][x] % 481)
      * 9 + (m+x)%9) * 11 + (10*r+x)%11) * 3 +
      (c === 0 ? (x === 9 ? 0 : x < 9 ? 1 : 2) : c);
  }
  for (const r of rows.filter(r => r.depth === 0))
    check("base " + r.source + "/" + r.input, baseStep(r.source,r.input) === r.target);
  let finiteCases = 0;
  for (const r of input.fixed_input.physical_verification.rows) {
    const s = physical.physical[r.physical], arcs = [], ends = [];
    for (let q=0;q<19;q++) for(let b=0;b<2;b++) {
      finiteCases++;
      if (!s[4] && q===0) continue;
      if (Math.floor((q+b)/10)!==s[2]) continue;
      const o = s[0]===0 ? (q+s[1])%10+(q+b)%10 : (q+s[1])%10+Math.max(0,s[3]);
      if (o!==r.output) continue;
      const t=[s[0],Math.floor((q+s[1])/10),b,s[0]===0?-1:(q+b)%10,1];
      const target=physical.physical.findIndex(x=>same(x,t));
      check("existing physical target",target>=0);
      arcs.push({input:q,output:o,target});
    }
    for(let slot=0;slot<=10;slot++) {
      finiteCases++;
      const c=slot===0?null:2*(slot-1);
      if (!(s[4] || c>0)) continue;
      if (c===null ? s[1]!==s[2] : Math.floor((c+s[1])/10)!==s[2]) continue;
      const extra=s[0]===0||c===null?null:(c+s[1])%10+Math.max(0,s[3]);
      if(extra===r.output) ends.push({center:s[0]===0?(c===null?null:2*((c+s[1])%10)):
        (c===null?2*Math.max(0,s[3]):null),extra,inputCenter:c});
    }
    const expectedArcs=physical.arcs[r.physical].filter(e=>e.output===r.output)
      .sort((a,b)=>a.input-b.input||physical.physical[a.target][2]-physical.physical[b.target][2]);
    const expectedEnds=physical.ends[r.physical].filter(e=>e.extra===r.output);
    check("physical row "+r.physical+"/"+r.output,same(arcs,expectedArcs)&&same(ends,expectedEnds));
  }
  for(const r of rows.filter(r=>r.depth>0)) {
    const old=banks[r.depth][r.source], want=banks[r.depth][r.target], ps=[], es=[];
    for(const [p,a] of old.pairs) {
      for(const e of physical.arcs[p]) if(e.output===r.input) {
        const b=rowMap.get((r.depth-1)+":"+a+":"+e.input);
        check("displayed child transition",b!==undefined); ps.push([e.target,b]);
      }
      for(const e of physical.ends[p]) if(e.extra===r.input)
        es.push([a,e.inputCenter===null?0:e.inputCenter/2+1]);
    }
    check("layer "+r.depth+"/"+r.source+"/"+r.input,
      baseStep(old.base,r.input)===want.base && same(norm(ps),want.pairs) && same(norm(es),want.extras));
  }
  check("fixed scalar cases",finiteCases===5194);
  return {checks:checks.length,finiteCases,newBankStates:0,newOrbitSteps:0,newCensusInputs:0};
}
