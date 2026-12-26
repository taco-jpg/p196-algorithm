"use strict";
// Direct certificate verifier. This program has no graph engine, successor
// generator, predecessor search, archive access, or native process call.
// Inputs are the exact saved JSON/source texts named by the certificate.
function verifyThirdGrowthCycle(c, saved, lean) {
  const tests = [];
  const add = (name, pass, detail) => {
    tests.push({name, pass:!!pass, ...(detail === undefined ? {} : {detail})});
    if (!pass) throw Error(name);
  };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const decode = code => {
    const block=Math.floor(code/65536), bits=code%65536;
    return [Math.floor(block/19),block%19,
      ...Array.from({length:16},(_,i)=>Math.floor(bits/2**i)%2)];
  };
  const encode = a => (19*a[0]+a[1])*65536+
    a.slice(2).reduce((s,b,i)=>s+b*2**i,0);
  const low=(s,r)=>s[2+2*r], high=(s,r)=>s[3+2*r];
  function cellFacts(e) {
    const a=decode(e.source),b=decode(e.next),v=e.coefficients;
    const row=[];
    for(let r=0;r<8;r++) {
      const emitted=(v[r]+low(a,r))%10+
        ((r===0||r===4)?((a[r===0?0:1]+high(a,r))%10):
         ((v[r]+high(b,r))%10));
      row.push({row:r,coefficientBound:Number.isInteger(v[r])&&0<=v[r]&&v[r]<=18,
        low:low(b,r)===Math.floor((v[r]+low(a,r))/10),
        high:high(a,r)===Math.floor((v[r]+high(b,r))/10),
        emission:emitted===(r===7?e.out:v[r+1])});
    }
    return {source:e.source,target:e.next,output:e.out,
      stateBounds:[e.source,e.next].every(x=>Number.isInteger(x)&&0<=x&&x<361*65536),
      length:v.length===8,previousU:b[0]===v[0],previousQ:b[1]===v[4],row};
  }
  const factPass=f=>f.stateBounds&&f.length&&f.previousU&&f.previousQ&&
    f.row.every(r=>r.coefficientBound&&r.low&&r.high&&r.emission);
  const joined=(es,s,t)=>es.length>0&&es[0].source===s&&
    es[es.length-1].next===t&&es.every((e,i)=>!i||es[i-1].next===e.source);
  add("row labels are eight rows and seven joins",same(c.scope.rowOrder,
      ["u","t","s","r","q","a","b","p"])&&c.scope.rowCount===8&&c.scope.edgeCountBetweenRows===7);
  add("clocks are G/NG/NG/NG/G/NG/NG/NG",same(c.scope.clocks,[1,0,0,0,1,0,0,0]));
  add("inlet code exactly decodes to the saved inlet",same(decode(c.inlet),c.inletState));
  add("cycle states occur at saved cuts four/five/six",
      saved.prefixPath.initial===c.inlet&&
      saved.prefixEarly.stages[0].states.includes(611992)&&
      saved.prefixEarly.stages[1].states.includes(c.inlet));
  add("both cycle states belong to the saved complete state set",
      [c.inlet,611992].every(x=>saved.closure.closure.includes(x)));
  add("fixed cycle returns to the identical inlet",
      c.cycle.length===2&&joined(c.cycle,c.inlet,c.inlet)&&c.cycle.every(e=>e.out===9));
  const cycleFacts=c.cycle.map(cellFacts);
  add("both prescribed cycle cells satisfy every scalar law",cycleFacts.every(factPass));
  add("saved prefix/nine/tail path is byte-data exact",
      same(c.suffix,[...saved.prefixPath.links,...saved.ninePath.links,...saved.tailPath.links]
          .map(({column,...e})=>e)));
  add("twenty-edge saved suffix starts at inlet and ends at the proper centre",
      c.suffix.length===20&&joined(c.suffix,c.inlet,3072));
  const suffixFacts=c.suffix.map(cellFacts);
  add("every saved suffix cell satisfies all eight scalar row laws",suffixFacts.every(factPass));
  add("saved suffix consists of thirteen nines then the correlated residual tail",
      same(c.suffix.map(e=>e.out),[...Array(13).fill(9),4,17,16,5,9,13,2]));
  const f=saved.fullControl;
  const stateAt=i=>encode([i?f.rows[0][i-1]:0,i?f.rows[4][i-1]:0,
      ...f.rows.flatMap((_,r)=>[f.cuts[r][i],f.cuts[r][f.widths[r]-i]])]);
  const prefix=Array.from({length:4},(_,i)=>({source:stateAt(i),next:stateAt(i+1),
    out:(f.rows[7][i]+f.cuts[7][i])%10+
        (f.rows[7][i]+f.cuts[7][f.widths[7]-1-i])%10,
    coefficients:f.rows.map(r=>r[i])}));
  add("four fixed prefix cells are extracted from the saved full control",same(prefix,c.fixedPrefix));
  add("fixed prefix joins the exact boundary and inlet",joined(c.fixedPrefix,514,c.inlet));
  const prefixFacts=c.fixedPrefix.map(cellFacts);
  add("four fixed prefix cells satisfy all scalar laws",prefixFacts.every(factPass));
  add("fixed prefix outputs retain 9/9/10/9",same(c.fixedPrefix.map(e=>e.out),[9,9,10,9]));
  add("p first and third coefficients both remain nine",
      c.fixedPrefix[1].coefficients[7]===9&&c.fixedPrefix[3].coefficients[7]===9);
  add("boundary state records all eight exact row clocks",
      same(Array.from({length:8},(_,r)=>high(decode(514),r)),c.scope.clocks));
  add("boundary has all eight zero low cuts",Array.from({length:8},(_,r)=>low(decode(514),r)).every(x=>x===0));
  const previous=c.suffix[18],current=c.suffix[19],
      ps=decode(previous.source),s=decode(current.source),t=decode(current.next);
  add("centre suffix matches the saved exact-centre certificate",
      current.next===3072&&previous.source===1730624&&current.source===596992&&
      saved.exactCentre.keptStates.includes(3072));
  add("u central coefficient/reflected-half matching",
      low(s,0)===high(s,0)&&current.coefficients[0]===s[0]);
  add("delayed u reflected cut equals the actual preceding low cut",
      high(t,0)===low(ps,0));
  add("four odd row centres have even coefficients and crossed carries",
      [1,2,3,4].every(r=>current.coefficients[r]%2===0&&
        low(t,r)===high(s,r)&&high(t,r)===low(s,r)));
  add("three even row centres have matching outgoing cuts",
      [5,6,7].every(r=>low(t,r)===high(t,r)));
  const once=[...c.cycle,...c.suffix];
  add("one repetition gives exact j19",once.length===22&&4+15===19&&
      same(once.map(e=>e.out),[...Array(15).fill(9),4,17,16,5,9,13,2])&&joined(once,c.inlet,3072));
  add("one repetition keeps the complete last two cells",
      same(once.slice(-2),c.suffix.slice(-2)));
  const parseCells=text=>[...text.matchAll(/⟨(\d+), (\d+), (\d+), \[([0-9, ]*)\]⟩/g)]
    .map(m=>({source:+m[1],next:+m[2],out:+m[3],
      coefficients:m[4]?m[4].split(",").map(x=>+x.trim()):[]}));
  const block=(a,b)=>lean.slice(lean.indexOf(a),lean.indexOf(b));
  add("Lean fixed prefix equals all four saved cells",
      same(parseCells(block("def fixedPrefix","def firstCycleCell")),c.fixedPrefix));
  add("Lean cycle equals the two prescribed cells",
      same(parseCells(block("def firstCycleCell","/-- The first eighteen")),c.cycle));
  add("Lean base/suffix equals the entire saved twenty-cell path",
      same(parseCells(block("def baseFront","def basePath")),c.suffix));
  add("Lean sole import is Std",same([...lean.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["Std"]));
  add("Lean has one selected endpoint and matching axiom print",
      (lean.match(/^theorem /gm)||[]).length===1&&
      lean.includes("#print axioms third_growth_local_nine_strip_unbounded"));
  add("Lean ordinary proof surface has no holes/native/command extension",
      !/\b(sorry|admit|native_decide)\b|^\s*(axiom|elab|macro|unsafe)\b/m.test(lean));
  add("generic pump preserves the exact suffix by construction",
      lean.includes("| n+1 => firstCycleCell :: secondCycleCell :: pumped n")&&
      lean.includes("private theorem pumped_suffix"));
  add("public type states j19 and every17+2n plus arbitrary bound",
      lean.includes("LocalCollarWitness 19 ∧")&&
      lean.includes("(∀ n : Nat, LocalCollarWitness (17+2*n))")&&
      lean.includes("bound ≤ j ∧ 18 ≤ j ∧ LocalCollarWitness j"));
  add("scope explicitly excludes canonical reconstruction/orbit assertion",
      c.scope.localModelOnly&&c.scope.actual196Membership===false&&
      c.scope.canonicalNumericalHistoryReconstructedForPumpedWidths===false);
  return {schema:"p196-third-growth-cycle-direct-checks-v1",
    status:"DIRECT_CHECKS_PASS_NATIVE_PENDING",tests,passed:tests.length,
    explicitCells:26,rowLawChecks:26*8*4,
    cycleFacts,prefixFacts,suffixFacts,graphEngineInvocations:0,
    successorOrPredecessorSearches:0,expandedCensuses:0};
}
