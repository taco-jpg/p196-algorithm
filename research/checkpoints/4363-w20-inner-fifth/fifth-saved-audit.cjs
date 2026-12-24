function auditFifthSavedGraph(g, fourth) {
  let checkedEdges=0,checkedWitnesses=0,projectionChecks=0;
  const assert=(b,m)=>{if(!b)throw Error(m);};
  const scalar=[8,16,14,10,2,4];
  const unpack=q=>[q%19,Math.floor(q/19)%19,Math.floor(q/361)%19,Math.floor(q/6859)];
  const normalize=(xs,inlet)=>{
    const digits=[],carries=[inlet];let c=inlet;
    for(const x of xs){const v=x+c;digits.push(v%10);c=Math.floor(v/10);carries.push(c);}
    return {digits,carries,exit:c};
  };
  const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
  const uniqueSorted=xs=>[...new Set(xs)].sort((a,b)=>a-b);
  const base=fourth.stages[8];
  assert(g.initial.length===12&&g.edges.length===12,"twelve clock layers");
  assert(g.source_relation_blob==="fda388fb569c258a1417fb1f632032d888e646f2","relation source");
  assert(g.fourth_input_blob==="25755077203c8f43e40788f411b347045a3c580e","fourth input");
  const sets=g.initial.map(a=>new Set(a));
  for(let p=0;p<12;p++){
    assert(sets[p].size===19*base[p].length,"initial count");
    for(const q of g.initial[p]){
      const [w,y,z,x]=unpack(q);
      assert([w,y,z,x].every(a=>Number.isInteger(a)&&0<=a&&a<=18),"source coefficient");
      assert(base[p].includes(Math.floor(q/19)),"source fourth domain");
    }
    const oldEdges=new Set(fourth.finalEdges[p].map(e=>e[0]+","+e[1]));
    const edgeKeys=new Set();
    for(const [src,dst,witnesses] of g.edges[p]){
      checkedEdges++;
      const key=src+","+dst;
      assert(!edgeKeys.has(key),"duplicate graph edge");edgeKeys.add(key);
      assert(sets[p].has(src)&&sets[(p+1)%12].has(dst),"graph endpoints");
      assert(oldEdges.has(Math.floor(src/19)+","+Math.floor(dst/19)),"fourth edge projection");projectionChecks++;
      assert(witnesses.length>0,"missing witness");
      const source=unpack(src),target=unpack(dst),s=scalar[p%6],c=Math.floor(s/10);
      assert(target.every(a=>Number.isInteger(a)&&0<=a&&a<=18),"target coefficient");
      for(const witness of witnesses){
        checkedWitnesses++;
        const b=witness.b;assert(b===0||b===1,"binary actual inlet");
        const L=normalize([...source,s],b);
        const H=normalize([s,...source.slice().reverse()],c);
        const high=H.digits.slice().reverse();
        let expected;
        if(p%2===1){
          assert(L.carries[4]===c,"odd pre-scalar low exit");
          expected=source.map((_,i)=>L.digits[i]+high[i]);
        }else if(p%4===0){
          expected=source.map((_,i)=>L.digits[i+1]+high[i]);
        }else{
          const v=witness.v,d=witness.d;
          assert(Number.isInteger(v)&&0<=v&&v<=18&&(d===0||d===1),"predecessor bounds");
          assert(normalize([v],d).exit===b,"same predecessor low exit");
          assert(L.digits[4]+high[3]===scalar[(p+1)%6],"stationary scalar guard");
          expected=[L.digits[0]+normalize([v],H.exit).digits[0],
            L.digits[1]+high[0],L.digits[2]+high[1],L.digits[3]+high[2]];
        }
        assert(same(expected,target),"sequential normalized target");
      }
    }
  }
  assert(g.stages.length===g.totalCounts.length&&g.stages.length===g.roundCounts.length,"stage metadata");
  for(let r=0;r<g.stages.length;r++){
    const ss=g.stages[r];assert(ss.length===12,"stage phases");
    assert(ss.reduce((n,x)=>n+x.length,0)===g.totalCounts[r],"stage total");
    for(let p=0;p<12;p++){
      assert(ss[p].length===g.roundCounts[r][p],"phase count");
      assert(new Set(ss[p]).size===ss[p].length,"stage uniqueness");
      const prev=new Set(r?g.stages[r-1][p]:g.initial[p]);
      assert(ss[p].every(a=>prev.has(a)),"monotone stage subset");
    }
  }
  const final=g.stages.at(-1),finalSets=final.map(a=>new Set(a));
  let finalEdges=0,projectedFourth=0,removedFourth=0,projectedPairs=0,removedPairs=0;
  for(let p=0;p<12;p++){
    const projection=uniqueSorted(final[p].map(a=>Math.floor(a/19)));
    assert(same(projection,g.projectedFourth[p]),"saved fourth projection");
    const removed=base[p].filter(a=>!new Set(projection).has(a));
    assert(same(removed,g.removedFourth[p]),"saved fourth removals");
    const pairs=uniqueSorted(projection.map(a=>Math.floor(a/19)));
    assert(same(pairs,g.projectedPairs[p]),"saved pair projection");
    const oldPairs=uniqueSorted(base[p].map(a=>Math.floor(a/19)));
    assert(same(oldPairs.filter(a=>!new Set(pairs).has(a)),g.removedPairs[p]),"saved pair removals");
    const expected=g.edges[p].filter(e=>finalSets[p].has(e[0])&&finalSets[(p+1)%12].has(e[1]));
    assert(JSON.stringify(expected)===JSON.stringify(g.finalEdges[p]),"saved final edge restriction");
    finalEdges+=expected.length;projectedFourth+=projection.length;removedFourth+=removed.length;
    projectedPairs+=pairs.length;removedPairs+=g.removedPairs[p].length;
  }
  assert(checkedEdges===g.counts.initial_edges&&checkedWitnesses===g.counts.accepted_witnesses,"initial inventory");
  assert(finalEdges===g.counts.final_edges&&projectedFourth===g.counts.projected_fourth,"final inventory");
  assert(removedFourth===g.counts.removed_fourth&&projectedPairs===g.counts.projected_pairs&&removedPairs===g.counts.removed_pairs,"projection inventory");
  return {status:"PASS_SAVED_WITNESS_AND_BINDING_AUDIT",checkedEdges,checkedWitnesses,projectionChecks,
    totalCounts:g.totalCounts,finalEdges,projectedFourth,removedFourth,projectedPairs,removedPairs,
    new_candidate_enumerations:0,new_pruning_runs:0,solver_calls:0,compiler_calls:0,
    limits:"Saved witness validity, source formula review, data projections and stage monotonicity only; not a Lean certificate or independent completeness census."};
}

if (typeof module !== "undefined") module.exports={auditFifthSavedGraph};
if (typeof require !== "undefined" && require.main===module) {
  const fs=require("node:fs");
  const g=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  const fourth=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
  console.log(JSON.stringify(auditFifthSavedGraph(g,fourth),null,2));
}
