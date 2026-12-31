function check(I,H){
  const checks=[]; const need=(label,ok,detail=null)=>checks.push({label,pass:!!ok,detail});
  const at=p=>{const r=I.files.find(x=>x.path===p);if(!r)throw Error("missing "+p);return r.body;};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  for(const r of I.files)need("input identity "+r.path,same(H.pin(r.body),r.pin));
  const source=at("source/P196/Direct196Overflow/BTwoFourteenFourteenSeventeenNineSixth.lean.txt");
  const full=at("audits/BTwoFourteenFourteenSeventeenNineSixthFullAudit.lean.txt");
  const imported=at("audits/BTwoFourteenFourteenSeventeenNineSixthImportedAxioms.lean.txt");
  const p=JSON.parse(at("SELECTED_DEPENDENCY_PLAN.json")),base=JSON.parse(at("input/OLD124_PLAN.json"));
  const t=p.targets[0],ns="Direct196Overflow.BTwoFourteenFourteenSeventeenNineSixth";
  need("exact source",H.pin(source).git_blob==="af655d0b5206008aecc6da4421c93cb7f6d7033f");
  need("literal source pin",same(H.pin(source),t.source));
  need("literal full audit pin",same(H.pin(full),t.audit));
  need("literal imported audit pin",same(H.pin(imported),t.imported_audit));
  need("124 inherited whole rows",Object.keys(p.providers).length===124);
  for(const [m,r]of Object.entries(base.providers)){
    need("whole provider "+m,same(p.providers[m],r));
    need("whole inherited graph "+m,same(p.graph[m],base.graph[m]));
  }
  need("zero pending providers",Object.keys(p.pending_providers).length===0);
  need("target status/object",t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
  need("source imports",same([...source.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),t.imports));
  need("target graph includes standard import",same(p.graph[t.module],t.imports));
  need("project edges193",Object.values(p.graph).reduce((s,x)=>s+x.filter(y=>y.startsWith("P196.")).length,0)===193);
  need("total edges197",Object.values(p.graph).reduce((s,x)=>s+x.length,0)===197);
  need("nodes125",Object.keys(p.graph).length===125&&p.node_count===125);
  const visited=new Set; function visit(m){if(visited.has(m))return;visited.add(m);for(const n of p.graph[m]||[])if(n.startsWith("P196."))visit(n);}visit(t.module);
  need("minimal reachable closure125",visited.size===125&&Object.keys(p.graph).every(m=>visited.has(m)));
  for(const [m,imports]of Object.entries(p.graph))for(const dep of imports)if(dep.startsWith("P196."))need("topological edge "+m+" -> "+dep,p.topological_order.indexOf(dep)>=0&&p.topological_order.indexOf(dep)<p.topological_order.indexOf(m));
  need("literal parent plan",same(p.parent_plan,H.pin(at("input/OLD124_PLAN.json"))));
  need("no hidden pending Root import",!t.imports.some(m=>m.includes("BFiveNineTen")));
  need("full2 predicate1",t.full_theorems===2&&t.predicate_bodies===1);
  for(const name of t.theorem_endpoints.map(n=>n.slice(ns.length+1))){
    const start=source.indexOf("theorem "+name+"\n"),end=source.indexOf(" := by\n",start);
    const header=source.slice(start,end).replace("theorem "+name,"example");
    need("whole literal public type "+name,start>=0&&end>start&&full.includes(header+" :=\n"));
  }
  const pname="TwoFourteenFourteenSeventeenNineSixthEarlierAt";
  const ps=source.indexOf("def "+pname+"\n"),pe=source.indexOf("\ntheorem previous_two_fourteen_fourteen_seventeen_nine_sixth",ps);
  const def=source.slice(ps,pe),body=def.slice(def.indexOf(": Prop :=")+9).trim();
  need("whole expanded predicate literal",full.includes("("+body+") := rfl"));
  const endpoints=t.theorem_endpoints.concat(t.definition_endpoints);
  for(const [label,text]of [["source",source],["full",full],["imported",imported]]){
    const qs=[...text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1].includes(".")?x[1]:ns+"."+x[1]);
    need(label+" complete query inventory",same(qs,endpoints));
  }
  need("stage counts",same(p.stage_query_counts,[3,0,3,3]));
  need("source has no bypass",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s/m.test(source));
  need("two public theorem declarations",(source.match(/^theorem /gm)||[]).length===2);
  need("one predicate declaration",(source.match(/^def /gm)||[]).length===1);
  need("sole predecessor supplier call",(source.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===1);
  const wrapper=source.slice(source.indexOf("theorem previous_two_fourteen_fourteen_seventeen_nine_sixth\n"));
  need("selected consumes helper once",(wrapper.match(/previous_two_fourteen_fourteen_seventeen_nine_nongrowing_source/g)||[]).length===2);
  need("predicate SAME witness",/∃ e a b,/.test(body)&&(body.match(/Canonical \(orbit 196 \(t-1\)\) e n/g)||[]).length===1);
  need("no late-clock assumption",!/\(late\s*:|\b100≤t|\b102≤t/.test(source));
  need("both raw relations",source.includes("SevenColumn.NoOverflow [2,14,14,17,9]")&&source.includes("SevenColumn.NoOverflow [2,14,14,17,9,4+5*c]"));
  for(let j=1;j<=5;j++){
    need("physical low"+j,body.includes("carry (columnSum e n) "+j+"="));
    need("physical far"+j,body.includes("carry (columnSum e n) (n-"+j+")="));
    need("physical cut"+j,body.includes("actualState n (columnSum e n) "+j+"="));
  }
  need("sixth low is chosen bit",body.includes("carry (columnSum e n) 6=b"));
  need("c0 physical terminal",body.includes("b=1 ∧ carry (columnSum e n) (n-6)=a"));
  need("c1 physical terminal",body.includes("a≤b ∧ carry (columnSum e n) (n-6)=1-a"));
  need("sixth cut both branches",(body.match(/actualState n \(columnSum e n\) 6=/g)||[]).length===2);
  const actual=JSON.parse(at("arithmetic/ACTUAL_SIX_CELL_RESULT.json"));
  const rows=new Function(at("arithmetic/check_six_cells.js"))();
  need("reproduced new scalar result count",rows.length===5&&actual.profileCount===5);
  for(let i=0;i<5;i++){
    const r=rows[i],s=actual.profiles[i],a=r.low[5],b=r.low[6];
    need("exact profile "+i,same(r.source,s.source)&&same(r.low,s.low)&&same(r.far,s.far)&&r.c===s.c);
    need("profile branch "+i,r.c===0?same(r.source,[1,7,7,8,9+5*a,12-a])&&b===1&&r.far[6]===a:same(r.source,[1,7,7,8,9+5*a,9+5*b])&&a<=b&&r.far[6]===1-a);
    for(let j=0;j<6;j++){
      const x=r.source[j],lo=r.low[j],hi=r.far[j],nlo=r.low[j+1],nhi=r.far[j+1],out=[2,14,14,17,9,4+5*r.c][j];
      need("original equation "+i+"/"+j,nlo===Math.floor((x+lo)/10)&&hi===Math.floor((x+nhi)/10)&&out===(x+lo)%10+(x+nhi)%10);
    }
    for(let width=6;width<=9;width++)need("reflection rejects width"+width+" profile"+i,r.source[width-6]!==r.source[5]);
  }
  const five=new Set(rows.map(r=>JSON.stringify(r.source.slice(0,5))));
  need("both neutral fifths retained",same([...five],["[1,7,7,8,9]","[1,7,7,8,14]"]));
  for(const raw of five){const q=JSON.parse(raw);for(let width=5;width<=8;width++)need("first-five reflection "+width+"/"+raw,q[width-5]!==q[4]);}
  let growBad=0;for(let x=0;x<=18;x++)for(let z=0;z<2;z++)if(14===(x+1)%10+(11+z)%10)growBad++;
  need("first growing pair impossible",growBad===0);
  const bt=at("input/api/BTenEighteenZeroNineReturn.lean.txt");
  for(const name of ["NgCell","ng_cell","ng_old_inverse","ng_0_1_9","nongrowing_next_cut"])need("exact private API "+name,new RegExp("private (?:theorem|def) "+name+"\\b").test(bt));
  need("private defining module bound",source.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&source.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
  const frame=at("input/api/Actual196FourteenSourceNineReturnSlice01.lean.txt");
  for(const name of ["prefix_two","image_two","overflow_uncons","short_forward_nongrowing","nongrowing_prefix","actual_width_four_positive"])need("exact frame API "+name,new RegExp("theorem "+name+"\\b").test(frame));
  need("actual predecessor full API",at("input/api/ZeroGapASecondActual.lean.txt").includes("theorem previous_columns (t L : Nat)"));
  need("actual terminal raw API",at("input/api/ActualPrefix.lean.txt").includes("theorem actual_noOverflow"));
  need("state full definition",at("input/api/Agent107TransducerDefs.lean.txt").includes("def actualState (L : Nat) (q : Nat → Nat) (i : Nat)"));
  need("one-seven-seven-nine is different fourth",at("input/prior_art/OneSevenSevenNine.lean.txt").includes("[1,7,7,9]"));
  need("high exclusion retains guard",at("input/prior_art/OneSevenSevenHigh.lean.txt").includes("(hv : 12 ≤ v)"));
  return {schema:"p196-source-author-checks-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_METADATA_AND_NEW_SCALAR_ONLY":"AUTHOR_CHECK_FAILURE",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,native_actions:0,accepted_proof_replay:0,object_reads:0,python_execution:false,lean_execution:false};
}
return check;
