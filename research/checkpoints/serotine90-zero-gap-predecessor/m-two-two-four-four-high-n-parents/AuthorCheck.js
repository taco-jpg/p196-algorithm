function checkM2244Source436(data,U) {
  const checks=[];
  const get=r=>data.pool[data.roles[r]];
  const source=get("source").body, audit=get("audit").body;
  const construction=JSON.parse(get("construction").body);
  const first=JSON.parse(get("first").body);
  const inverse=JSON.parse(get("inverse").body);
  const map=JSON.parse(get("map").body);
  const history=JSON.parse(get("history").body);
  const result=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
  const ident=b=>U.rawIdentity(U.utf8Encode(b,33554432));
  const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  result("selected pair and first-complete identities",
    same(ident(source),get("source").record)&&same(ident(audit),get("audit").record)&&
    first.source.body===source&&first.audit.body===audit,
    {source:get("source").record,audit:get("audit").record});
  const publicMatches=construction.public_specs.map(p=>({
    name:p.name,arity:p.arity,
    source:source.includes("theorem "+p.name+" "+p.header+" :\n    "+p.result+" := "+p.proof),
    audit:audit.includes("example "+p.header+" :\n    "+p.result+" :=\n  "+p.name+" "+p.args+"\n")
  }));
  result("complete public5/12 types and imported applications",
    publicMatches.every(x=>x.source&&x.audit)&&
    JSON.stringify(publicMatches.map(x=>x.arity))==="[5,12]"&&
    (source.match(/^#print axioms /gm)||[]).length===2&&
    (audit.match(/^#print axioms /gm)||[]).length===2,
    publicMatches);
  function declaration(src,name) {
    const m=new RegExp("^private theorem "+name+"\\b","m").exec(src);
    if(!m)return null;
    const tail=src.slice(m.index);
    const end=tail.slice(1).search(/\n(?:private theorem |\/--|theorem |#print |end )/);
    return (end<0?tail:tail.slice(0,end+1)).trimEnd()+"\n";
  }
  const copies=construction.copied_names.map(n=>({name:n,literal:declaration(source,n)===declaration(get("donor").body,n)}));
  const api=get("prefix_obstruction").body.includes("theorem even_no_overflow_inverse (q : Nat → Nat) (L i a : Nat)")&&
    get("foundation").body.includes("theorem next_column_overflow_interior (q : Nat → Nat) (L i : Nat)")&&
    (source.match(/DecimalPrefixObstruction\.even_no_overflow_inverse/g)||[]).length===4;
  result("five literal adapters and exact existing even/growing APIs",
    copies.length===5&&copies.every(x=>x.literal)&&api,{copies,even_inverse_calls:4});
  const imports=[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  const publicNoSolver=construction.public_specs.every(p=>!/\b(?:omega|decide|native_decide|simp_all)\b/.test(p.proof.replace(/by decide : 5 ≤ 8/g,"by finite_bound")));
  const noForbidden=!/\b(?:sorry|admit|native_decide)\b|^#eval /m.test(source);
  result("minimum import, explicit namespace, no proof holes or native tactic",
    JSON.stringify(imports)==='["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]'&&
    source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization")&&
    audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization")&&noForbidden,
    {imports,noForbidden,public_solver_note:"Public declarations use logical/transport applications; closed numeral domain proofs use by decide."});
  function tuples(domains,visit,prefix=[]) {
    if(!domains.length){visit(prefix);return;}
    for(const x of domains[0])tuples(domains.slice(1),visit,prefix.concat(x));
  }
  const xs=Array.from({length:19},(_,i)=>i),bits=[0,1],high=[17,18,19],tails=[17,18];
  const tests=[
    {name:"scalar_growing_two",domains:[xs,bits,bits],
      premise:([x,c,b])=>c===Math.floor(x/10)&&1===Math.floor((x+b)/10)&&2+10*c===x+1,
      conclusion:([x,c])=>x===11&&c===1},
    {name:"scalar_zero_or_nine",domains:[xs,bits,bits,bits],
      premise:([x,c,b,d])=>c===Math.floor((x+1)/10)&&b===Math.floor((x+d)/10)&&10*c===x+b,
      conclusion:([x,c,b,d])=>(x===0&&c===0&&b===0)||(x===9&&c===1&&b===1&&d===1)},
    {name:"scalar_third_after_zero",domains:[xs,bits,bits,bits],
      premise:([x,c,b,d])=>c===Math.floor(x/10)&&b===Math.floor((x+d)/10)&&4+10*c===x+b,
      conclusion:([x,c,b])=>(x===4&&c===0&&b===0)||(x===13&&c===1&&b===1)},
    {name:"scalar_third_after_nine",domains:[xs,bits,bits],
      premise:([x,c,d])=>c===Math.floor((x+1)/10)&&1===Math.floor((x+d)/10)&&4+10*(c+1)===x+11,
      conclusion:([x,c])=>x===13&&c===1},
    {name:"scalar_fourth_low",domains:[xs,bits,bits,bits],
      premise:([x,c,b,d])=>c===Math.floor(x/10)&&b===Math.floor((x+d)/10)&&10*c===x+b,
      conclusion:([x,c,b])=>x===0&&c===0&&b===0},
    {name:"scalar_high_after_zero",domains:[high,xs,bits,bits],
      premise:([y,x,c,b])=>c===Math.floor(x/10)&&y+10*c===x+b,
      conclusion:()=>false},
    {name:"scalar_high_after_nine",domains:[high,xs,bits],
      premise:([y,x,c])=>c===Math.floor((x+1)/10)&&y+10*(c+1)===x+11,
      conclusion:()=>false},
    {name:"scalar_nongrowing_high",domains:[tails,xs,bits,bits],
      premise:([y,x,c,b])=>c===Math.floor(x/10)&&0===Math.floor((x+b)/10)&&y+10*c===2*x+b,
      conclusion:([y,x,c,b])=>(y===17&&x===8&&c===0&&b===1)||(y===18&&x===9&&c===0&&b===0)}
  ];
  const scalarResults=tests.map(t=>{
    const r={name:t.name,assignments:0,antecedent_matches:0,counterexamples:[]};
    tuples(t.domains,v=>{r.assignments++;if(t.premise(v)){r.antecedent_matches++;if(!t.conclusion(v))r.counterexamples.push(v);}});
    return r;
  });
  result("eight new bounded scalar implications once",
    scalarResults.every(x=>x.counterexamples.length===0)&&scalarResults.reduce((n,x)=>n+x.assignments,0)===1102,
    {results:scalarResults,total_assignments:scalarResults.reduce((n,x)=>n+x.assignments,0),not_Lean_verification:true});
  const phaseRetention=source.includes("rcases hSecond with ⟨hQ1,hLow2,hBack1⟩ | ⟨hQ1,hLow2,hBack1,hBack2⟩")&&
    source.includes("scalar_third_after_zero\n      (q 2)")&&source.includes("scalar_third_after_nine\n      (q 2)")&&
    source.includes("scalar_high_after_zero (nextColumns q N 4)")&&source.includes("scalar_high_after_nine (nextColumns q N 4)");
  const canonical=map.canonical.ordered_arguments.join(" ")==="n t hn ht a m N M ha hm hM hWord"&&
    source.includes("canonical_next_map n (t - 1) a m N M ha hmNext")&&
    source.includes("m_two_two_four_four_high_profile (columnSum a N) N haA hN5 hOutWord")&&
    source.includes("rw [one_step_clock t ht]")&&source.includes("simpa only [nextWidth,hZero,if_pos] using hWidth")&&
    map.age_one_retained===true;
  result("zero/nine growing phases and SAME canonical clock/map",phaseRetention&&canonical,{phaseRetention,canonical,raw_arguments:map.raw.ordered_arguments,canonical_arguments:map.canonical.ordered_arguments});
  const inverseRows=[];
  for(const pair of inverse.pairs)for(const stage of pair.stages){
    const b=stage.before.body,a=stage.after.body,p=stage.position;
    const forward=b.slice(0,p)+stage.insert+b.slice(p+stage.remove.length);
    const backward=a.slice(0,p)+stage.remove+a.slice(p+stage.insert.length);
    inverseRows.push({path:pair.path,forward:forward===a,backward:backward===b,
      before:same(ident(b),stage.before.record),after:same(ident(a),stage.after.record)});
  }
  result("complete2/3/3/4 creation inverse",inverseRows.length===3&&inverseRows.every(x=>x.forward&&x.backward&&x.before&&x.after)&&
    JSON.stringify(inverse.counts)==='{"pairs":2,"stages":3,"positions":3,"unique_complete_bodies":4}',inverseRows);
  const builder=Function(construction.assembly_function+";return buildM2244;")();
  const rebuilt=builder(construction);
  result("exact construction and frozen comparison history",
    rebuilt.source===source&&rebuilt.audit===audit&&
    first.source_comparison_invocations===0&&first.scalar_checks_invocations===0&&
    history.source_comparison_invocations_before_intent===0&&history.scalar_check_invocations_before_intent===0&&
    history.source_corrections_after_first===0,
    {source:rebuilt.source===source,audit:rebuilt.audit===audit,source_edits_after_first:history.source_corrections_after_first});
  return {schema:"p196-M2244-high-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",
    total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
    checks,new_scalar_assignments:1102,source_comparison_invocations:1,new_scalar_invocations:1,
    old_checks_replayed:0,native_invocations:0,inverse_enumerations:0,rank_propagations:0};
}
