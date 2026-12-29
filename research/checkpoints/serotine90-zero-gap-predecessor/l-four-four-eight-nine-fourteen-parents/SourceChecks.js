function checkL9L14MSource(I,U) {
  const obs=[],get=r=>I.pool[I.roles[r]],s=get("source").body,a=get("audit").body,p=get("parent").body;
  const norm=x=>x.replace(/\s+/g,"");
  const add=(name,pass,detail)=>obs.push({name,pass:!!pass,detail});
  const W=JSON.parse(get("construction").body),M=JSON.parse(get("map").body),V=JSON.parse(get("inverse").body);
  const exact=w=>{const r=U.rawIdentity(U.utf8Encode(w.body,33554432));return["bytes","computed_git_blob","sha256"].every(k=>r[k]===w.record[k]);};
  add("Frozen complete source context",Object.values(I.pool).every(exact)&&I.roles.source==="b8d0434feb3127972671a3b47ee129b31445bb55"&&I.roles.audit==="065b27e25780410ccdfa0ac0eeb2cd0473674142","All direct body identities, including selected pair.");
  function decl(t,name){
    const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(t);
    if(!m)return null;
    const rest=t.slice(m.index+1),n=rest.search(/\n(?:private )?theorem |\n\/--|\n#print axioms|\nend /);
    return t.slice(m.index,n<0?t.length:m.index+1+n).trimEnd();
  }
  const names=["fringe_carry_equations","fringe_nongrowing_equation","canonical_next_map","bit_one","one_step_clock","scalar_four","scalar_eight","scalar_nine"];
  add("Eight literal declarations",names.every(n=>decl(s,n)!==null&&decl(s,n)===decl(p,n)),names);
  const start=p.indexOf("  have hIndex (a : Nat)",p.indexOf("theorem no_nongrowing_l_448918"));
  const end=p.indexOf("  have hDiv3",start);
  const prefix=p.slice(start,end).replaceAll("_hQ0","hQ0").replaceAll("_hQ1","hQ1").replaceAll("_hQ2","hQ2");
  add("Initial-column proof construction",prefix===W.fragments.common_prefix&&decl(s,"nongrowing_initial_columns").includes(prefix.trimEnd())&&s.includes("⟨hQ0,hQ1,hQ2,hLow1,hLow2,hLow3,hBack1,hBack2,hBack3⟩"),"Only the three coefficient hypothesis names are exposed in the copied proof prefix.");
  const endpoints=[
    ["nongrowing_l_nine_fourteen_profile",W.templates.rawHeader,W.templates.rawResult,["q","N","hq","hN","hZero","hWord"]],
    ["l_four_four_eight_nine_fourteen_parents",W.templates.actualHeader,W.templates.actualResult,["n","t","hn","ht","m","l","M","L","hm","hl","hL","hWord"]]
  ];
  const examples=[...a.matchAll(/^example\b/gm)];
  const auditOK=endpoints.every(([name,header,result,args],i)=>{
    const d=decl(s,name);if(!d)return false;
    const sourceType=d.slice(("theorem "+name).length,d.indexOf(" := by"));
    const from=examples[i]?.index;if(from===undefined)return false;
    const st=from+"example".length,sp=a.indexOf(" :=",st);
    return norm(sourceType)===norm(header+" :\n    "+result)&&norm(a.slice(st,sp))===norm(sourceType)&&a.includes("  "+name+" "+args.join(" ")+"\n");
  });
  add("Full raw6 and canonical12 audits",examples.length===2&&auditOK&&endpoints.every(([name])=>[s,a].every(t=>t.includes("#print axioms "+name))),"Complete dependent statements, results, ordered operands and queries.");
  function bounded(kind,ys){
    let tested=0;const satisfying=[],bad=[];
    for(const y of ys)for(let x=0;x<=18;x++)for(let c=0;c<=1;c++)for(let b=0;b<=1;b++){
      tested++;
      const reflected=kind==="high"?1:0;
      const base=c===Math.floor(x/10)&&reflected===Math.floor((x+b)/10);
      const equation=y+10*(c+reflected)===2*x+b;
      if(!base||!equation)continue;
      const tuple=[y,x,c,b];satisfying.push(tuple);
      const permitted=kind==="fourteen"?[[14,7,0,0]]:kind==="high"?[[15,17,1,1],[17,18,1,1],[16,18,1,0]]:[[14,7,0,0],[17,8,0,1],[16,8,0,0],[18,9,0,0]];
      if(!permitted.some(z=>JSON.stringify(z)===JSON.stringify(tuple)))bad.push(tuple);
    }
    return{tested,satisfying,counterexamples:bad};
  }
  for(const[k,name,ys]of[["fourteen","scalar_fourteen",[14]],["high","scalar_high_tails",[15,17,16]],["low","scalar_low_tails",[14,17,16,18]]]){
    const t=decl(s,name),r=bounded(k,ys);
    const explicit=t&&["(_hx : x ≤ 18)","(_hcb : c ≤ 1)","(_hb : b ≤ 1)","(_hc : c = x / 10)"].every(x=>t.includes(x));
    add("New bounded implication "+name,explicit&&r.counterexamples.length===0,r);
  }
  const native=JSON.parse(get("parent_native_complete").body);
  add("Exact existing no18 supplier",s.includes("P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing.no_nongrowing_l_448918\n        q N hq hN hZero h0 h1 h2 h3 h4")&&native.status==="THREEPASS_EXACT_SELECTED_TARGET"&&native.source.git_blob===I.roles.parent&&native.audit.git_blob===I.roles.parent_audit&&native.result==="23fb681d91860b6b09c7624a6eda17e7e866f6c4","Whole native receipt reused without any target or dependency execution.");
  const raw=decl(s,"nongrowing_l_nine_fourteen_profile");
  add("Seven correlated nongrowing rows",M.rows.length===7&&M.rows.every(r=>{
    const tail="(nextColumns q N 4 = "+r.L[4]+" ∧ q 4 = "+r.M[4]+" ∧ carry q 5 = "+r.low5+" ∧ backCarry q N 5 = "+r.back5+")";
    const head="nextColumns q N 3 = "+r.L[3]+" ∧ q 3 = "+r.M[3]+" ∧ carry q 4 = "+r.low4+" ∧ backCarry q N 4 = "+r.back4;
    return raw.includes(tail)&&raw.includes(head);
  })&&raw.includes("(hDigit 4 (by decide)) (hLowBit 5 (by decide)) (hBit 5)")&&raw.includes("hDiv4 hStep4 hEq4'"),"Five distinct coefficient words remain seven output/carry correlations; every last-column operand is bounded.");
  const actual=decl(s,"l_four_four_eight_nine_fourteen_parents");
  add("SAME canonical phase split",[
    "(ht : 1 ≤ t)","canonical_next_map n (t - 1) m l M L hm hlNext",
    "rw [one_step_clock t ht]","(columnSum m M) M hmA hM5 hZero hOutWord",
    "simpa only [hMap 3 (hIndex 3 (by decide)),hMap 4 (hIndex 4 (by decide))]",
    "Or.inr ⟨hGrow,hML.symm⟩"
  ].every(x=>actual.includes(x))&&W.templates.actualResult.endsWith("(carry (columnSum m M) M = 1 ∧ L = M + 1))")&&M.actual.growing_additional_coefficient_constraints.length===0,"Full map shared by both branches, t1 retained, no growing M1 constraint.");
  const inverseOK=Object.values(V.pool).every(exact)&&V.pairs.length===2&&V.counts.forward_steps===4&&V.pairs.every(pair=>{
    return pair.forward_steps.every((step,k)=>step.from===pair.ordered_versions[k]&&step.to===pair.ordered_versions[k+1]&&V.pool[step.from]&&V.pool[step.to])&&
      JSON.stringify(pair.reverse_steps)===JSON.stringify(pair.forward_steps.map(x=>({from:x.to,to:x.from})).reverse());
  });
  add("Whole construction inverse",inverseOK&&V.pairs[0].ordered_versions.at(-1)===I.roles.source&&V.pairs[1].ordered_versions.at(-1)===I.roles.audit,"Two pairs, four forward/reverse steps, five complete bodies; no prefix inverse evaluation.");
  add("Scope and source-only boundary",s.startsWith("import P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing\n")&&[s,a].every(t=>t.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"))&&!/\b(sorry|admit|native_decide|unsafe)\b/.test(s)&&!/^axiom\b/m.test(s)&&!s.includes("PrefixInverse")&&I.prior_comparison_invocations===0&&I.source_corrections_after_first===0,"No extra guard, age, occurrence, rank or growing-phase exclusion; first source remains fixed.");
  return{schema:"p196-L9L14-M-author-checks-v1",invocation:1,observations:obs,total:obs.length,passed:obs.filter(x=>x.pass).length,failed:obs.filter(x=>!x.pass).length,pass:obs.every(x=>x.pass),bounded_new_scalar_assignments:608,old_scalar_checks_replayed:0,Lean_calls:0,native_calls:0,inverse_enumerations:0,rank_computations:0,ancestor_replays:0};
}

