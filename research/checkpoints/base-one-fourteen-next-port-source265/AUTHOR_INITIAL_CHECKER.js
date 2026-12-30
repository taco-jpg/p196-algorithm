function verifySource265(input) {
  const U=(0,eval)(input.typeUtilities+"\n({parseLean,binders,makeDefinitions,expand,canonicalAst,literalDeclaration})");
  const defs=U.makeDefinitions([input.source242,input.source258,input.source]);
  const rows=[];const add=(id,pass,detail)=>rows.push({id,pass:Boolean(pass),detail});
  const eq=(a,b)=>JSON.stringify(U.canonicalAst(a))===JSON.stringify(U.canonicalAst(b));
  const names=["same_selected_one_fourteen_next_support","same_existing_lower_four_first_exit_one_fourteen_next_support"];
  const current=names.map(name=>({name,source:U.literalDeclaration(input.source,name),audit:U.literalDeclaration(input.audit,name+"_literal")}));
  for(const d of current){const a=U.binders(d.source.header),b=U.binders(d.audit.header);
    add(d.name+".arity",a.length===22&&b.length===22,"Complete22 inputs.");
    a.forEach((x,i)=>add(d.name+".binder."+i,b[i]&&x.name===b[i].name&&eq(U.expand(x.type,defs),b[i].type),x.name));
    add(d.name+".whole_result",eq(U.expand(U.parseLean(d.source.result),defs),U.parseLean(d.audit.result)),"Entire expanded result.");
    add(d.name+".all_arguments",input.audit.includes("exact "+d.name+" "+a.map(x=>x.name).join(" ")),"Same22 ordered actual arguments.");
  }
  const parent=U.binders(U.literalDeclaration(input.source263,"same_selected_one_ten_next_support").header),first=U.binders(current[0].source.header);
  first.forEach((b,i)=>add("inherited_input."+i,parent[i]&&b.name===parent[i].name&&eq(b.type,parent[i].type),b.name));
  const head=U.literalDeclaration(input.head13,"same_head_ten_upper_reflected_zero"),hb=U.binders(head.header),byName=new Map(first.map(x=>[x.name,x.type]));
  add("accepted_upper_arity",hb.length===13,"Actual accepted supplier has13 explicit binders.");
  for(const name of ["P","U","W","L","hP","hU","hLW","hGrowP","hPU","hP0"]){const b=hb.find(x=>x.name===name);add("accepted_upper_input."+name,b&&byName.has(name)&&eq(b.type,byName.get(name)),name);}
  add("accepted_upper_exact_call",input.source.includes("P196.Research.HeadTenTransientReflectedCarries.same_head_ten_upper_reflected_zero\n          P U W L k hP hU hLW hGrowP hPU hP0 room upper.1"),"Exact existing supplier at the current physical k.");
  add("no_added_upper_input",!first.some(x=>x.name==="upperPort"),"Upper reflected-zero is supplied internally.");
  add("prior_q18_guard",!first.some(x=>x.name==="eighteen")&&current[0].source.result.includes("L finish=18 →"),"PriorQ18 remains a conclusion guard.");
  const result=U.parseLean(current[0].source.result);
  add("whole_exit_retained",result.k==="op"&&result.op==="∧"&&eq(U.expand(result.a,defs),U.expand(U.parseLean("LowerFourMatchedExit P U W L finish"),defs)),"Whole original exit is first conjunct.");
  const oldRun=U.expand(U.parseLean("LowerFourFirstMatchedExit P U W L start"),defs),joined=U.expand(U.parseLean(current[1].source.result),defs);
  add("same_finish_full_run",joined.k===oldRun.k&&joined.body.k==="op"&&joined.body.op==="∧"&&eq({...joined,body:joined.body.a},oldRun),"All old finite-run fields and the same quantified finish.");
  function blocks(s){const ms=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)/gm)];return ms.map((m,i)=>({name:m[1],text:s.slice(m.index,ms[i+1]?.index??s.indexOf("\n#check",m.index)).trimEnd()}));}
  const bs=blocks(input.source),donors={source259:blocks(input.source259),source263:blocks(input.source263)};
  for(const helper of input.reused){const b=bs.find(x=>x.name===helper.name),donor=donors[helper.origin===input.source263Git?"source263":"source259"].find(x=>x.name===helper.name);add("exact_helper."+helper.name,b&&donor&&b.text===donor.text,"Zero new mathematical credit.");}
  add("first_complete_frozen",input.source===input.firstComplete,"No change after complete source freeze.");
  add("two_exact_imports",JSON.stringify(input.source.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111GlobalSmallModFiveCore","import HeadTenTransientReflectedCarries"]),"No source245 assumption.");
  add("supported_identifiers_and_tactics",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|by_contra|repeat)\b|#eval|run_tac/.test(input.source)),"No placeholders, reserved repeat binder or unsupported tactic.");
  for(const name of names){const b=bs.find(x=>x.name===name);add("public_no_omega."+name,!/\bomega\b/.test(b.text.slice(b.text.indexOf(":= by")+5)),"Full existential/row context stays outside arithmetic tactics.");}
  add("source_queries",(input.source.match(/^#check /gm)||[]).length===2&&(input.source.match(/^#print axioms /gm)||[]).length===2,"4source outputs.");
  add("literal_queries",(input.audit.match(/^#check /gm)||[]).length===2&&(input.audit.match(/^#print axioms /gm)||[]).length===2,"4audit outputs.");
  add("same_matched_phase_call",input.source.includes("same_matched_ancestor_phase_step P U W j 1"),"Existing exact phase step.");
  add("internal_nonterminal_room",input.source.includes("room_after_nonhead P W k hP room hP0 nonhead"),"No extra room premise.");
  add("run_supplies_prior_eighteen",input.source.includes("states finish after (Nat.le_refl _)")&&input.source.includes("attached.2 eighteen"),"Same run supplies the guarded preceding value.");
  add("both_adjacent_smallness_calls",input.source.includes("same_two_nongrowing_local_small_iff B (L+1) j hB jN hcB hcC")&&input.source.includes("same_two_nongrowing_local_small_iff B (L+1) k hB kN hcB hcC"),"Actual previous and next B/C/D rows.");
  add("typed_previous_residue",input.source.includes("have conditionJ : TwoStepSmallResidues 4 (a+e0) (c+f0)"),"Explicit prior residue type.");
  add("small_next_carry_join",input.source.includes("have smallNext : B k≤8 → a=1 ∧ C j=9 ∧ carry C k=c"),"First coupled carry implication.");
  add("large_next_carry_join",input.source.includes("have largeNext : 10≤B k → B k≤11 → carry C k=1"),"Second coupled carry implication.");
  return {schema:"source265-current-author-data-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,all_pass:rows.every(x=>x.pass),declarations:bs.length,rows};
}
