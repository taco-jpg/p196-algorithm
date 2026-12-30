function verifySource263(input) {
  const U=(0,eval)(input.typeUtilities+"\n({parseLean,binders,makeDefinitions,expand,canonicalAst,literalDeclaration})");
  const defs=U.makeDefinitions([input.source242,input.source258,input.source]);
  const rows=[]; const add=(id,pass,detail)=>rows.push({id,pass:Boolean(pass),detail});
  const eq=(a,b)=>JSON.stringify(U.canonicalAst(a))===JSON.stringify(U.canonicalAst(b));
  const names=["same_selected_one_ten_next_support","same_existing_lower_four_first_exit_one_ten_next_support"];
  const declarations=names.map(name=>({name,source:U.literalDeclaration(input.source,name),audit:U.literalDeclaration(input.audit,name+"_literal")}));
  for(const d of declarations) {
    const a=U.binders(d.source.header),b=U.binders(d.audit.header);
    add(d.name+".arity",a.length===22&&b.length===22,"Complete22 input binders on both current source and full literal.");
    a.forEach((x,i)=>add(d.name+".binder."+i,b[i]&&x.name===b[i].name&&eq(U.expand(x.type,defs),b[i].type),x.name));
    add(d.name+".entire_result",eq(U.expand(U.parseLean(d.source.result),defs),U.parseLean(d.audit.result)),"Whole expanded result, not selected conjuncts.");
    const apply="exact "+d.name+" "+a.map(x=>x.name).join(" ");
    add(d.name+".ordered_application",input.audit.includes(apply),"All22 ordered arguments supplied.");
  }
  const parent=U.binders(U.literalDeclaration(input.source258,"same_selected_zero_six_next_support").header);
  const first=U.binders(declarations[0].source.header);
  first.forEach((b,i)=>add("parent_input."+i,parent[i]&&parent[i].name===b.name&&eq(parent[i].type,b.type),b.name));
  add("guard_not_new_input",first.length===22&&!first.some(b=>b.name==="eighteen"||b.name==="upperPort"),"PriorQ18 is a conclusion guard, not a new binder.");
  const result=U.parseLean(declarations[0].source.result);
  add("whole_exit_retained",result.k==="op"&&result.op==="∧"&&eq(U.expand(result.a,defs),U.expand(U.parseLean("LowerFourMatchedExit P U W L finish"),defs)),"Entire original selected exit is the first conjunct.");
  const oldRun=U.expand(U.parseLean("LowerFourFirstMatchedExit P U W L start"),defs);
  const joined=U.expand(U.parseLean(declarations[1].source.result),defs);
  add("same_finish_entire_run",joined.k===oldRun.k&&joined.body.k==="op"&&joined.body.op==="∧"&&eq({...joined,body:joined.body.a},oldRun),"Same quantified finish retains every old interval, run and endpoint field.");
  function blocks(body) {
    const ms=[...body.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)/gm)];
    return ms.map((m,i)=>({name:m[1],text:body.slice(m.index,ms[i+1]?.index??body.indexOf("\n#check",m.index)).trimEnd()}));
  }
  const a=blocks(input.initial),b=blocks(input.source);
  add("declaration_inventory",a.length===38&&b.length===38&&JSON.stringify(a.map(x=>x.name))===JSON.stringify(b.map(x=>x.name)),"All38 declarations remain in order.");
  a.forEach((x,i)=>{const y=b[i],isDef=x.text.startsWith("def "),stop=isDef?":=":":= by";add("prefreeze_header."+x.name,x.text.slice(0,x.text.indexOf(stop))===y.text.slice(0,y.text.indexOf(stop)),"Exact header and complete result text.");if(x.name!=="same_selected_one_ten_next_support")add("prefreeze_body."+x.name,x.text===y.text,"Unaffected complete declaration.");});
  const d=input.delta.groups[0];
  add("delta_single_group",input.delta.groups.length===1,"Five explicit local type normalizations in one insertion span.");
  add("delta_forward",input.initial.split(d.before).length===2&&input.initial.replace(d.before,d.after)===input.source,"Whole forward equality.");
  add("delta_inverse",input.source.split(d.after).length===2&&input.source.replace(d.after,d.before)===input.initial,"Whole inverse equality.");
  const donor=blocks(input.source259);
  for(const name of ["row_bit","row_high","row_low","row_ng","row_grow","room_after_nonhead"])add("reuse."+name,b.find(x=>x.name===name)?.text===donor.find(x=>x.name===name)?.text,"Exact donor declaration; zero new mathematical credit.");
  add("sole_import",JSON.stringify(input.source.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111GlobalSmallModFiveCore"]),"No source245 or full31 import.");
  add("core_supported_tactics",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|by_contra)\b|#eval|run_tac/.test(input.source)),"No prohibited placeholder, unsafe or unsupported tactic.");
  add("source_query_count",(input.source.match(/^#check /gm)||[]).length===2&&(input.source.match(/^#print axioms /gm)||[]).length===2,"4source outputs.");
  add("audit_query_count",(input.audit.match(/^#check /gm)||[]).length===2&&(input.audit.match(/^#print axioms /gm)||[]).length===2,"4full-literal outputs.");
  for(const name of names){const block=b.find(x=>x.name===name).text;add("public_no_omega."+name,!/\bomega\b/.test(block.slice(block.indexOf(":= by")+5)),"No arithmetic tactic receives the full existential/row context.");}
  add("actual_phase_supplier",input.source.includes("same_matched_ancestor_phase_step P U W j 1"),"Existing SAME phase transition.");
  add("run_supplies_eighteen",input.source.includes("states finish after (Nat.le_refl _)")&&input.source.includes("attached.2 eighteen"),"Guard obtained at the retained finish.");
  add("typed_growing_joins",["change B j=10 at bTen","change carry B k=1 at bLowK","change carry C k=0 at cLowK","change carry Q k=1 at qLowK","change B k=(Q k+1)%10+(Q k+d)/10 at bNext"].every(x=>input.source.includes(x)),"All five selected aliases explicit.");
  add("internal_room",input.source.includes("room_after_nonhead P W k hP room hP0 nonhead"),"No added caller-room premise.");
  add("actual_smallness",input.source.includes("same_two_nongrowing_small_ports B (L+1) k hB kN hcB hcC")&&input.source.includes("same_two_nongrowing_local_small_iff B (L+1) k hB kN hcB hcC"),"Both iff and residue support consume the actual B/C/D chain.");
  return {schema:"source263-author-data-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,all_pass:rows.every(x=>x.pass),rows};
}
