function checkSource282(input) {
  const {source,audit,parent,parentAudit,phase,foundation,typeTools,definitions,helperNames}=input;
  const R=new Function(typeTools.reader.text+";return makeTypeReader();")();
  const norm=R.normalizer(definitions),plain=R.normalizer({});
  const rows=[];
  function check(id,pass,details){rows.push({id,pass:!!pass,details});}
  const names=["same_zero_nine_low100_has_finite_first_exit","same_selected_five_four_nine_has_finite_low100_return"];
  names.forEach((name,k)=>{
    const d=R.declaration(source,name),a=R.declaration(audit,"literal_"+name),expected=[18,22][k];
    check(name+".arity",d.groups.length===expected&&a.groups.length===expected);
    d.groups.forEach((g,i)=>check(name+".binder."+i,g.name===a.groups[i].name&&JSON.stringify(norm(g.ast))===JSON.stringify(plain(a.groups[i].ast)),{name:g.name}));
    check(name+".complete_literal",JSON.stringify(norm(d.resultAst))===JSON.stringify(plain(a.resultAst)));
  });
  const attached=R.declaration(source,names[1]),old=R.declaration(parent,"same_selected_five_four_nine_returns_zero_or_lower");
  check("whole_original22_header",JSON.stringify(attached.groups)===JSON.stringify(old.groups));
  check("whole280_result_left",attached.resultAst[0]==="op"&&attached.resultAst[1]==="∧"&&JSON.stringify(attached.resultAst[2])===JSON.stringify(old.resultAst));
  const oldLiteral=R.declaration(parentAudit,"literal_same_selected_five_four_nine_returns_zero_or_lower");
  check("definition_map_parent_literal_join",old.groups.every((g,i)=>JSON.stringify(norm(g.ast))===JSON.stringify(plain(oldLiteral.groups[i].ast)))&&JSON.stringify(norm(old.resultAst))===JSON.stringify(plain(oldLiteral.resultAst)));
  const found=new Set();
  function reach(ast){if(!Array.isArray(ast))return;if(ast[0]==="id"&&definitions[ast[1]]&&!found.has(ast[1])){found.add(ast[1]);reach(definitions[ast[1]].ast);}for(const x of ast)if(Array.isArray(x))reach(x);}
  names.forEach(n=>{const d=R.declaration(source,n);d.groups.forEach(g=>reach(g.ast));reach(d.resultAst);});
  check("definition_reach",Object.keys(definitions).length===16&&found.size===15&&!found.has("UpperMismatch"),{entries:16,reached:found.size,unused:Object.keys(definitions).filter(n=>!found.has(n))});
  check("admissible_actual_definition",JSON.stringify(plain(R.defFrom(foundation,"Admissible").ast))===JSON.stringify(plain(definitions.Admissible.ast)));
  function decl(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error(name);const tail=src.slice(m.index),n=/\n(?=(?:private )?(?:theorem|def) |#check |#print |end )/m.exec(tail);return tail.slice(0,n?n.index:tail.length).trimEnd();}
  helperNames.forEach(n=>check("copied_helper."+n,decl(source,n)===decl(parent,n)));
  const step=R.declaration(source,"zero_nine_low100_step").body,finite=R.declaration(source,names[0]).body,attach=attached.body;
  check("sole_import",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111FiveFourNineZeroOrLowerReturnCore"]));
  check("audit_import",JSON.stringify(audit.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111ZeroNineLow100FiniteExitCore"]));
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"])check("option."+option,source.includes("set_option "+option)&&audit.includes("set_option "+option));
  check("source_queries",source.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x)).length===4);
  check("literal_queries",audit.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x)).length===4);
  check("no_unproved_or_native_escape",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide)(\s|$)/m.test(source+"\n"+audit));
  check("parent_called_once",attach.split("have parent := same_selected_five_four_nine_returns_zero_or_lower").length===2);
  check("same_parent_projection",attach.includes("parent.2 pOne qEleven uNineBefore qFifteen uFive qFour qNineBefore"));
  check("same_eight_index",definitions.FiveFourNineFiniteReturn.raw.body.includes("let n := (((((finish+1)+1)+1)+1)+1)\n  let j := n+1\n  let k := j+1\n  let l := k+1"));
  check("Q_high_derived_from_growing_row",attach.includes("row_grow Q L k hQ lL hcQ")&&attach.includes("nine_growing_reflected_one")&&attach.includes("nine_high_reflected_one"));
  check("lower_alternative_retained",attach.includes("· exact Or.inr lower"));
  check("generic_finite_called_once",attach.split("have finite := same_zero_nine_low100_has_finite_first_exit").length===2);
  check("actual_phase_API",step.includes("same_matched_ancestor_phase_step P U W i base")&&phase.includes("theorem same_matched_ancestor_phase_step"));
  check("internal_current_room",step.includes("room_after_nonhead P W i hP inside hP0 currentNotHead"));
  check("internal_exit_room",step.includes("room_after_nonhead P W j hP jW hP0 nextNotHead"));
  check("Q_carry_retained",step.includes("row_high Q L j hQ jL")&&step.includes("using row_low Q i")&&step.includes("aZero,bOne,cOne,jQLow,dOne"));
  check("three_actual_row_emissions",["row_ng U L j hU jL hcU","row_ng T L j hT jL hcT","row_ng R L j hR jL hcR"].every(x=>step.includes(x)));
  check("no_full_context_omega",!(/\bomega\b/.test(step)||/\bomega\b/.test(attach)));
  check("strong_induction",finite.includes("induction fuel using Nat.strongRecOn"));
  check("strict_measure",finite.includes("next_fuel_smaller W k fuel nextInside measured")&&finite.includes("ih (W-(k+1)) smaller (k+1) rfl next"));
  check("every_frame",finite.includes("simpa only [first] using current")&&finite.includes("states s (interval_after_start k s startBound first) endBound"));
  check("every_edge",finite.includes("simpa only [first] using edge")&&finite.includes("edges s (interval_after_start k s startBound first) endBound"));
  check("first_nonnine_exit",definitions.ZeroNineLow100Frame.raw.body.includes("U i=9")&&definitions.ZeroNineLow100Exit.raw.body.includes("U j≠9"));
  check("strict_exit_room",definitions.ZeroNineLow100FirstExit.raw.body.includes("finish+2<W")&&definitions.ZeroNineLow100Exit.raw.body.includes("j+1<W"));
  check("no_new_existence_premise",R.declaration(source,names[0]).groups.at(-1).name==="state"&&R.declaration(source,names[0]).groups.every(g=>!["room","existsFinish","finite","fuel"].includes(g.name)));
  const scalar=[];
  for(let u=0;u<=9;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let d=0;d<=1;d++){
    const t=(u+1)%10+(u+a)%10,r=t%10+(t+b)%10,q=r%10+(r+c)%10;
    const applies=Math.floor((u+a)/10)===0&&Math.floor((t+b)/10)===1&&Math.floor((r+c)/10)===1&&Math.floor((q+d)/10)===1;
    const conclusion=[4,6,8,9].includes(u)&&q>=9&&(u!==9||(t===9&&r===9&&q===9&&a===0&&b===1&&c===1&&d===1));
    scalar.push({u,t,r,q,a,b,c,d,applies,conclusion,pass:!applies||conclusion});
  }
  check("scalar_160_cells",scalar.length===160&&scalar.every(x=>x.pass),{cells:scalar.length,applicable:scalar.filter(x=>x.applies).length});
  check("exact_scalar_support",JSON.stringify([...new Set(scalar.filter(x=>x.applies).map(x=>x.u))])===JSON.stringify([4,6,8,9]));
  const phases=[];
  for(const base of [0,9]){
    for(let next=0;next<=9;next++){const u=base+next,applies=[4,6,8,9].includes(u),conclusion=u===9?((base===0&&next===9)||(base===9&&next===0)):(base===0&&[4,6,8].includes(next));phases.push({base,kind:"matched",next,u,applies,pass:!applies||conclusion});}
    const u=base-1;phases.push({base,kind:"lower",u,applies:u>=0&&[4,6,8,9].includes(u),pass:!(u>=0&&[4,6,8,9].includes(u))||(base===9&&u===8)});
    phases.push({base,kind:"upper",u:base+10,applies:[4,6,8,9].includes(base+10),pass:![4,6,8,9].includes(base+10)});
  }
  check("phase_24_cases",phases.length===24&&phases.every(x=>x.pass));
  return {rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),scalar,phases,reached:[...found],qualification:"Current author static/type/DATA only; no Lean execution, full-history existence search, old-suite rerun or native acceptance."};
}
