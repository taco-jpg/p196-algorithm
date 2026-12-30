function verifySource251(ctx){
 const rows=[];const check=(name,pass,detail)=>{rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const same=(a,b)=>JSON.stringify(canonicalAst(a))===JSON.stringify(canonicalAst(b));
 const source=ctx.source,audit=ctx.audit,defs=makeDefinitions(ctx.definition_sources.concat([source]));
 const pairs=[
  ["same_matched_six_eighteen_return_residual_next_support","same_matched_six_eighteen_return_not_fifteen"],
  ["same_small_low110_four_six_eleven_base_six_residual_next_support","same_small_low110_four_six_eleven_base_six_fifteen_exclusion"]
 ];
 const contracts=[];
 check("sole direct project import is exact source250",source.match(/^import .+$/gm)?.join("\n")==="import OneEightLow111FourBaseSixFifteenExclusion");
 check("sole full audit import is current source251",audit.match(/^import .+$/gm)?.join("\n")==="import OneEightLow111FourBaseSixResidualNextSupport");
 check("exact two public declarations",JSON.stringify([...source.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]))===JSON.stringify(pairs.map(x=>x[0])));
 check("no forbidden proof escape",!(/\b(?:sorry|admit|axiom|native_decide)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,""))));
 check("source retains strict async and implicit configuration",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
 check("source-only status retained",source.includes("SOURCE_ONLY_UNCOMPILED")&&audit.includes("SOURCE_ONLY_UNCOMPILED"));
 for(const [name,oldName]of pairs){
  const a=literalDeclaration(source,name),b=literalDeclaration(audit,"literal_"+name),old=literalDeclaration(ctx.parent_source,oldName);
  const aa=binders(a.header),bb=binders(b.header),oo=binders(old.header),used=new Set();
  check(name+" exact original17 and literal17 arity",aa.length===17&&bb.length===17&&oo.length===17);
  for(let i=0;i<aa.length;i++){
   check(name+" retained original binder name "+i,aa[i].name===oo[i].name);
   check(name+" retained original complete input type "+aa[i].name,same(aa[i].type,oo[i].type));
   check(name+" literal binder name "+i,aa[i].name===bb[i].name);
   check(name+" complete expanded literal input "+aa[i].name,same(expand(aa[i].type,defs,used),bb[i].type));
  }
  const result=parseLean(a.result),literal=parseLean(b.result);
  check(name+" exact entire previous public result as first conjunct",result.k==="op"&&result.op==="∧"&&same(result.a,parseLean(old.result)));
  check(name+" whole expanded literal result",same(expand(result,defs,used),literal));
  const allowed=new Set(["Nat","Admissible","nextColumns","carry","False",...aa.map(x=>x.name)]);
  function freeNames(t,bound=[]){if(t.k==="id")return bound.includes(t.v)?[]:[t.v];if(t.k==="num")return[];if(t.k==="app")return freeNames(t.f,bound).concat(freeNames(t.x,bound));if(t.k==="op")return freeNames(t.a,bound).concat(freeNames(t.b,bound));return freeNames(t.body,bound.concat([t.v]));}
  const remaining=[...new Set(freeNames(literal))].filter(x=>!allowed.has(x));
  check(name+" full literal contains no unresolved project predicate",remaining.length===0,remaining);
  contracts.push({source:name,literal:"literal_"+name,arity:aa.length,full_input_names:aa.map(x=>x.name),used_definitions:[...used].sort(),literal_result_token_count:lexLean(b.result).length});
 }
 const phaseParams={Matched:["P","W","i","base"],LowerMismatch:["P","W","i"],UpperMismatch:["P","W","i"]};
 for(const name of Object.keys(phaseParams))check("exact retained phase template "+name,JSON.stringify(defs[name].params)===JSON.stringify(phaseParams[name]));
 const oldDefs=makeDefinitions(ctx.definition_sources),newBase=defs.BaseTwoExhaustiveFiniteReturnWithSixNextSupport.ast,oldBase=oldDefs.BaseTwoExhaustiveFiniteReturnWithSixExclusion.ast;
 check("same later existential finish and base retained",newBase.k==="∃"&&newBase.body.k==="∃"&&oldBase.k==="∃"&&oldBase.body.k==="∃"&&newBase.v===oldBase.v&&newBase.body.v===oldBase.body.v);
 check("complete later parent body retained under same two witnesses",newBase.body.body.k==="op"&&newBase.body.body.op==="∧"&&same(newBase.body.body.a,oldBase.body.body));
 const newFirst=defs.LowerFourFirstMatchedExitWithBaseTwoSixNextSupport.ast,oldFirst=oldDefs.LowerFourFirstMatchedExitWithBaseTwoSixExclusion.ast;
 check("same original first existential retained",newFirst.k==="∃"&&oldFirst.k==="∃"&&newFirst.v===oldFirst.v);
 check("complete first-exit parent body retained under same witness",newFirst.body.k==="op"&&newFirst.body.op==="∧"&&same(newFirst.body.a,oldFirst.body));
 const copyNames=ctx.copied_private_helpers.map(x=>x.name);
 check("seven exact copied helper names unique",copyNames.length===7&&new Set(copyNames).size===7);
 function declarationBody(raw,name){
  const ms=[...raw.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)],i=ms.findIndex(m=>m[1]===name);
  if(i<0)throw Error("missing declaration "+name);
  const end=i+1<ms.length?ms[i+1].index:raw.indexOf("\n#check",ms[i].index);
  return raw.slice(ms[i].index,end<0?raw.length:end).trimEnd()+"\n";
 }
 for(const x of ctx.copied_private_helpers)check("exact private copy "+x.name,declarationBody(source,x.name)===x.body&&x.new_proof_credit===0);
 for(const [name]of pairs)check(name+" no large-context omega in public proof",!(/\bomega\b/.test(declarationBody(source,name).split(":= by").slice(1).join(":= by"))));
 const wrapper=declarationBody(source,pairs[1][0]);
 check("wrapper calls exact250 parent once",wrapper.split("same_small_low110_four_six_eleven_base_six_fifteen_exclusion").length-1===1);
 check("wrapper reuses the selected first finish",wrapper.includes("obtain ⟨finish,parentBody,atSix⟩ := previous.2 qFour uSix qEleven")&&wrapper.includes("refine ⟨finish,⟨parentBody,atSix⟩,?_⟩"));
 const attachment=declarationBody(source,"existing_exhaustive_six_next_attachment");
 check("later attachment reuses selected finish/base",attachment.includes("obtain ⟨finish,base,parentBody,atSix⟩ := state")&&attachment.includes("refine ⟨finish,base,⟨parentBody,atSix⟩,?_⟩"));
 check("later Q18 guard remains original start not endpoint",attachment.includes("middle_not_eighteen (Q i) middle.1 initialEighteen")&&attachment.includes("intro initialEighteen baseSix"));
 check("later endpoint projection retains exact original18 branch",attachment.includes("parentBody.1.2.2.2.2.2.2")&&attachment.includes("have current := eighteen.2.2.2"));
 check("direct generic result attaches under same later index",attachment.includes("same_matched_six_eighteen_return_residual_next_support P U W L finish"));
 const generic=declarationBody(source,pairs[0][0]);
 check("existing source250 generic result retained once",generic.split("same_matched_six_eighteen_return_not_fifteen").length-1===1);
 check("actual same-P phase call keeps exact original index/base6",generic.includes("same_matched_ancestor_phase_step P U W i 6 hP room"));
 check("room is original endpoint room",generic.includes("change j<W at room")&&generic.includes("inside_extended j W L hLW room"));
 check("lower and upper accepted HeadTen APIs applied directly",generic.includes("same_head_ten_lower_reflected_one P U W L j")&&generic.includes("same_head_ten_upper_reflected_zero P U W L j"));
 check("all three no-overflow rows use current lows110",generic.includes("simpa only [uLow] using step")&&generic.includes("simpa only [tLow] using step")&&generic.includes("simpa only [rLow,Nat.add_zero] using step"));
 check("actual predecessor high carry equations feed qBalance",generic.includes("rw [highU,highT,highR] at endpointBalance"));
 check("all scalar actual aliases passed positionally",generic.includes("six_residual_next_scalar (U j) (T j) (R j) (Q i) (Q j) a b c")&&generic.includes("bounds.1 bounds.2 aBit bBit cBit tRow rRow qRow qBalance lowerBit upperBit"));
 const support=declarationBody(source,"SixReturnResidualNextSupport");
 for(const q of [8,9,10,11,12,13,14])check("explicit surviving Q"+q+" next phase clause",support.includes("(Q i="+q+" →"));
 check("Q8 and Q9 distinct actual reflected R outcomes",support.includes("a=0 ∧ b=0 ∧ c=0")&&support.includes("a=0 ∧ b=0 ∧ c=1"));
 check("successor18 recurrence restriction exported exactly",support.includes("(Q j=18 → Q i=8 ∨ Q i=10 ∨ Q i=12)"));
 check("free actual a/b/c retained from exact next reflected cuts",support.includes("let a := carry U (L-(j+1))")&&support.includes("let b := carry T (L-(j+1))")&&support.includes("let c := carry R (L-(j+1))"));
 check("no new j+1<W premise in support",!support.includes("j+1<W"));
 check("all physical next-low equations exported",support.includes("carry U (j+1)=(U j+1)/10")&&support.includes("carry T (j+1)=(T j+1)/10")&&support.includes("carry R (j+1)=R j/10"));
 const scalar=declarationBody(source,"six_residual_next_scalar");
 check("finite scalar proof enumerates12 actual u values",scalar.includes("u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨")&&scalar.includes("u=12 ∨ u=13 ∨ u=14 ∨ u=15 ∨ u=16"));
 check("finite scalar proof substitutes all dependent row quantities",scalar.includes("all_goals subst t r s q")&&scalar.includes("all_goals decide")&&!scalar.includes("native_decide"));
 check("lower/upper reflected restrictions are derived scalar implications",scalar.includes("(u=5 → a=1) → (u=16 → a=0) →"));
 const queryNames=pairs.map(x=>x[0]);
 const expectedSource=queryNames.flatMap(x=>["#check "+x,"#print axioms "+x]);
 const expectedAudit=queryNames.flatMap(x=>["#check literal_"+x,"#print axioms literal_"+x]);
 check("exact4 source output commands",JSON.stringify(source.match(/^#(?:check|print axioms).*$/gm))===JSON.stringify(expectedSource));
 check("exact4 full literal output commands",JSON.stringify(audit.match(/^#(?:check|print axioms).*$/gm))===JSON.stringify(expectedAudit));
 for(const name of ["same_head_ten_lower_reflected_one","same_head_ten_upper_reflected_zero"]){
  const d=literalDeclaration(ctx.reflected_source,name);check("exact accepted13 input inventory "+name,binders(d.header).length===13);
 }
 const phase=literalDeclaration(ctx.phase_source,"same_matched_ancestor_phase_step");
 check("phase supplier exact strict successor room",phase.header.includes("(hi : i + 1 < V)"));
 check("phase supplier actual SAME predecessor emissions",phase.result.includes("P (i + 1) = base + nextBase")&&phase.result.includes("P (i + 1) + 1 = base")&&phase.result.includes("P (i + 1) = base + 10"));
 check("new scalar DATA all96 closed cases retained",ctx.scalar_data.checked_closed_cases===96&&ctx.scalar_data.passed===96&&ctx.scalar_data.failed===0);
 check("all88 compatible necessary rows retained",ctx.scalar_data.compatible_rows===88&&ctx.necessary_rows.rows.length===88);
 check("every surviving Q has a retained compatible local row",[8,9,10,11,12,13,14].every(q=>ctx.necessary_rows.rows.some(x=>x.priorQ===q)));
 check("local rows are explicitly not global trajectories",ctx.necessary_rows.scope.includes("Not a global example")&&ctx.scalar_data.role.includes("not a global trajectory"));
 return {schema:"p196-source251-focused-author-interface-data-v1",author:"/root/cap_continuation",independent:false,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,contracts,new_scalar_DATA:{closed_cases:96,compatible_rows:88,pass_count:96,native_claim:false},old_source250_or_other_suites_executed:0,native:0,provider:0,ref:0};
}
