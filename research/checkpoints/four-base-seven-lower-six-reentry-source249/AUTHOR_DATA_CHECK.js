function checkSource242CurrentInterface(ctx) {
  const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass});
  const eq=(a,b)=>JSON.stringify(canonicalAst(a))===JSON.stringify(canonicalAst(b));
  const before=definitionBlocks(ctx.source242Failed),after=definitionBlocks(ctx.source242);
  for(const name of ["LowerFourRunState","LowerFourMatchedExit","LowerFourFirstMatchedExit"]){
    const a=before.find(x=>x.name===name),b=after.find(x=>x.name===name);
    add("current242 proof repair retains full definition "+name,!!a&&!!b&&JSON.stringify(a.params)===JSON.stringify(b.params)&&eq(a.ast,b.ast));
  }
  for(const name of ["same_lower_four_low010_has_finite_matched_exit","same_small_low110_four_six_eleven_lower_finite_exit"]){
    const a=literalDeclaration(ctx.source242Failed,name),b=literalDeclaration(ctx.source242,name);
    add("current242 proof repair retains full public header/result "+name,a.header===b.header&&a.result===b.result);
  }
  add("current242 full literal audit remains exact9863",fingerprint(ctx.audit242).git_blob_sha1==="9863d0448f8d9a08f93f9981ccc2a5afb8ff3365");
  add("current242 direct import unchanged",ctx.source242.match(/^import .+$/gm).join("\n")===ctx.source242Failed.match(/^import .+$/gm).join("\n"));
  return rows;
}

function verifySource249(ctx) {
  const rows=[],add=(name,pass,detail=null)=>rows.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(canonicalAst(a))===JSON.stringify(canonicalAst(b));
  const occurrences=(text,part)=>text.split(part).length-1;
  const source=ctx.source,audit=ctx.audit;
  const defs=makeDefinitions([ctx.source228,ctx.source242,ctx.source244,ctx.source246,ctx.source247,ctx.source248,source]);
  const names=["same_lower_six_zero_controlled_return","same_small_low110_four_six_eleven_base_seven_controlled_reentry"];
  const mainParent=literalDeclaration(ctx.source248,"same_small_low110_four_six_eleven_base_two_exhaustive_refinement");
  const finiteParent=literalDeclaration(ctx.source242,"same_lower_four_low010_has_finite_matched_exit");
  const interfaces=[];
  for (let ni=0;ni<names.length;ni++) {
    const name=names[ni],d=literalDeclaration(source,name),l=literalDeclaration(audit,"literal_"+name);
    const bs=binders(d.header),ls=binders(l.header),used=new Set();
    add(name+": public/full literal arity17",bs.length===17&&ls.length===17);
    for(let i=0;i<bs.length;i++){
      add(name+": literal binder name "+i,bs[i].name===ls[i].name);
      add(name+": complete expanded literal type "+bs[i].name,eq(expand(bs[i].type,defs,used),ls[i].type));
    }
    add(name+": complete expanded literal result",eq(expand(parseLean(d.result),defs,used),parseLean(l.result)));
    add(name+": exact full literal application",occurrences(audit,"  exact "+name+" "+bs.map(x=>x.name).join(" ")+"\n")===1);
    const ps=binders((ni===0?finiteParent:mainParent).header);
    add(name+": retained supplier global16 count",ps.length===17);
    for(let i=0;i<16;i++)add(name+": retained global argument "+bs[i].name,bs[i].name===ps[i].name&&eq(bs[i].type,ps[i].type));
    if(ni===1){
      add("original17 state is unchanged",bs[16].name===ps[16].name&&eq(bs[16].type,ps[16].type));
      const r=parseLean(d.result);
      add("whole source248 original result is the first conjunct",r.k==="op"&&r.op==="∧"&&eq(r.a,parseLean(mainParent.result)));
      add("original17 conclusion guard and exact start",eq(r.b,parseLean("nextColumns (nextColumns (nextColumns U L) L) L i=4 → U (i+1)=6 → nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 → LowerFourFirstMatchedExitWithBaseTwoSevenReentry P U W L ((i+1)+1)")));
    } else {
      add("generic state exactly LowerSixZeroReentryEntry",eq(bs[16].type,parseLean("LowerSixZeroReentryEntry P U W L i")));
      add("generic retains the full inlet and exact controlled return",eq(parseLean(d.result),parseLean("LowerSixZeroReentryEntry P U W L i ∧ LowerSixControlledReturn P U W L i")));
    }
    const sourceType=JSON.stringify(canonicalAst(expand(parseLean(d.result),defs,used)));
    const literalType=JSON.stringify(canonicalAst(parseLean(l.result)));
    interfaces.push({name,arity:bs.length,argument_names:bs.map(x=>x.name),used_definitions:[...used].sort(),expanded_result:fingerprint(sourceType),literal_result:fingerprint(literalType),complete_result_equal:sourceType===literalType});
  }
  const ownDefs=definitionBlocks(source),oldDefs=definitionBlocks(ctx.source248);
  const get=(xs,n)=>{const d=xs.find(x=>x.name===n);if(!d)throw Error("missing definition "+n);return d;};
  const oldLater=get(oldDefs,"BaseTwoExhaustiveFiniteReturn"),newLater=get(ownDefs,"BaseTwoExhaustiveFiniteReturnWithSevenReentry");
  add("same later witness parameters",JSON.stringify(oldLater.params)===JSON.stringify(newLater.params));
  add("same later finish/base existential order",newLater.ast.k==="∃"&&newLater.ast.v==="finish"&&newLater.ast.body.k==="∃"&&newLater.ast.body.v==="base");
  const laterBody=newLater.ast.body.body;
  add("same later witness whole old body",laterBody.k==="op"&&laterBody.op==="∧"&&eq({...newLater.ast,body:{...newLater.ast.body,body:laterBody.a}},oldLater.ast));
  add("later Q18/base7/endpointQ18 are conclusion guards",eq(laterBody.b,parseLean("nextColumns (nextColumns (nextColumns U L) L) L k=18 → base=7 → nextColumns (nextColumns (nextColumns U L) L) L finish=18 → SevenEighteenNextSupport P U W L finish")));
  const oldFirst=get(oldDefs,"LowerFourFirstMatchedExitWithBaseTwoExhaustive"),newFirst=get(ownDefs,"LowerFourFirstMatchedExitWithBaseTwoSevenReentry");
  add("same original first witness parameters",JSON.stringify(oldFirst.params)===JSON.stringify(newFirst.params));
  add("same original first finish existential",newFirst.ast.k==="∃"&&newFirst.ast.v==="finish");
  add("same original first witness whole old body",newFirst.ast.body.k==="op"&&newFirst.ast.body.op==="∧"&&eq({...newFirst.ast,body:newFirst.ast.body.a},oldFirst.ast));
  add("same original first witness U12 guard to exact later start",eq(newFirst.ast.body.b,parseLean("U (finish+1)=12 → BaseTwoExhaustiveFiniteReturnWithSevenReentry P U W L ((finish+1)+1)")));
  const cols={T:parseLean("nextColumns U L"),R:parseLean("nextColumns (nextColumns U L) L"),Q:parseLean("nextColumns (nextColumns (nextColumns U L) L) L")};
  const splitAnd=a=>a.k==="op"&&a.op==="∧"?[a.a,...splitAnd(a.b)]:[a];
  const entry=get(ownDefs,"LowerSixZeroReentryEntry");
  const expectedEntry=["j<W","LowerMismatch P W j","U j=6","T j=14","R j=9","Q j=18","carry U j=1","carry T j=1","carry R j=0","carry U (L-j)=0","carry T (L-j)=1","carry R (L-j)=0","carry U (L-(j+1))=1","carry T (L-(j+1))=0","carry R (L-(j+1))=0"];
  const entryFields=splitAnd(entry.ast);
  add("actual Lower6 inlet has all15 correlated fields",entryFields.length===expectedEntry.length);
  expectedEntry.forEach((s,i)=>add("Lower6 actual field "+s,eq(entryFields[i],subst(parseLean(s),cols))));
  const ret=get(ownDefs,"LowerSixControlledReturn");
  add("exact immediate boundary or exact old finite consumer",eq(ret.ast,parseLean("LowerFourMatchedExit P U W L j ∨ (U (j+1)=9 ∧ LowerFourRunState P U W L (j+1) ∧ LowerFourFirstMatchedExit P U W L (j+1))")));
  const seven=get(ownDefs,"SevenEighteenNextSupport");
  add("matched escape includes actual free R bit",source.includes("Q j=c ∧ c≤1 ∧ (Q j=0 ∨ Q j=1)"));
  add("matched escape retains matched2/U9/T9/R0",source.includes("Matched P W j 2 ∧ U j=9 ∧ T j=9 ∧ R j=0"));
  add("matched escape retains actual after U0/T1",source.includes("carry U (L-(j+1))=0 ∧ carry T (L-(j+1))=1"));
  add("next support retains both complete Lower6 inlet and return",source.includes("LowerSixZeroReentryEntry P U W L j ∧\n      LowerSixControlledReturn P U W L j"));
  add("exact supplier finite theorem called once",occurrences(source,"same_lower_four_low010_has_finite_matched_exit")===1);
  add("finite consumer called at same next index",source.includes("same_lower_four_low010_has_finite_matched_exit P U W L (i+1)\n        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR nextEntry"));
  add("raw step invoked once without new finite theorem",occurrences(source,"have next := lower_six_zero_raw_step")===1);
  add("parent248 theorem invoked once",occurrences(source,"same_small_low110_four_six_eleven_base_two_exhaustive_refinement")===1);
  add("later witness destructured directly from supplied state",source.includes("obtain ⟨finish,base,after,before,bounded,matched,emission,run,tagged⟩ := state"));
  add("later witness reconstructed with entire old body",source.includes("refine ⟨finish,base,⟨after,before,bounded,matched,emission,run,tagged⟩,?_⟩"));
  add("first witness comes from actual previous guard",source.includes("previous.2 qFour uSix qEleven"));
  add("same first witness body explicitly reconstructed",source.includes("refine ⟨finish,⟨afterStart,finishRoom,allFrames,laterNines,atExit,atBaseTwo⟩,?_⟩"));
  add("later original witness is passed, no existence re-selection",source.includes("hcU hcT hcR current.2.2.2"));
  add("accepted lower reflected-one supplier called at actual Lower6",source.includes("same_head_ten_lower_reflected_one P U W L j\n        hP hU hLW hGrowP hPU hP0 room nextLower"));
  add("room derived internally from nonhead Lower9",source.includes("have pNotHead : P i≠10 := by\n    rw [lower.1]")&&source.includes("room_after_nonhead P W i hP inside hP0 pNotHead"));
  add("matched boundary room retained internally",source.includes("room_after_nonhead P W j hP room hP0"));
  add("no new induction / well-founded existence / witness-choice code",!/\b(induction|termination_by|decreasing_by|Classical\.choose|Nat\.find|WellFounded)\b/.test(source));
  add("no direct duplicate LowerReturn finite supplier call",!source.includes("same_lower_head_ten_finite_matched_return"));
  add("no 213 R1 supplier use",!source.includes("same_lower_six_return_refinement")&&!source.includes("same_seventeen_lower_positive_successor"));
  add("no 246/247 finite theorem re-call",!source.includes("same_base_two_lower_one_eighteen_return")&&!source.includes("same_base_two_lower_one_sixteen_seventeen_return"));
  add("seven scalar next T row typed before simplification",source.includes("change T j=(U j+carry U j)%10+(U j+a)%10 at step"));
  add("seven scalar next R row uses actual T supplier",source.includes("have step := row_ng T L j hT jL hcT"));
  add("seven scalar next Q row typed before simplification",source.includes("change Q j=(R j+carry R j)%10+(R j+c)%10 at step"));
  add("only two public theorem endpoints",JSON.stringify([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]))===JSON.stringify(names));
  add("only sole248 direct import",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["OneEightLow111FourBaseTwoExhaustiveReturn"]));
  add("audit sole current import",JSON.stringify([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["OneEightLow111FourBaseSevenLowerSixReentry"]));
  const expectedQueries=names.flatMap(n=>["#check "+n,"#print axioms "+n]);
  const expectedAudit=names.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n]);
  add("exact four ordered source queries",JSON.stringify([...source.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0]))===JSON.stringify(expectedQueries));
  add("exact four ordered full literal queries",JSON.stringify([...audit.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0]))===JSON.stringify(expectedAudit));
  add("both strict option groups exact",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"].every(s=>occurrences(source,s)===1&&occurrences(audit,s)===1));
  const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  add("no sorry/admit/axiom/unsafe/native_decide proof bypass",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(strip(source))&&!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(strip(audit)));
  add("no unavailable Nat.reduceEq",!source.includes("Nat.reduceEq"));
  add("source and full audit remain uncompiled",source.includes("SOURCE_ONLY_UNCOMPILED")&&audit.includes("SOURCE_ONLY_UNCOMPILED"));
  add("thirteen exact reused private helper bodies",ctx.reused.length===13);
  for(const r of ctx.reused){
    add("helper exact old/current bytes: "+r.name,occurrences(source,r.source)===1&&occurrences(ctx.source242,r.source)===1);
    add("helper zero new credit: "+r.name,r.new_credit===0&&r.origin===fingerprint(ctx.source242).git_blob_sha1);
  }
  let forward=ctx.rawPreimage,reverse=ctx.rawCurrent;
  add("raw step preimage actually held in corrected242",occurrences(ctx.source242,ctx.rawPreimage)===1);
  add("current raw step occurs exactly in candidate",occurrences(source,ctx.rawCurrent)===1);
  add("six bounded raw-step adaptation groups",ctx.rawDelta.groups.length===6);
  for(const g of ctx.rawDelta.groups){
    add("raw-step unique forward span: "+g.label,occurrences(forward,g.before)===1);
    forward=forward.replace(g.before,g.after);
  }
  for(const g of [...ctx.rawDelta.groups].reverse()){
    add("raw-step unique inverse span: "+g.label,occurrences(reverse,g.after)===1);
    reverse=reverse.replace(g.after,g.before);
  }
  add("raw-step full forward equality",forward===ctx.rawCurrent);
  add("raw-step full inverse equality",reverse===ctx.rawPreimage);
  const rawTail="  have scalar := low010_high100_cases";
  add("entire row classification / phase / boundary tail unchanged",ctx.rawPreimage.slice(ctx.rawPreimage.indexOf(rawTail))===ctx.rawCurrent.slice(ctx.rawCurrent.indexOf(rawTail)));
  const natNames=["inside_extended","seven_eighteen_bits","seven_normal_floor","seven_lower_value","six_floor","six_not_seven_normal","seven_nine_base","nine_not_seven_lower","nine_not_seven_upper","q_zero_one","middle_not_eighteen","seven_next_scalar","six_actual_one_rows"];
  for(const n of natNames){
    const d=literalDeclaration(source,n);
    add("new private scalar header is Nat-only: "+n,!/\b(P|U|Admissible|Matched|LowerMismatch|UpperMismatch|carry|nextColumns|Exists|choose)\b/.test(d.header+d.result));
  }
  add("closed scalar cases substitute t/r/q",occurrences(source,"subst t r q <;> first | omega | decide")===3);
  const fp242=fingerprint(ctx.source242),fp248=fingerprint(ctx.source248);
  add("current242 exact two-edit repair pin",fp242.git_blob_sha1==="c48fe9d5bce031b5a0e61c6cc5ac5ed03427bfa6");
  add("current248 exact genuine-reviewed source pin",fp248.git_blob_sha1==="482e12fb7ca59cc0ccda570905d92b19295a28a0");
  add("current248 genuine peer whole pin",fingerprint(ctx.peer248).git_blob_sha1==="37ed42ba65432423e504b0f62d31a035463de8af");
  add("accepted reflected supplier whole source pin",fingerprint(ctx.reflected).git_blob_sha1==="00ca1b40ccd21f4dea21788051cce2846d9bb1dd");
  add("accepted reflected supplier actual admission pin",fingerprint(ctx.reflectedAdmission).git_blob_sha1==="4563518cf46a65120576a05a03315e7960a10ccb");
  const reflect=literalDeclaration(ctx.reflected,"same_head_ten_lower_reflected_one");
  add("accepted reflected supplier public13",binders(reflect.header).length===13);
  add("accepted reflected supplier exact actual-bit result",eq(parseLean(reflect.result),parseLean("carry U (L-(i+1))=1")));
  for(const row of checkSource242CurrentInterface(ctx)) rows.push(row);
  const failures=rows.filter(r=>!r.pass);
  return {schema:"p196-source249-current-author-data-v1",status:failures.length?"FAIL_AUTHOR_DATA":"PASS_CURRENT_AUTHOR_DATA_ONLY",authorship:"/root/uniform_gluing authored the current source and this DATA checker; these are not independent peer or Lean execution results.",comparisons:rows.length,passed:rows.filter(r=>r.pass).length,failed:failures.length,rows,interfaces,source:fingerprint(source),full_literal_audit:fingerprint(audit),new_native_runs:0,accepted_provider_runs:0,old_suites_rerun:0,proof_acceptance:false};
}
