function reviewActualOriginal8HI(input,U){
  const results=[];
  const get=r=>{
    const entry=input.pool[input.roles[r]];
    if(!entry||typeof entry.body!=="string")throw Error("Missing whole body "+r);
    return entry.body;
  };
  const json=r=>JSON.parse(get(r));
  const norm=s=>s.replace(/\s+/g,"");
  const must=(b,m)=>{if(!b)throw Error(m);};
  const count=(s,part)=>s.split(part).length-1;
  const observe=(name,fn)=>{
    try{results.push({name,status:"PASS",evidence:fn()});}
    catch(e){results.push({name,status:"FAIL",error:String(e&&e.message||e)});}
  };
  function parts(s,anchor){
    const at=s.indexOf(anchor);must(at>=0,"Missing declaration "+anchor);
    const start=at+anchor.length,sep=s.indexOf(" :\n",start),proof=s.indexOf(" := by\n",sep);
    must(sep>start&&proof>sep,"Full declaration boundary missing "+anchor);
    const end=s.indexOf("\n#print axioms",proof);
    return {header:s.slice(start,sep).trim(),result:s.slice(sep+3,proof).trim(),proof:s.slice(proof+7,end<0?s.length:end).trim()};
  }
  function decl(s,name){
    const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);
    must(!!m,"Missing private declaration "+name);
    const rest=s.slice(m.index+m[0].length);
    const end=/\n(?:private )?theorem |\n\/--|\n\/-!|\n#print axioms |\nend /.exec(rest);
    return s.slice(m.index,m.index+m[0].length+(end?end.index:rest.length)).trim();
  }
  const s=get("source"),initial=get("initial_source"),a=get("audit"),parent=get("parent_source");
  const endpoint=input.expected.theorem;
  const here=parts(s,"theorem "+endpoint),first=parts(initial,"theorem "+endpoint);
  const old=parts(parent,"theorem global_not_nine_three_nongrowing_zero_ten_thirteenth_ancestor");
  const c=json("construction"),map=json("map"),manual=json("peer_manual"),proof=norm(here.proof);

  observe("Whole source custody, final author result, and exact selected refinement",()=>{
    const bodies=Object.entries(input.pool);
    for(const[sha,entry]of bodies){
      const actual=U.rawIdentity(U.utf8Encode(entry.body,33554432));
      U.assertIdentity(actual,entry.record,"actual H/I pool "+sha);
      must(actual.computed_git_blob===sha,"Pool key identity mismatch");
    }
    must(bodies.length===input.whole_body_count,"Whole-body count mismatch");
    const checked=json("author_checks");
    must(checked.status==="PASS"&&checked.total===35&&checked.passed===35&&Array.isArray(checked.failed)&&checked.failed.length===0&&checked.comparison_ordinal===1,"Original author35 outcome differs");
    must(input.roles.source==="9d55d6542596fb78aecc731d8c6ead20905552cb"&&input.roles.audit==="d669e52e4dba8a6d9df720b988aba27fb3ed7a20","Wrong source pair");
    const originalFirst=json("initial_first");
    must(originalFirst.source.body===initial&&originalFirst.audit.body===a,"Original FirstComplete pair differs");
    must(here.header===first.header&&here.result===first.result,"Public type changed during projection refinement");
    return {whole_bodies:bodies.length,author_history:"35/35 first invocation, reused without replay",selected:input.selected};
  });

  observe("Unchanged original8 caller and both complete full8/full17 imported audits",()=>{
    const header="(t ell W : Nat) (d e g : Nat → Nat) (hCommon : CommonFrame t ell d) (hK3 : K3NotNine t ell W d e g)";
    must(norm(here.header)===norm(header)&&here.header===old.header,"Original caller differs");
    const offsets=Array.from(a.matchAll(/^example\b/gm)).map(m=>m.index);
    must(offsets.length===2,"Expected the complete two imported audits");
    const audits=offsets.map((at,k)=>parts(a.slice(at,k+1<offsets.length?offsets[k+1]:a.length),"example"));
    must(norm(audits[0].header)===norm(here.header)&&norm(audits[0].result)===norm(here.result),"Full8 imported type differs");
    const extra="(p : Nat→Nat) (L : Nat) (hHistory : EarlierHistory t W g p L) (hEleven : columnSum g W 0=11) (hcU : carry (columnSum p L) L=0) (hcT : carry (T (columnSum p L) L) L=0) (hcR : carry (R (columnSum p L) L) L=0) (hZero : columnSum g W 1=0) (hGTen : columnSum g W 2=10)";
    must(norm(audits[1].header)===norm(header+extra)&&norm(audits[1].result)===norm(c.selected_result),"Full17 imported type differs");
    const full=input.expected.namespace+"."+endpoint;
    must(norm(audits[0].proof)==="exact"+full+"tellWdeghCommonhK3","Full8 application operands differ");
    must(norm(audits[1].proof)==="exact("+full+"tellWdeghCommonhK3).2pLhHistoryhElevenhcUhcThcRhZerohGTen","Full17 application operands differ");
    must(count(s,"#print axioms "+full)===1&&count(a,"#print axioms "+full)===1,"Public axiom query differs");
    must(!/\bomega\b|\bby_contra\b/.test(here.proof),"Unexpected public solver/tactic");
    return {original_inputs:8,applied_inputs:17,new_caller_conditions:0,public_solver_calls:0};
  });

  observe("Whole parent first conjunct and SAME140 to156 return",()=>{
    must(c.parent_result===old.result,"Construction's complete parent result differs");
    must(norm(here.result)===norm("("+old.result+") ∧ "+c.returned_prefix+c.selected_result),"Whole parent is not the exact first conjunct");
    must(norm(old.result).endsWith(norm(c.returned_prefix+c.selected_parent)),"Prior selected existential is not the literal parent suffix");
    must(norm(c.selected_result)===norm(c.selected_parent+" ∧ "+c.new_H+" ∧ "+c.new_I),"Selected SAME existential was not extended additively");
    const obtainStart=here.proof.indexOf("obtain ⟨a,N,ha");
    const obtainEnd=here.proof.indexOf("⟩ :=",obtainStart);
    must(obtainStart>=0&&obtainEnd>obtainStart,"SAME parent destructuring absent");
    const obtained=here.proof.slice(obtainStart+"obtain ⟨".length,obtainEnd).split(",").map(x=>x.trim());
    const ret=here.proof.lastIndexOf("exact ⟨a,N,ha"),retEnd=here.proof.lastIndexOf("⟩");
    const returned=here.proof.slice(ret+"exact ⟨".length,retEnd).split(",").map(x=>x.trim());
    must(JSON.stringify(obtained)===JSON.stringify(map.retained_names)&&obtained.length===140,"SAME140 destructuring differs");
    must(JSON.stringify(returned)===JSON.stringify(map.retained_names.concat(map.new_names))&&returned.length===156,"SAME156 return differs");
    must(proof.includes("refine⟨hParent,?_⟩")&&count(proof,"global_not_nine_three_nongrowing_zero_ten_thirteenth_ancestor")===1,"Parent is not called once and retained");
    must(proof.includes("hParent.2pLhHistoryhElevenhcUhcThcRhZerohGTen"),"Selected parent operands differ");
    return {whole_parent_retained:true,old_names:140,new_names:16,returned_names:156,parent_calls:1,reselected_old_witnesses:0};
  });

  observe("Four small helpers, unconditional widths27, and exact canonical clocks",()=>{
    const specifications=[
      ["fourteenth_fifteenth_clocks",1,["(ht:110≤t)","9≤t-13∧8≤t-14∧7≤t-15∧(t-13)-1=t-14∧(t-14)-1=t-15"]],
      ["fourteenth_width",2,["(ht:110≤t)","(hLower:(t-14)+11≤4*X)","27≤X"]],
      ["fifteenth_width",2,["(ht:110≤t)","(hLower:(t-15)+11≤4*S)","27≤S"]],
      ["odd_ancestor_center",3,["(hNext:Y=R+1)","(hMiddle:Y=2*j)","(hj:4≤j)","R=2*j-1∧j-1<R∧R-1-(j-1)=j-1∧R-(j-1)=j∧R-j=j-1"]]
    ];
    for(const[name,num,terms]of specifications){
      const d=decl(s,name),type=d.slice(0,d.indexOf(" := by"));
      const n=Array.from(type.matchAll(/\(([A-Za-z_][A-Za-z0-9_ ]*)\s*:\s*Nat\)/g)).reduce((v,m)=>v+m[1].trim().split(/\s+/).length,0);
      must(n===num,"Nat helper arity differs "+name);
      for(const term of terms)must(norm(type).includes(term),"Missing helper inlet/result "+name);
    }
    must((s.match(/^private theorem /gm)||[]).length===4,"Unexpected private declarations");
    must(count(proof,"DecimalWidthGrowth.numeric196_width_bounds")===2,"Numeric ancestor calls differ");
    must(proof.includes("DecimalWidthGrowth.numeric196_width_bounds(t-14)")&&proof.includes("DecimalWidthGrowth.numeric196_width_bounds(t-15)"),"Wrong new ancestor ages");
    must(proof.includes("fourteenth_widthtXhCommon.1hFourteenthLower")&&proof.includes("fifteenth_widthtShCommon.1hFifteenthLower"),"Width premises not internally supplied");
    must(proof.includes("fourteenth_fifteenth_clocksthCommon.1"),"Clock bound not from original frame");
    must(proof.includes("Canonical(orbit196((t-13)-1))fourteenthDigitX:=byrw[hGClock]exacthFourteenthCanon"),"H canonical clock differs");
    must(proof.includes("Canonical(orbit196((t-14)-1))fifteenthDigitS:=byrw[hHClock]exacthFifteenthCanon"),"I canonical clock differs");
    const foundation=norm(get("foundation"));
    must(foundation.includes("K+11≤4*W∧2*W≤K+7"),"Direct numeric bound provider absent");
    return {helpers:4,Nat_values:[1,2,2,3],unconditional_widths:{H:27,I:27},actual_times:["t-14","t-15"],new_caller_bounds:0};
  });

  observe("G word selection and both exact ordered full12 supplier calls",()=>{
    must(proof.includes("hThirteenthProfilehSevenhMinimal"),"Prior selected G profile absent");
    must(proof.includes("hFSeven.1.symm.transhF16"),"F1=16 branch is not supplied by the returned condition");
    must(proof.includes("hNoG14(bychange[columnSumthirteenthDigitY0,columnSumthirteenthDigitY1,columnSumthirteenthDigitY2,columnSumthirteenthDigitY3,columnSumthirteenthDigitY4]=[6,8,2,4,14]rw[hG0,hG1,hG2,hG3,hG4])"),"Retained G14 exclusion join differs");
    const wordProvider=norm(get("wordPrefix_provider"));
    must(wordProvider.includes("defwordPrefix(q:Nat→Nat)(k:Nat):ListNat:=segmentq0k")&&wordProvider.includes("|n+1=>qstart::segmentq(start+1)n"),"Literal five-word definitional provider differs");
    const hCall="P196.Direct196Nongrowth.GSixEightTwoFourNineTwoHParents.g_six_eight_two_four_nine_two_h_parents";
    const iCall="P196.Direct196Nongrowth.HTwoPrefixesNongrowingIParents.h_two_prefixes_nongrowing_i_parents";
    must(count(proof,hCall)===1&&count(proof,iCall)===1,"Supplier call count differs");
    must(proof.includes(hCall+"196(t-13)(bydecide:0<196)hGAgefourteenthDigitthirteenthDigitXYhHPrevioushThirteenthCanon(Nat.le_trans(bydecide:5≤27)hY27)hGWord"),"H full12 operands differ");
    must(proof.includes(iCall+"196(t-14)(bydecide:0<196)(Nat.le_trans(bydecide:1≤8)hHAge)fifteenthDigitfourteenthDigitSXhIPrevioushFourteenthCanon(Nat.le_trans(bydecide:5≤27)hX27)⟨hH0,hH1,hH2,hH3,hH4⟩"),"I full12 operands differ");
    return {supplier_arities:[12,12],supplier_calls:[1,1],same_witness_chain:["fifteenthDigit/S","fourteenthDigit/X","thirteenthDigit/Y"],rank_evaluations:0};
  });

  observe("Whole imported profiles, free/correlated bits, odd centers, and reflections",()=>{
    const h=parts(get("twoH_source"),"theorem g_six_eight_two_four_nine_two_h_parents").result;
    const i=parts(get("HI_selected"),"theorem h_two_prefixes_nongrowing_i_parents").result;
    const hs={h:"fourteenthDigit",g:"thirteenthDigit",J:"X",K:"Y"};
    const is={i:"fifteenthDigit",h:"fourteenthDigit",Q:"S",J:"X"};
    const hInst=h.replace(/\b(h|g|J|K)\b/g,x=>hs[x]);
    const iInst=i.replace(/\b(i|h|Q|J)\b/g,x=>is[x]);
    must(norm(hInst)===norm(c.whole_H_result)&&norm(iInst)===norm(c.whole_I_result),"Complete supplier result substitution differs");
    must(norm(c.H_payload).startsWith("("+norm(hInst)+")∧")&&norm(c.I_payload).startsWith("("+norm(iInst)+")∧"),"A supplier result was truncated");
    must(norm(here.result).includes(norm(c.new_H))&&norm(here.result).includes(norm(c.new_I)),"New complete profile is absent from the public result");
    const conditions="columnSumpLj=7→L=2*j+3→columnSumtwelfthDigitZ1=16→";
    must(norm(c.new_H).includes(conditions)&&norm(c.new_I).includes(conditions),"New branch inlets are not returned conditions");
    must(proof.includes("havehISame:S=X:=hWholeI.2.2.2.1"),"Explicit S=X projection absent");
    must(proof.includes("odd_ancestor_centerXYjhYWidthhYFormhj4")&&proof.includes("odd_ancestor_centerSYjhIToGWidthhYFormhj4"),"Wrong center width joins");
    for(const term of [
      "hFourteenthAdm.2.2.2.2(j-1)hjPrevXhXMirror.symm",
      "hFifteenthAdm.2.2.2.2(j-1)hjPrevShSMirror.symm",
      "changecarry(columnSumfourteenthDigitX)(X-(j-1))=carry(columnSumfourteenthDigitX)jrw[hXPrevious]",
      "changecarry(columnSumfourteenthDigitX)(X-j)=carry(columnSumfourteenthDigitX)(j-1)rw[hXNext]",
      "changecarry(columnSumfifteenthDigitS)(S-(j-1))=carry(columnSumfifteenthDigitS)jrw[hSPrevious]",
      "changecarry(columnSumfifteenthDigitS)(S-j)=carry(columnSumfifteenthDigitS)(j-1)rw[hSNext]"
    ])must(proof.includes(term),"Parity/reflection operand differs");
    must(proof.includes("⟨⟨hWholeH,hHAge,hXForm,hHEven,hHBackPrevious,hHBackCenter⟩,⟨hWholeI,hIAge,hSForm,hIEven,hIBackPrevious,hIBackCenter⟩⟩"),"Whole H/I conjunction return differs");
    must(proof.includes("(hCombinedhSevenhMinimalhF16).1")&&proof.includes("(hCombinedhSevenhMinimalhF16).2"),"SAME combined profile projections differ");
    return {whole_profiles:2,H_tail:[5,14],I_tail:[2,7],H_back5:"free <=1",I_back5:"1/0 correlated with H4=5/14",center:"j-1",derived_widths:"X=S=2*j-1"};
  });

  observe("Exact creation/donor inverses and sole pre-comparison projection refinement",()=>{
    const inv=json("inverse");
    const run=section=>{
      let stages=0,positions=0;
      for(const pair of section.pairs)for(const stage of pair.stages){
        stages++;positions+=stage.spans.length;
        must(stage.spans.length===1,"Unexpected multi-span inverse representation");
        const before=inv.bodies[stage.before.computed_git_blob].body;
        const after=inv.bodies[stage.after.computed_git_blob].body;
        const span=stage.spans[0],insert=span.insert_blob?inv.bodies[span.insert_blob].body:span.insert;
        must(typeof span.remove==="string"&&typeof insert==="string","Literal inverse text missing");
        must(before.slice(span.offset,span.offset+span.remove.length)===span.remove,"Deleted text differs");
        must(before.slice(0,span.offset)+insert+before.slice(span.offset+span.remove.length)===after,"Forward text inverse differs");
        must(after.slice(0,span.offset)+span.remove+after.slice(span.offset+insert.length)===before,"Reverse text inverse differs");
      }
      must(stages===section.counts.stages&&positions===section.counts.positions,"Inverse count mismatch");
      return section.counts;
    };
    const creation=run(inv.creation),donor=run(inv.donor);
    must(creation.pairs===2&&creation.stages===3&&creation.positions===3&&creation.bodies===4,"Creation history differs");
    must(donor.pairs===2&&donor.stages===2&&donor.positions===2&&donor.bodies===4,"Donor history differs");
    const span=inv.creation.pairs[0].stages[1].spans[0];
    must(span.remove==="    obtain ⟨_hX10,_hS10,_hIZero,hISame,_hIRest⟩ := hWholeI"&&span.insert==="    have hISame : S=X := hWholeI.2.2.2.1","Unexpected selected source refinement");
    must(inv.bodies[input.roles.source].body===s&&inv.bodies[input.roles.initial_source].body===initial&&inv.bodies[input.roles.audit].body===a,"Complete inverse source bodies differ");
    return {creation,donor,selected_refinement_spans:1,public_statement_changes:0,observed_Lean_failure:false};
  });

  observe("Closed dependencies reused and complete qualified history retained",()=>{
    const author=json("author_review");
    must(author.history.failed_comparisons===0&&author.history.source_refinement.span_count===1,"Author outcome history differs");
    must(input.prior_closed_delta.index.computed_git_blob==="efe402f2a8818586137b668781e8555b7763b085"&&input.prior_closed_delta.review.computed_git_blob==="ede380cc52834490d07d5f9f0833d371dadc1731","Closed positivity delta binding differs");
    must(input.roles.parent_peer_index==="06d5a55733f21d122d28c0b889fc003ead86cd8b"&&input.roles.twoH_peer_index==="ac3e5f30e32a62417b8fea921b152a784b8fcafc","Closed direct source peer bindings differ");
    must(manual.topic_count===14&&manual.helper_count===4&&manual.max_new_helper_Nat_values===3,"Independent manual coverage differs");
    must(input.reviewer_history.source_comparison_invocations_before_intent===0&&input.reviewer_history.source_changes_authored_by_reviewer===0,"Reviewer pre-invocation history differs");
    for(const key of ["native","Lean","predecessor_inverse","rank","row_evaluation","finite_model","author_or_ancestor_checker_replay"])must(input.operations[key]===0,"Forbidden operation recorded "+key);
    return {author:"35/35 preserved without replay",independent_manual_topics:14,new_helper_assessments:4,prior_delta_replayed:false,ancestor_checks_replayed:false,native_runs:0};
  });
  const failed=results.filter(x=>x.status!=="PASS");
  return {
    schema:"p196-independent433-actual-original8-HI-source-checks-v1",
    status:failed.length?"QUALIFIED_FAILURE":"PASS",
    selected:input.selected,results,total:results.length,passed:results.length-failed.length,failed,
    invocation_count:1,manual_topics:manual.topic_count,new_helper_assessments:manual.helper_count,
    classification:"SOURCE_ONLY_STATIC_COMPARISON",
    operations:{native:0,Lean:0,predecessor_inverse:0,rank:0,row_evaluation:0,finite_model:0,author_or_ancestor_checker_replay:0},
    qualification:"Exact source/API and construction review only. The underlying parent, generic suppliers, finite certificates and closed positivity delta are reused, not recomputed or re-reviewed as new proofs."
  };
}
