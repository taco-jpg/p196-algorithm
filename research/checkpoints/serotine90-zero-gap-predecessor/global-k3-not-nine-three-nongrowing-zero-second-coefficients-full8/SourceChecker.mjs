function checkG1ZeroSecondCoefficients433(I,U) {
  const checks=[];
  const C=(name,pass)=>checks.push({name,pass:pass===true});
  const body=r=>I.pool[I.roles[r]].body;
  const sameRecord=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.computed_git_blob===b.computed_git_blob;
  for(const [git,x] of Object.entries(I.pool)){
    const actual=U.rawIdentity(U.utf8Encode(x.body,33554432));
    C("whole-body:"+git,sameRecord(actual,x.record)&&actual.computed_git_blob===git);
  }
  const S=body("source"),A=body("audit"),P=body("parent_source"),E=I.expectations;
  const norm=s=>s.replace(/\s+/g," ").trim();
  const privateDecl=(s,n)=>{
    const p=s.indexOf("private theorem "+n+" ");
    if(p<0)return null;
    let q=s.indexOf("\n\nprivate theorem ",p+1);
    if(q<0)q=s.indexOf("\n\n/--",p+1);
    return s.slice(p,q<0?s.length:q).trim();
  };
  const publicParts=(s,n)=>{
    const p=s.indexOf("theorem "+n+"\n");
    const q=s.indexOf(" := by\n",p);
    const head=s.slice(p,q),k=head.indexOf(" :\n");
    return {binders:head.slice(("theorem "+n+"\n").length,k),type:head.slice(k+3),body:s.slice(q+8,s.indexOf("\n#print axioms",q))};
  };
  const old=publicParts(P,"global_not_nine_three_nongrowing_zero_consequence");
  const current=publicParts(S,E.theorem);
  C("original-eight-binders",current.binders===old.binders&&current.binders===E.common_binders);
  C("whole-parent-type-retained",current.type===E.new_full_type&&current.type.includes("("+old.type.trim()+") ∧"));
  C("parent-full-type-expected",old.type===E.parent_full_type);
  C("sole-selected-import",S.split("\n")[0]==="import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroConsequence");
  C("single-parent-application",(current.body.match(/global_not_nine_three_nongrowing_zero_consequence/g)||[]).length===1);
  C("same-history-parent-application",current.body.includes("hParent.2 p L hHistory hEleven hcU hcT hcR hZero"));
  C("whole-parent-first-conjunct",current.body.includes("refine ⟨hParent,?_⟩"));
  C("literal-physical-prefix",current.body.includes(E.copied_physical_prefix)&&P.includes(E.copied_physical_prefix));
  C("literal-third-data-span",current.body.includes(E.copied_third_data_span)&&P.includes(E.copied_third_data_span));
  for(const n of E.copied_private)C("literal-helper:"+n,privateDecl(S,n)===privateDecl(P,n)&&privateDecl(P,n)!==null);
  const privateNames=[...S.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  C("all-private-declarations-reviewed",JSON.stringify(privateNames.slice(0,E.copied_private.length))===JSON.stringify(E.copied_private)&&JSON.stringify(privateNames.slice(E.copied_private.length))===JSON.stringify(E.new_helpers));
  const manual=JSON.parse(body("manual"));
  C("fourteen-manual-implications",manual.new_helper_assessments.length===14&&manual.new_helper_assessments.every(x=>E.new_helpers.includes(x.name)&&typeof x.assessment==="string"&&x.assessment.trim()!==""));
  C("bounded-new-solver-values",manual.new_helper_assessments.filter(x=>x.kind==="small_scalar_implication").every(x=>x.nat_values<=5));
  C("solver-free-seven-value-assembly",manual.new_helper_assessments.some(x=>x.name==="second_third_ranges"&&x.kind==="solver_free_assembly"&&x.nat_values===7));
  C("public-solver-free",!/\bomega\b|\bunfold\b/.test(current.body));
  C("inherited-width-field",body("entry").includes("incoming_width : W + 1 = L"));
  C("correct-width-orientation",current.body.includes("rw [← hIncomingWidth]")&&!current.body.includes("rw [hIncomingWidth]"));
  C("literal-three-profile-exclusions",body("profiled_frontier").includes("columnSum e L i ≠ 3 ∧ columnSum e L i ≠ 8 ∧"));
  C("actual-three-profile-projection",current.body.includes("have hProfile2 := hProfile.three (by rfl) 2 (index_two_lt ell hEll3)"));
  C("exact-inherited-not-three",current.body.includes("have hENotThree : E 2≠3 := hProfile2.2.2.1"));
  C("exact-inherited-not-eight",current.body.includes("have hENotEight : E 2≠8 := hProfile2.2.2.2.1"));
  C("reuse-not-generic-reproof",!S.includes("double_guard_excludes_three")&&S.includes("(double_guard_nine 0 t).mp hNineGuard"));
  C("current-carry-growing-call",current.body.includes("next_column_overflow_interior G W 2")&&current.body.includes("hGBack1,hZero,hGLow2] at hGrowing"));
  C("exact-growing-balance",current.body.includes("have hRelation : E 2+10*carry G 3=G 2+carry G (W-2)"));
  C("same-ordinary-quotient",current.body.includes("have hGLow3 : carry G 3=G 2/10"));
  C("same-reflected-window",current.body.includes("(folded_carry_transition G W 2")&&current.body.includes("rw [index_one_two W] at hGBack2"));
  C("next-reflected-bit-bound",current.body.includes("carry_bounded G W hGbound (W-3) (Nat.sub_le W 3)"));
  C("parent-not-nine-used",current.body.includes("hGNextBack hBase.1"));
  C("exact-third-data-inputs",current.body.includes("third_column_data u L hu hL3 hcU hcT hcR hQEleven"));
  C("no-new-caller-inputs",E.common_binders===current.binders&&E.history_binders.includes("(hZero : columnSum g W 1=0)"));
  const exampleParts=A.split("\nexample\n").slice(1).map(x=>x.split("\n#print axioms")[0].trim());
  C("five-full-audits",exampleParts.length===5);
  const headers=[
    E.common_binders+" :\n"+E.new_full_type,
    E.common_binders+"\n"+E.history_binders+" :\n    "+E.consequent,
    E.common_binders+"\n"+E.history_binders+"\n    (hTen : columnSum p L 2=10) :\n    "+E.ten_result,
    E.common_binders+"\n"+E.history_binders+"\n    (hEleven2 : columnSum p L 2=11) :\n    "+E.eleven_result,
    E.common_binders+"\n"+E.history_binders+" :\n    "+E.e_result
  ];
  const call=E.theorem+" t ell W d e g hCommon hK3";
  const hist="p L hHistory hEleven hcU hcT hcR hZero";
  const calls=[call,"("+call+").2 "+hist,"(("+call+").2 "+hist+").1 hTen","(("+call+").2 "+hist+").2.1 hEleven2","(("+call+").2 "+hist+").2.2"];
  for(let i=0;i<5;i++){
    const part=exampleParts[i]||"",j=part.indexOf(" :=\n");
    C("audit-full-type:"+E.audit_arities[i]+":"+i,j>=0&&norm(part.slice(0,j))===norm(headers[i]));
    C("audit-complete-application:"+i,j>=0&&norm(part.slice(j+5))===norm(calls[i]));
  }
  C("source-query",S.includes("#print axioms "+E.theorem));
  C("imported-audit-query",A.includes("#print axioms "+E.theorem));
  function stripComments(s){
    let out="",depth=0,line=false,inString=false,escape=false;
    for(let i=0;i<s.length;i++){
      const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;i++;}else if(c==="-"&&n==="/"){depth--;i++;}continue;}
      if(inString){out+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')inString=false;continue;}
      if(c==='"'){inString=true;out+=c;continue;}
      if(c==="/"&&n==="-"){depth=1;i++;continue;}
      if(c==="-"&&n==="-"){line=true;i++;continue;}
      out+=c;
    }
    return out;
  }
  C("no-proof-bypass",![S,A].some(x=>/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(stripComments(x))));
  const first=JSON.parse(body("first_complete")),selected=JSON.parse(body("selected_complete"));
  C("first-pair-preserved",first.source.body===body("first_source")&&first.audit.body===A);
  C("selected-pair-preserved",selected.source.body===S&&selected.audit.body===A);
  C("audit-unchanged-through-reuse",first.audit.body===selected.audit.body);
  const delta=JSON.parse(body("profile_delta"));
  const apply=(s,edits)=>{
    for(const e of edits){if(s.slice(e.offset,e.offset+e.remove.length)!==e.remove)throw Error("positioned edit mismatch");s=s.slice(0,e.offset)+e.insert+s.slice(e.offset+e.remove.length);}
    return s;
  };
  try{
    C("profile-delta-forward",apply(body("first_source"),delta.stages[0].edits)===S);
    C("profile-delta-reverse",apply(S,[...delta.stages[0].edits].reverse().map(e=>({offset:e.offset,remove:e.insert,insert:e.remove})))===body("first_source"));
  }catch(e){C("profile-delta-error",false);}
  const inv=JSON.parse(body("inverse"));
  C("complete-inverse-counts",JSON.stringify(inv.counts)===JSON.stringify(E.inverse_counts));
  for(const pair of inv.pairs){
    let f=inv.pool[pair.original].body;
    try{
      for(const st of pair.stages){C("inverse-before:"+st.id,f===inv.pool[st.before].body);f=apply(f,st.forward);C("inverse-after:"+st.id,f===inv.pool[st.after].body);}
      C("inverse-selected:"+pair.id,f===inv.pool[pair.selected].body);
      for(const st of [...pair.stages].reverse()){f=apply(f,st.reverse);C("inverse-reverse:"+st.id,f===inv.pool[st.before].body);}
      C("inverse-original:"+pair.id,f===inv.pool[pair.original].body);
    }catch(e){C("inverse-error:"+pair.id,false);}
  }
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-g1-zero-second-source-checks433-v1",status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON",checks,count:checks.length,passed:checks.length-failed.length,failed,source_only:true,native:0,ancestor_replay:0};
}