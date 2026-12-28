function verifyIncoming171014Source436(I,U) {
  const observations=[];
  const check=(name,ok)=>observations.push({name,pass:ok===true});
  const body=role=>I.pool[I.roles[role]].body;
  try {
    check("Exact new bounded source-input schema",I.schema==="p196-r179-436-incoming171014-source-input-v1");
    check("Complete direct-body inventory",Object.keys(I.pool).length===17 && I.complete_body_count===17);
    for (const [git,w] of Object.entries(I.pool)) {
      const r=U.rawIdentity(U.utf8Encode(w.body,33554432));
      check("Whole direct body "+git,r.computed_git_blob===git && r.computed_git_blob===w.record.computed_git_blob && r.bytes===w.record.bytes && r.sha256===w.record.sha256);
    }
    const s=body("selected_source"),a=body("selected_audit"),d=body("Incoming1710Source"),E=I.expected;
    const publicType=E.full_binders+" :\n"+E.complete_result;
    check("Exact two source imports",s.startsWith("import P196.Foundations.LychrelDigitSums\nimport P196.Direct196Nongrowth.GrowingMatchedOffset\n"));
    check("Literal full8 public header and eight-conjunct result",s.includes("theorem "+E.endpoint+"\n"+publicType+" := by\n"));
    check("Single new public endpoint",(s.match(/^theorem /gm)||[]).length===1);
    check("Four complete copied private declarations",s.includes(E.copied_helpers) && d.includes(E.copied_helpers) && (E.copied_helpers.match(/^private theorem /gm)||[]).length===4);
    check("Literal Foundation outer/first-column span",s.includes(E.copied_outer_span) && d.includes(E.copied_outer_span));
    check("Literal two accepted offset applications",s.includes(E.copied_offset_span) && d.includes(E.copied_offset_span) && (s.match(/GrowingMatchedOffset\.physical_matched_growing_offset/g)||[]).length===2);
    check("Complete three new scalar helpers",s.includes(E.new_helpers) && (E.new_helpers.match(/^private theorem /gm)||[]).length===3);
    check("Exact new proof-tail source",s.includes(E.proof_tail));
    check("Seven total private declarations",(s.match(/^private theorem /gm)||[]).length===7);
    check("All eight final projections in order",s.includes("exact ⟨hATwo,hAThree,hLowThree,hLowFour,hBackTwo,hBackThree,hBackFour,hFifth⟩"));
    check("Column3 current-low and source substitutions",s.includes("rw [h3,hFour.1,hFour.2] at hThree") && s.includes("rw [hFour.2] at hHighThree"));
    check("Literal reflected column3 API inlet",s.includes("back_column_equation a N 3 ha.2.2.2.1 (by omega)") && s.includes("backCarry_bounded a N 4 ha.2.2.1"));
    check("Column4 ordinary window uses current low4",s.includes("rw [hLowFour,Nat.add_zero] at hHighFour") && s.includes("hHighFour (by simpa only [Nat.add_zero] using hFourColumn)"));
    check("Full imported audit type",a.includes("example\n"+publicType+" :=\n"));
    check("Ordered original eight audit arguments",a.includes(E.module+"."+E.endpoint+"\n    a N ha hN h0 h1 h2 h3"));
    check("Audit namespace and exact import",a.startsWith("import "+E.module+"\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap\n"));
    check("One full audit and one public axiom query",(a.match(/^example$/gm)||[]).length===1 && (a.match(/^#print axioms /gm)||[]).length===1 && a.includes("#print axioms "+E.module+"."+E.endpoint));
    check("New source contains no placeholder proof",!/\b(sorry|admit|axiom)\b/.test(s));
    const adm=JSON.parse(body("IncomingOffsetExistingAdmission"));
    check("Existing exact full14 admission is reused literally",adm.decision==="ADMIT_EXACT_CONDITIONAL_FULL14" && I.roles.IncomingOffsetExistingFull14==="915632d984e9d9d1b0cc9ec3d93acb56a58064be");
    const f=body("foundation");
    check("Exact Foundation reflected declaration and API",f.includes("namespace DecimalZeroGap") && f.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)") && f.includes("theorem back_column_equation (q : Nat → Nat) (L i : Nat)") && f.includes("theorem backCarry_bounded (q : Nat → Nat) (L i : Nat)"));
    const inv=JSON.parse(body("creation_inverse"));
    check("Complete 2-pair 3-stage 3-position inverse",inv.counts.pairs===2 && inv.counts.stages===3 && inv.counts.positions===3 && inv.counts.unique_complete_bodies===4);
    for(const pair of inv.pairs) {
      let current=inv.pool[pair.initial].body;
      let forward=true;
      for(const stage of pair.stages) {
        forward=forward && current===inv.pool[stage.before].body && current.slice(stage.offset,stage.offset+stage.old_text.length)===stage.old_text;
        current=current.slice(0,stage.offset)+stage.new_text+current.slice(stage.offset+stage.old_text.length);
        forward=forward && current===inv.pool[stage.after].body;
      }
      check("Forward complete "+pair.name+" construction",forward && current===inv.pool[pair.final].body);
      let reverse=true;
      for(const stage of [...pair.stages].reverse()) {
        reverse=reverse && current===inv.pool[stage.after].body && current.slice(stage.offset,stage.offset+stage.new_text.length)===stage.new_text;
        current=current.slice(0,stage.offset)+stage.old_text+current.slice(stage.offset+stage.new_text.length);
        reverse=reverse && current===inv.pool[stage.before].body;
      }
      check("Reverse complete "+pair.name+" construction",reverse && current===inv.pool[pair.initial].body);
    }
    const narrow=JSON.parse(body("audit_namespace_inverse"));
    check("Only one audit open-line correction",narrow.before_body.replace(narrow.span.before,narrow.span.after)===a && narrow.before_body===body("first_audit") && narrow.source_changed===false && narrow.theorem_type_changed===false && narrow.audit_call_changed===false);
    const history=JSON.parse(body("history"));
    check("Original first audit and source-only history retained",history.first_comparison_status==="NOT_DISPATCHED" && history.actual_or_native_invocations===0 && history.source_edits_after_first_complete===0 && history.first_audit.computed_git_blob==="fef44d04fa3778c00117c28b1df92a7e38c7c5aa");
    check("No new caller guard or strengthened width",I.expected.public_arguments.join(",")==="a,N,ha,hN,h0,h1,h2,h3" && I.new_native_invocations===0);
    return {schema:"p196-r179-436-incoming171014-source-checks-v1",status:observations.every(x=>x.pass)?"PASS_BOUNDED_SOURCE_ONLY":"FAIL_BOUNDED_SOURCE_ONLY",observation_count:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length,observations,selected:I.selected,lean_or_native_invocations:0,prior_gate_replays:0};
  } catch(error) {
    return {schema:"p196-r179-436-incoming171014-source-checks-v1",status:"ERROR",error:String(error),observation_count:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length,observations,selected:I.selected,lean_or_native_invocations:0,prior_gate_replays:0};
  }
}
