function verifyZeroElevenThirteenSource436(input,U) {
  const checks=[];
  const check=(label,pass)=>checks.push({label,pass:!!pass});
  try {
    const B=(role)=>input.pool[input.roles[role]].body;
    const parse=(role)=>JSON.parse(B(role));
    const source=B("source"),audit=B("audit"),parent=B("parent_source");
    const C=parse("construction_packet"),M=parse("map"),H=parse("history"),V=parse("inverse");
    check("Selected source d5d46",U.rawIdentity(U.utf8Encode(source,33554432)).computed_git_blob==="d5d46a87ec6b00601a9e61310dd7b489593b47e2");
    check("Selected audit c0f1",U.rawIdentity(U.utf8Encode(audit,33554432)).computed_git_blob==="c0f1cce76a2e06a2a8ff83e9dad5783129b33b33");
    check("Unchanged parent dd143",U.rawIdentity(U.utf8Encode(parent,33554432)).computed_git_blob==="dd143a82a704741e64985b280d98196367517f41");
    const custody=Object.entries(input.pool).map(([git,w])=>({git,pass:U.rawIdentity(U.utf8Encode(w.body,33554432)).computed_git_blob===git}));
    check("All complete direct bodies authenticate",custody.every(x=>x.pass));
    check("Whole parent result literal",source.includes(C.parent_result)&&parent.includes(C.parent_result));
    check("Complete public declaration and proof",source.includes("theorem "+C.endpoint+C.header+" :\n"+C.full_result+" := by\n"+C.public_proof));
    check("Original8 unchanged",C.header===input.expected.public_header&&M.original_arity===8);
    check("Returned ten operands/full18",M.returned_argument_order.join(",")==="p,L,hHistory,hEleven,hcU,hcT,hcR,hZero,hUEleven,hGThirteen"&&M.full_applied_arity===18);
    check("Whole parent first conjunct",C.full_result==="    (\n"+C.parent_result+"\n    ) ∧\n"+C.returned_binders+"\n"+C.returned_result);
    check("Single parent application",(C.public_proof.match(/global_not_nine_three_nongrowing_zero_eleven_fourth_profile/g)||[]).length===1);
    check("No public omega",!(/\bomega\b/.test(C.public_proof)));
    check("Single selected parent import",(source.match(/^import /gm)||[]).length===1&&source.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenFourthProfile\n"));
    check("No proof placeholders",!(/\bsorry\b|\badmit\b/.test(source)));
    check("Forty private declarations",(source.match(/^private theorem /gm)||[]).length===40);
    check("Twenty-one donor declarations",C.copies.length===21);
    for(const d of C.copies)check("Literal donor "+d.name,source.includes(d.body)&&input.pool[d.donor].body.includes(d.body));
    check("Complete new scalar/assembly block",source.includes(C.scalar_block));
    check("Complete incoming private proof",source.includes(C.incoming_private));
    check("Literal physical frame",source.includes(C.copied_frame)&&parent.includes(C.copied_frame));
    check("Literal actual t-7 frame",source.includes(C.copied_actual_frame)&&parent.includes(C.copied_actual_frame));
    check("Literal incoming outer span",source.includes(M.copied_incoming_outer_span)&&parent.includes(M.copied_incoming_outer_span));
    check("Exactly three positive-offset calls",(C.incoming_private.match(/physical_matched_growing_offset/g)||[]).length===3&&M.offsets.join(",")==="6,5,1");
    check("Offset6 ordered operands",C.incoming_private.includes("a N 1 1 6 1 ha"));
    check("Offset5 ordered operands",C.incoming_private.includes("a N 2 6 5 (backCarry a N 1) ha"));
    check("Conditional offset1 operands",C.incoming_private.includes("a N 3 5 1 (backCarry a N 2) ha")&&C.incoming_private.includes("intro hOutputSix"));
    check("No offset-zero API call",M.offset_zero_calls===0&&!/a N 3 5 0/.test(C.incoming_private));
    check("Direct zero-boundary upper bound",C.scalar_block.includes("(ha : a≤18)")&&C.incoming_private.includes("(ha.2.2.1 3 (fourth_index_three N hN))"));
    check("Actual clock/width/full map returned",C.incoming_result.includes("Canonical (orbit 196 (t-7)) a N")&&C.incoming_result.includes("(∀ i, i<L → nextColumns (columnSum a N) N i=columnSum p L i)")&&C.incoming_result.includes("nextWidth (columnSum a N) N=L"));
    check("Both zero-boundary alternatives",C.incoming_result.includes("columnSum a N 3=0")&&C.incoming_result.includes("columnSum a N 2=14 ∧ columnSum a N 3=9"));
    check("Guard2 retains both current low zeros",C.public_proof.includes("[hE2,hELow2,hVLow2,index_one_two ell,Nat.zero_add] at hGuard2"));
    check("Both E/V reflected windows supplied",C.public_proof.includes("hELow4Eq hEBackEq3 hVBackEq3 hEMap3"));
    check("ProfiledRun literal zero carry",C.public_proof.includes("hProfile.run.literal_carries t ell 3 d e")&&C.public_proof.includes("have hENongrow : carry E ell=0 := hECarries.1"));
    check("Both correlated rows literal",M.next_rows.length===2&&M.next_rows[0].U_T_R_G.join(",")==="5,11,2,5"&&M.next_rows[1].U_T_R_G.join(",")==="6,13,7,14"&&source.includes(C.rows_result));
    check("Full8 imported application",audit.includes("example"+C.header+" :\n"+C.full_result+" :=\n  "+C.endpoint+" t ell W d e g hCommon hK3"));
    check("Full18 imported consequence",audit.includes("example"+C.header+"\n"+C.full18_binders+" :\n"+C.returned_result));
    check("Returned audit operands ordered",audit.includes("p L hHistory hEleven hcU hcT hcR hZero hUEleven hGThirteen"));
    check("Two complete imported examples",(audit.match(/^example/gm)||[]).length===2);
    check("Reflected-carry audit namespace",audit.includes("open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
    check("One public axiom query in each file",(source.match(/^#print axioms /gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1);
    check("Source-only qualification",source.includes("SOURCE_ONLY_UNCOMPILED")&&audit.includes("SOURCE_ONLY_UNCOMPILED")&&input.new_native_invocations===0);
    check("Creation inventory2/2/2",V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.whole_body_count===3);
    for(const p of V.pairs) {
      const before=V.pool[p.before.computed_git_blob].body,after=V.pool[p.after.computed_git_blob].body,f=p.stages[0],r=p.reverse[0];
      check("Forward "+p.role,f.at_utf8===0&&before===f.delete&&f.insert===after);
      check("Reverse "+p.role,r.at_utf8===0&&after===r.delete&&r.insert===before);
    }
    check("First pair remains selected",parse("first").source.record.computed_git_blob===input.roles.source&&parse("first").audit.record.computed_git_blob===input.roles.audit);
    check("No earlier source comparison",H.source_comparison_dispatches_before_intent===0&&H.source_comparison_failures_before_intent===0&&H.changes.length===0);
    check("No ancestor replay or finite search",input.ancestor_reuse.old_source_gate_invocations===0&&input.ancestor_reuse.accepted_proof_replays===0&&input.finite_searches===0);
    const failures=checks.filter(x=>!x.pass);
    return {schema:"p196-zero-eleven-thirteen-source-checks436-v1",status:failures.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_ONLY",checks_count:checks.length,pass_count:checks.length-failures.length,failures,checks,custody,new_native_calls:0,qualification:"Literal source/custody comparisons with separately recorded manual mathematical review; not Lean verification."};
  } catch(e) {
    return {schema:"p196-zero-eleven-thirteen-source-checks436-v1",status:"ERROR",checks_count:checks.length,pass_count:checks.filter(x=>x.pass).length,checks,error:String(e),new_native_calls:0};
  }
}
