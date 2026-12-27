function checkTenEightThirteen(I,U,P,G) {
 const checks=[];const add=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail});
 const H=t=>{const b=U.utf8encode(t);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob||a.git_blob_sha1)===(b.git_blob||b.git_blob_sha1);
 add("candidate_source_exact_pin",pin(H(I.source),I.source_pin));
 add("candidate_audit_exact_pin",pin(H(I.audit),I.audit_pin));
 const ds=P.declarations(I.source),pub=ds.filter(d=>!d.private),aud=P.auditExamples(I.audit);
 add("one_public_endpoint",pub.length===1&&pub[0].name===I.endpoint);
 add("raw_public_type_exact",pub[0].raw_type===I.raw_type);
 add("seven_explicit_callers",eq(P.explicitArguments(pub[0].raw_type),["k","W","d","hcanon","h0","h1","h2"]));
 add("literal_full_audit",aud.length===1&&aud[0].raw_type===pub[0].raw_type);
 add("audit_exact_application",I.audit.includes(I.module+"."+I.endpoint+" k W d hcanon h0 h1 h2"));
 add("audit_namespace_scope",I.audit.includes("open DecimalDigits FoldedDecimal Lychrel196"));
 add("audit_no_hidden_width_clock",!P.explicitArguments(aud[0].raw_type).includes("hk")&&!P.explicitArguments(aud[0].raw_type).includes("hW"));
 add("audit_prints_axioms",I.audit.includes("#print axioms "+I.module+"."+I.endpoint));
 for(const f of ["source","audit"]) {
   add(f+"_no_holes",!/(\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|by_contra)/.test(I[f]));
   add(f+"_strict_autoimplicit",I[f].includes("set_option autoImplicit false"));
   add(f+"_synchronous_elaboration",I[f].includes("set_option Elab.async false"));
 }
 const imports=I.source.split("\n").filter(l=>l.startsWith("import "));
 add("five_direct_imports",eq(imports,["import P196.Foundations.LychrelDigitSums","import P196.Direct196Nongrowth.FiveSmallIncoming","import P196.Direct196Nongrowth.TwoTenTwelveIncoming","import P196.Direct196Overflow.ZeroGapASecondActual","import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 add("no_pending_object_import",!imports.some(l=>/TenEightSeventeen|NineEighteenAffine|TenEightFourObstruction/.test(l)));
 for(const [name,d] of Object.entries(I.donors)) add("whole_donor_pin_"+name,pin(H(d.body),d.pin));
 const donorMap={accepted_nine_eighteen:"nine_eighteen",accepted_two_eleven_thirteen:"accepted_two_eleven_thirteen",pending_ten_eight_seventeen:"pending_ten_eight_seventeen",pending_ten_eight_four:"pending_ten_eight_four"};
 for(const b of I.literal_blocks){
   const cand=ds.find(d=>d.name===b.name),don=P.declarations(I.donors[donorMap[b.origin]].body).find(d=>d.name===b.name);
   add("literal_candidate_"+b.name,cand&&cand.whole===b.body);
   add("literal_whole_donor_"+b.name,don&&don.whole===b.body);
 }
 add("fourteen_literal_blocks",I.literal_blocks.length===14);
 const nr=JSON.parse(I.accepted_receipts.nine_eighteen.body);
 const selected=nr.accepted.find(d=>d.module==="P196.Actual196NongrowthAdjacency.NineEighteenAffineIncomingProfile");
 add("nine_acceptance_full_receipt_pin",pin(H(I.accepted_receipts.nine_eighteen.body),I.accepted_receipts.nine_eighteen.pin));
 add("nine_accepted_source_digest",selected.source_sha256===H(I.donors.nine_eighteen.body).sha256&&selected.source_bytes===H(I.donors.nine_eighteen.body).bytes);
 add("nine_three_accepted_stages",selected.stage_receipts.length===3&&selected.stage_receipts.every(x=>x.status==="PASS"));
 add("nine_saved_acceptance_status",nr.full_cohort_native_acceptance===true&&nr.checks_failed===0);
 add("ng_point_six_new",ds.find(d=>d.name==="ng_one_zero_six").raw_type.includes("NgCell x 1 0 6"));
 add("new_third_keeps_both_bits",ds.find(d=>d.name==="second_growing_thirteen").raw_type.includes("x = 4+9*v"));
 const body=n=>ds.find(d=>d.name===n).body;
 add("direct_public_five_small",body("five_four_six_predecessor").includes("FiveSmallIncoming.five_small_incoming_cover"));
 add("direct_public_two_ten",body("two_twelve_two_predecessor").includes("TwoTenTwelveIncoming.two_ten_twelve_incoming_cover"));
 add("direct_public_previous_columns",body("previous_wide").includes("ZeroGapASecondActual.previous_columns"));
 add("direct_public_global",body("actual_five_four_six_impossible").includes("Actual196OuterOneGlobal.actual196_outer_one_tail"));
 add("ng_middle_target_six",ds.find(d=>d.name==="five_four_six_predecessor").raw_type.includes("p 2 = 2"));
 add("ng_last_target_two",ds.find(d=>d.name==="two_twelve_two_predecessor").raw_type.includes("p 2 = 1"));
 add("same_terminal_global_bound",body("actual_five_four_six_impossible").includes("(k-2) q W hq hq0")&&body("actual_five_four_six_impossible").includes("rw [hq1,hq2] at hbound"));
 add("first_growing_keeps_zero_bit",ds.find(d=>d.name==="first_growing_profile").raw_type.includes("p 2 = 4+9*b"));
 add("second_actual_edge_selects_bit",ds.find(d=>d.name==="second_incoming_profile").raw_type.includes("b = 1"));
 add("second_ng_reuses_accepted_obstruction",body("second_incoming_profile").includes("ng_0_1_eighteen_impossible"));
 add("first_case_not_prematurely_selected",!body("first_growing_profile").includes("b = 1"));
 for(const token of ["7 ≤ W","6 ≤ L","5 ≤ M","Canonical (orbit 196 (k-1)) r L","Canonical (orbit 196 (k-2)) q M","Admissible L (columnSum r L)","Admissible M (columnSum q M)","nextWidth (columnSum r L) L = W","nextWidth (columnSum q M) M = L","nextColumns (columnSum r L) L i = columnSum d W i","nextColumns (columnSum q M) M i = columnSum r L i","L+1 = W","M+1 = L","[9,18,13]","[0,0,1,1]","[1,1,1,h]","[18,18,4+9*v]","[0,1,1,v]","[1,1,v,w]","(L = 6 → h = 1)","(M = 5 → v = 0 ∧ w = 1)","(M = 6 → w = v)"]) add("public_field_"+token,I.raw_type.includes(token));
 for(const token of ["numeric196_width_bounds k","W = 3","W = 4","have hk3 : 3 ≤ k","previous_wide (k-1) L r","have htime : (k-1)-1 = k-2","odd_center_input r 2","odd_center_input q 2","have hL5 : 5 ≤ L","have hL6 : 6 ≤ L"])add("public_proof_"+token,pub[0].body.includes(token));
 add("typed_r_width6_equality",pub[0].body.includes("exact rh3.symm.trans hsame"));
 add("typed_q_width5_equality",pub[0].body.includes("exact ⟨hv0,qh3.symm.trans hsame⟩"));
 add("typed_q_width6_equality",pub[0].body.includes("exact qh3.symm.trans hsame"));
 add("root_correction_preserved",I.prepublication_corrections.length===1);
 add("all_forbidden_operations_zero",Object.values(I.operations).every(x=>x===0));
 add("native_pending_explicit",I.status==="SOURCE_ONLY_UNCOMPILED_NATIVE_PENDING");
 add("receipt_whole_pin",pin(H(I.pending_receipt.text),I.pending_receipt.pin));
 add("receipt_standalone_sha_null",I.pending_receipt.standalone_final_commit===null);
 const balance=t=>{const st=[];const pairs={")":"(","]":"[","}":"{"};for(const c of t){if("([{".includes(c))st.push(c);else if(")]}".includes(c)){if(st.pop()!==pairs[c])return false;}}return st.length===0;};
 add("public_type_delimiters",balance(I.raw_type));
 add("audit_type_delimiters",balance(aud[0].raw_type));
 return {schema:"p196-ten-eight-thirteen-source-author-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,operations:I.operations,qualification:"Static text/API/assembly checks only; no Lean compilation, kernel replay, scalar census, binary or original access."};
}
