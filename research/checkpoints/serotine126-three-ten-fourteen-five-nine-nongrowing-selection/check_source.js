function checkNongrowingSelection(input,H) {
 const checks=[],add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const w=input.candidate,F=input.files,S=F.source.content,A=F.audit.content,P=F.parent_source.content,foundation=F.foundation.content;
 const raw=(body,name)=>{const token="theorem "+name,p=body.indexOf(token),q=body.indexOf(":=",p);if(p<0||q<0||body.indexOf(token,p+token.length)>=0)throw Error("Nonunique theorem "+name);return body.slice(p+token.length,q);};
 const type=raw(S,w.endpoint),parentType=raw(P,input.parent.endpoint),asm=input.assembly;
 const auditStart=A.indexOf("example"),auditType=A.slice(auditStart+7,A.indexOf(":=",auditStart));
 function bindingOK(row) {
  const b=row.binding,m=input.commit_records[b.commit],parts=b.path.split("/");
  if(!m||m.sha!==b.commit||b.parents.length!==parts.length||b.parents[0].tree!==m.tree.sha)return false;
  for(let i=0;i<parts.length;i++)if(b.parents[i].entry.path!==parts[i]||(i+1<parts.length&&(b.parents[i].entry.type!=="tree"||b.parents[i].entry.sha!==b.parents[i+1].tree)))return false;
  const z=b.parents.at(-1).entry;return same(z,b.entry)&&z.type==="blob"&&z.mode==="100644"&&z.sha===row.pin.git_blob&&z.size===row.pin.bytes;
 }
 for(const [key,row]of Object.entries(F)){
  add("whole_input_pin:"+key,same(H(row.content),row.pin),row.pin);
  add("actual_input_path:"+key,bindingOK(row),{commit:row.binding.commit,path:row.binding.path,git_blob:row.binding.entry.sha});
 }
 add("source_expected_pin",same(H(S),w.source_pin),w.source_pin);
 add("audit_expected_pin",same(H(A),w.audit_pin),w.audit_pin);
 add("same_actual_source_audit_origin",F.source.binding.commit===w.source_commit&&F.audit.binding.commit===w.source_commit,w.source_commit);
 const M=input.commit_records[w.source_commit];
 add("actual_source_sole_review_final",M.tree.sha===w.source_tree&&same(M.parents.map(x=>x.sha),[w.parent_final]),{tree:M.tree.sha,parent:w.parent_final});
 add("source_exact_two_additions",input.source_delta.length===2&&input.source_delta.every(x=>x.status==="added"&&x.before===null&&x.path.startsWith(w.prefix+"/sources/")),input.source_delta);
 add("source_delta_objects",input.source_delta.every(x=>[w.source_pin.git_blob,w.audit_pin.git_blob].includes(x.after.sha)),"Exact source/audit blobs.");
 add("one_public_endpoint",same([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[w.endpoint]),w.endpoint);
 add("one_private_helper",same([...S.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["same_forward_fourth_contradiction"]),"One local SAME-map contradiction.");
 add("exact_direct_imports",same([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums",input.parent.module]),"Only Foundation 和 the exact pending full-history parent.");
 add("exact_module_namespace",S.includes("namespace "+w.module)&&S.endsWith("end "+w.module+"\n"),w.module);
 add("full_raw_type_pin",same(H(type),w.type_pin),w.type_pin);
 add("trimmed_type_pin",same(H(type.trim()),w.trimmed_type_pin),w.trimmed_type_pin);
 add("full_literal_audit_type",type===auditType,"Complete source/audit raw types are identical.");
 add("single_exact_mode_insertion",type.split(asm.added).length===2&&asm.added==="      carry (columnSum r7 N7) N7 = 0 ∧\n"+asm.needle,"One new explicit nongrowing conjunct.");
 add("whole_parent_type_inverse",type.replace(asm.added,asm.needle)===parentType,"The full old16422-byte statement is recovered byte-for-byte.");
 add("exact_41_byte_extension",H(type).bytes-H(parentType).bytes===41&&asm.added_bytes===41,"No other type edit.");
 const premise="\n    \n    (k W a : Nat) (d : Nat → Nat)\n    (ha : a ≤ 1)\n    (hcanon : Canonical (orbit 196 k) d W)\n    (h0 : columnSum d W 0 = 3)\n    (h1 : columnSum d W 1 = 10)\n    (h2 : columnSum d W 2 = 14+2*a) :\n";
 add("nine_original_inputs",type.startsWith(premise)&&parentType.startsWith(premise),["k","W","a","d","ha","hcanon","h0","h1","h2"]);
 add("all_old_witnesses_clocks_maps_literal",type.replace(asm.added,asm.needle)===parentType&&type.includes("Canonical (orbit 196 (k-7)) r7 N7"),"Same r7 witness; every inherited field remains literal.");
 add("expanded_audit_full_call",A.includes("exact "+w.module+"."+w.endpoint+" k W a d ha hcanon h0 h1 h2")&&[...A.matchAll(/^example\b/gm)].length===1,"Full nine-caller example.");
 add("exact_audit_import",same([...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[w.module]),w.module);
 add("exact_source_axiom_print",same([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[w.endpoint]),w.endpoint);
 add("exact_audit_axiom_print",same([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[w.module+"."+w.endpoint]),w.module+"."+w.endpoint);
 const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
 add("strict_source_audit_options",same([...S.matchAll(/^set_option .+$/gm)].map(x=>x[0]),options)&&same([...A.matchAll(/^set_option .+$/gm)].map(x=>x[0]),options),options);
 add("explicit_open_context",S.includes("open DecimalDigits FoldedDecimal Lychrel196")&&A.includes("open DecimalDigits FoldedDecimal Lychrel196"),"Both source 和 imported audit contexts.");
 add("no_admitted_unsafe_native_proof",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe|by_contra)\b/.test(S+"\n"+A)&&!/^axiom /m.test(S+"\n"+A),"Only ordinary Std tactics 和 exact public APIs.");
 const sourceExpected=asm.header+asm.helper+"theorem "+w.endpoint+type+asm.scaffold+asm.suffix+"#print axioms "+w.endpoint+"\n\nend "+w.module+"\n";
 add("complete_source_assembly",S===sourceExpected,"Whole source reconstructs from the published components.");
 add("scaffold_single_supplier_change",asm.scaffold.replace(asm.new_call,asm.old_call)===asm.old_scaffold&&asm.old_scaffold.split(asm.old_call).length===2,"Only the parent supplier name changes in the inherited tuple-reconstruction scaffold.");
 add("scaffold_present_in_exact_parent",P.includes(asm.old_scaffold),"The inherited scaffold is bound to complete ffca source.");
 const main=S.slice(S.indexOf(":= by",S.indexOf("theorem "+w.endpoint)));
 add("one_exact_parent_call",main.split("ThreeTenFourteenGrowingBitZeroFourthProfile."+input.parent.endpoint+"\n      k W a d ha hcanon h0 h1 h2").length===2,"The pending parent is applied once with unchanged callers.");
 add("other_outer_arms_returned",main.includes("hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,hbranch9,?_,hbranch8"),"The u0/e0 和 u1 arms are retained directly.");
 add("same_branch_guard",main.includes("intro hu0 he1")&&main.includes("hbranch14 hu0 he1"),"The new mode selection remains under u=0/e=1.");
 add("same_tail_witness_return",main.includes("refine ⟨r7,N7,hcanR7,hadmR7,hN4,hnextR7,hjoinR7,?_⟩"),"No predecessor witness is replaced.");
 add("nongrowing_arm_retained",main.includes("· exact ⟨hng7.1,Or.inl hng7⟩"),"The existing nongrowing packet supplies the new mode field.");
 add("only_growing_arm_contradicted",main.includes("rcases hfourths with ⟨_hh7zero,_hPlo,_hPhi,_hRhi,hTlo,hThi⟩")&&main.includes("exact False.elim hfalse"),"Only the impossible growing alternative is eliminated.");
 add("same_s14_r14_q14_arguments",main.includes("(M-1) M (columnSum s14 (M-1)) (columnSum r14 (M-1))\n      (columnSum q14 M)"),"Exact retained three row functions 和 widths.");
 add("same_admissibility_and_modes",main.includes("hadmS14 hadmR14 hadmQ14 hngS14 hgR14"),"Retained NG s14 和 G r14.");
 add("exact_carry_and_coefficient_ports",main.includes("hslo.2.2.2 hshi.2.2.2 hrvals.2.2 hrlo.2.2.2 hqhi.2.2.2"),"s low/high3, r column2/low3, q high3.");
 add("exact_two_column_map_instances",main.includes("(hjoinS14 3 (by omega)) (hjoinR14 3 (by omega)) hTlo hThi"),"Both supplied full maps are instantiated at3.");
 const helper=asm.helper;
 const frames={
  width_guard:"(hL : 4 ≤ L) (hLW : L+1 = W)",
  all_admissible_rows:"(haS : Admissible L s) (haR : Admissible L r)\n    (haQ : Admissible W q)",
  s_cuts:"(hsLow3 : carry s 3 = 0) (hsHigh3 : carry s (L-3) = 0)",
  r_coefficient_and_cut:"(hr2 : r 2 = 18) (hrLow3 : carry r 3 = 1)",
  q_cut:"(hqHigh3 : carry q (W-3) = 0)",
  local_maps:"(hSR : nextColumns s L 3 = r 3)\n    (hRQ : nextColumns r L 3 = q 3)",
  inherited_bounds:"(hsLower : 5 ≤ s 3) (hsUpper : s 3 ≤ 9) : False",
  high_index:"have hindex : L-1-3 = L-4 := by omega",
  s_low_transition:"folded_carry_transition s L 3\n    (by omega) haS.2.2.2.1",
  s_low4:"have hsLow4 : carry s 4 = 0 := by omega",
  nongrowing_emission:"next_column_no_overflow s L 3\n    (by omega) haS.2.2.2.1 hngS",
  r_lower:"have hrLower : 10 ≤ r 3 := by omega",
  r_upper:"have hrUpper := haR.2.2.1 3 (by omega)",
  r_high4_bound:"carry_bounded r L haR.2.2.1 (L-4) (Nat.sub_le L 4)",
  r_high_transition:"folded_carry_transition r L 3\n    (by omega) haR.2.2.2.1",
  r_high3_one:"have hrHigh3 : carry r (L-3) = 1 := by omega",
  delayed_index:"have hdelayIndex : L-1-2 = L-3 := by omega",
  delayed_update:"folded_delay_update r L 2 (by omega) haR.2.2.2.1",
  growing_emission:"folded_emission_overflow r L 3 (by omega) hgR",
  emission_join:"rw [hrDelay, hrLow3, hRQ] at hrEmit",
  exact_modulus:"have hrMod : (r 3+1)%10+9 = r 3 := by omega",
  explicit_lower_transport:"have hqLower : 10 ≤ q 3 := by\n    rw [hrEmit, hrMod]\n    exact hrLower",
  q_reflected_transition:"folded_carry_transition q W 3\n    (by omega) haQ.2.2.2.1",
  final_zero_cut:"rw [hqHigh3] at hqHigh\n  omega"
 };
 for(const [id,frame]of Object.entries(frames))add("proof_frame:"+id,helper.includes(frame),frame);
 for(const [name,header]of Object.entries(input.foundation_apis))add("exact_foundation_api:"+name,foundation.includes(header)&&helper.includes(name),header);
 add("source_only_marker",S.includes("SOURCE_ONLY_UNCOMPILED")&&S.includes("The parent and this source remain native pending"),"No Lean/native claim.");
 const PR=JSON.parse(F.parent_review.content);
 add("current_parent_review_origin",PR.source_origin_commit===input.parent.source&&PR.reviewed_commit===input.parent.source&&PR.source.git_blob===F.parent_source.pin.git_blob,"Actual ffca full-source review.");
 add("current_parent_review_status",PR.status==="SOURCE_API_PASS_NATIVE_PENDING"&&PR.native_acceptance===false&&PR.checks_passed===140&&PR.checks_failed===0,"Parent140/0 remains separately attributed.");
 const parentFQ=input.parent.module+"."+input.parent.endpoint;
 add("parent_full_reviewed_type",PR.raw_public_types[parentFQ]===parentType&&same(PR.raw_type_pins[parentFQ],H(parentType)),"The entire imported type matches the genuine report.");
 add("parent_review_final_actual_ancestry",same(input.commit_records[input.parent.genuine_final].parents.map(x=>x.sha),[input.parent.genuine_report])&&w.parent_final===input.parent.genuine_final,"Actual source descends from the complete parent genuine final.");
 add("foundation_accepted_source_exact",F.foundation.pin.bytes===input.accepted_foundation.source.bytes&&F.foundation.pin.sha256===input.accepted_foundation.source.sha256&&F.foundation.pin.git_blob===input.accepted_foundation.source.git_blob,input.accepted_foundation.source);
 const U=JSON.parse(F.foundation_custody.content),providers=Array.isArray(U.providers)?U.providers:Object.values(U.providers);
 add("foundation_accepted_metadata_exact",same(providers.find(x=>x.module==="P196.Foundations.LychrelDigitSums"),input.accepted_foundation),"Existing accepted source/object identity; no body acquisition.");
 const Case=JSON.parse(F.accepted_lookup_case.content);
 for(const [key,stem]of [["lookup_six_three_fourteen","SixThreeFourteenFourPredecessorProfile"],["lookup_five_nine_nine","FiveNineNineIncomingProfile"]]){
  const provider=Case.providers.find(x=>x.module.endsWith("."+stem));
  add("accepted_lookup_source:"+stem,provider&&same(F[key].pin,provider.source)&&provider.accepted_record.status==="STANDALONE_ACCEPTED_MODULE"&&provider.accepted_record.source_sha256===F[key].pin.sha256,"Complete existing accepted source 和 saved case metadata agree.");
  add("accepted_lookup_stages:"+stem,provider&&provider.accepted_record.stage_receipts.length===3&&provider.accepted_record.stage_receipts.every(x=>x.status==="PASS"),provider?.accepted_record.stage_receipts);
 }
 add("ownership_record_current",input.ownership.comment_id===8116970680&&input.ownership.recent_page4_count===42&&input.ownership.lookup_conclusion.includes("bounded"),"Current known-owner anchors, complete page4 和 exact accepted source inventory.");
 add("source_authorship_qualified",input.source_authorship.current_author==="R126"&&input.source_authorship.parent_author==="Root95"&&input.source_authorship.parent_reviewer==="R126"&&input.source_authorship.root_symbolic_confirmation===true,input.source_authorship);
 add("zero_execution_custody_ref_actions",Object.values(input.actions).every(x=>x===0),input.actions);
 return {schema:"p196-five-nine-nongrowing-selection-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,qualification:"Author static source/API/custody checks only. No Lean elaboration, original proof replay, scalar enumeration or native acceptance is claimed."};
}
