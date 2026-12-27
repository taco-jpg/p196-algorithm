function buildActualGSeventhRoom(inputRaw,programText,reproducerText){
 const I=JSON.parse(inputRaw), U=eval(I.utilities),{pin,declarations,args}=U;
 const checks=[],C=(id,ok,detail)=>{if(!ok)throw Error(id);checks.push({id,status:"PASS",...(detail===undefined?{}:{detail})});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const exact=(id,s,p)=>C(id,same(pin(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 const module="P196.Direct196Nongrowth.ElevenSixFourteenActualNongrowingSevenNineTenRoom";
 const name="actual196_eleven_six_nongrowing_seven_nine_ten_room";
 const pmodule="P196.Direct196Nongrowth.ElevenSixFourteenActualNongrowingSevenNineTenPreimage";
 const pname="actual196_eleven_six_nongrowing_seven_nine_ten_preimage";
 const sn="actual196_same_predecessors_seventh";
 C("input_schema",I.schema==="p196-actualG-seventh-room-inputs-v1");
 C("all_actions_source_and_data_only",I.native===0&&I.provider_original_acquisitions===0&&I.ref_actions===0);
 C("genuine_parent_r1_locator",I.parent.packet.git_blob==="44894c12abbabd2974976029b63ba8c5b54aa59b"&&I.parent.packet.created&&I.parent.packet.full_readback);
 exact("current_parent_source",I.parent.source.text,I.parent.source);
 exact("current_parent_audit",I.parent.audit.text,I.parent.audit);
 C("parent_scope_source_pin",I.parent.source.git_blob==="4efa43eb2305d60240fb077fe4c3c59887c25e2e");
 C("parent_scope_audit_pin",I.parent.audit.git_blob==="a293c1676130d1b4fa66a8e7c4fa8e1d2a198903");
 C("parent_not_native_accepted",I.parent.status.includes("SOURCE_ONLY")&&I.parent.status.includes("PENDING"));
 exact("current_parent_independent_review_body",I.parent.independent_review.text,I.parent.independent_review);
 C("current_parent_independent_review_locator",I.parent.independent_review.git_blob==="09f3f2411a5d4907ddacc1ed37b768425956bd79");
 const gr=JSON.parse(I.parent.independent_review.text);
 C("current_parent_independent_PASS",gr.status==="PASS_SOURCE_API_MATHEMATICS"&&gr.passed===370&&gr.failed===0&&gr.findings_count===22);
 C("current_parent_independent_exact_source_audit",gr.source.git_blob===I.parent.source.git_blob&&gr.audit.git_blob===I.parent.audit.git_blob&&gr.source_packet.git_blob===I.parent.packet.git_blob);
 const ps=declarations(I.parent.source.text),p=ps[pname];
 C("one_parent_endpoint",Object.keys(ps).length===1&&!!p&&!p.private);
 const pr=JSON.parse(I.parent.author_scope_review),repair=JSON.parse(I.parent.scope_repair);
 C("parent_exact_scope_review",pr.check_count===31&&pr.finding_count===7&&pr.native===0&&pr.source.git_blob===I.parent.source.git_blob&&pr.audit.git_blob===I.parent.audit.git_blob);
 C("original_scope_history_retained",JSON.stringify(repair).includes("8fc742d72dc324a5064dfd7389eed31b180b9a75"));
 const pd=args(p.header,pname);
 C("original16_arguments",same(pd,["t","d","L","hd","hL","hp","f","a","F","A","hf","ha","v","hRoom","hSeventeen","hZero"]));
 exact("accepted_seventh_source_body",I.seventh.content,I.seventh);
 C("accepted_seventh_exact_identity",I.seventh.git_blob==="be5a15fc2845ce1b6855bbe8032f86e84c6307fb");
 const sd=declarations(I.seventh.content),seventh=sd[sn];
 C("accepted_seventh_public_endpoint",!!seventh&&!seventh.private);
 C("accepted_seventh15",same(args(seventh.header,sn),["t","f","a","e","d","F","A","E","L","hf","ha","he","hd","hL","hcurrent"]));
 for(const fact of [
  "L = F+3 ∧ 6 < F","columnSum a A 5 = 14","(columnSum f F 5 = 6 ∨ columnSum f F 5 = 15)","columnSum a A 6 ≤ 16",
  "carry (columnSum e E) (E-6) = 1"
 ])C("seventh_public_fact:"+fact,seventh.header.includes(fact));
 const ctx=I.accepted_provider_context;
 exact("root_admission_body",ctx.root_admission.text,ctx.root_admission);
 C("root_admission_exact_locator",ctx.root_admission.git_blob==="8dc966cb2c36c9b5763db5447ad523c1f3cd3eea");
 const adm=JSON.parse(ctx.root_admission.text),am=adm.modules[0];
 C("genuine_existing_accepted_context",adm.status==="ADMITTED"&&adm.modules.length===1);
 C("existing_full_original_review",am.independent_original_review.git_blob==="7e8ca451239cf65982c9e1e26731787e73205a5a");
 exact("old_copy_receipt_body",ctx.original_copy_receipt.text,ctx.original_copy_receipt);
 C("actual_old_copy_receipt_identity",ctx.original_copy_receipt.git_blob==="524d195c6d20141b75f683271e58b81efa261788");
 const receipt=JSON.parse(ctx.original_copy_receipt.text);
 C("old_native_zero",receipt.old_native===0);
 C("three_existing_stages",same(am.actual_stages.map(s=>s.record.stage),["compile","replay","audit"]));
 for(const st of am.actual_stages){
  C("existing_stage_success:"+st.record.stage,st.record.exit_code===0&&st.record.status==="PASS");
  C("existing_stage_exact_copy_receipt:"+st.record.stage,st.record.dependency_reuse_sha256===ctx.original_copy_receipt.sha256);
 }
 const path="P196/Direct196Nongrowth/ElevenSixFourteenIncomingSeventh";
 for(const ext of [".lean",".olean"]){
  const o=ctx.actual_existing_file_observations[path+ext],r=receipt.files[path+ext];
  C("actual_old_supplier_copied:"+ext,!!o&&!!r&&o.bytes===r.bytes&&o.sha256===r.sha256);
 }
 C("seventh_source_copy_matches",ctx.actual_existing_file_observations[path+".lean"].git_blob===I.seventh.git_blob);
 C("seventh_object_actual_identity",ctx.actual_existing_file_observations[path+".olean"].git_blob==="ab49ae77453c429c116974b3c346df341a92c5ff");
 exact("Foundation_complete_source",I.foundation.text,I.foundation);
 C("Foundation_exact_identity",I.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 for(const statement of [
  "theorem columnSum_symmetric (d : Nat → Nat) (L i : Nat) (hi : i < L) :\n    columnSum d L i = columnSum d L (L - 1 - i)",
  "theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1",
  "theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)",
  "theorem canonical_exists (n : Nat) (hn : 0 < n)"
 ])C("Foundation_API:"+statement.split("\n")[0],I.foundation.text.includes(statement));
 const s=I.source,a=I.audit,ds=declarations(s),d=ds[name];
 C("exact_new_source_pin",pin(s).git_blob==="ad9aff6c6af3aac096adec3419a44827f22eff3c");
 C("exact_new_audit_pin",pin(a).git_blob==="f5b6d8fd96386f1d7e5bd987589a570afeb86309");
 C("one_new_public_endpoint",Object.keys(ds).length===1&&!!d&&!d.private);
 C("same16_arguments",same(args(d.header,name),pd));
 const separator="(hZero : columnSum a A (v+2)=0) :\n";
 C("unique_public_domain_end",p.header.split(separator).length===2&&d.header.split(separator).length===2);
 const domain=p.header.slice(p.header.indexOf("\n"),p.header.indexOf(separator)+separator.length);
 const parentResult=p.header.slice(p.header.indexOf(separator)+separator.length);
 const newHead="theorem "+name+domain+"    (\n"+parentResult+"\n    ) ∧ 6≤v ∧ v+8<F ∧\n    (columnSum a A v=11 → 7≤v)";
 C("whole_parent_type_literal_inverse",d.header===newHead);
 const publicDomain=d.header.slice(d.header.indexOf("\n"),d.header.indexOf(separator)+separator.length);
 C("all16_hypotheses_literal_exact",publicDomain===domain);
 C("all_six_g_rows_unchanged",parentResult.split("] = [").length===p.header.split("] = [").length&&newHead.includes(parentResult));
 C("all_eight_actual_g_carries_unchanged",newHead.includes("carry (columnSum g G) (v+3)")&&newHead.includes("carry (columnSum g G) (G-(v+3))")&&newHead.includes(parentResult));
 C("same_F_A_and_canonical_g_witness_preserved",newHead.includes("Canonical (orbit 196 (t-4)) g G")&&newHead.includes("G=F")&&newHead.includes("nextColumns (columnSum g G) G j=columnSum f F j"));
 C("exact_imports",same(s.split("\n").filter(x=>x.startsWith("import ")),["import "+pmodule,"import P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh"]));
 const lexical="open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\nopen DecimalPrefixObstruction SevenColumnProjection\nopen DecimalZeroGap\n";
 for(const [label,text] of [["source",s],["audit",a]]){
  C("explicit_lexical_scope:"+label,text.includes(lexical));
  C("one_DecimalZeroGap_open:"+label,text.split("open DecimalZeroGap\n").length===2);
  for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])
   C("fixed_option:"+label+":"+opt,text.includes(opt));
  C("no_unproved_declaration:"+label,!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(text.replace(/^#print axioms.*$/gm,"")));
 }
 const call="t d L hd hL hp f a F A hf ha v hRoom hSeventeen hZero";
 C("one_exact_parent_application",d.body.split(pmodule+"."+pname).length===2&&d.body.includes(pmodule+"."+pname+"\n      "+call));
 C("internal_e_only",d.body.includes("obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))")&&!pd.includes("e")&&!pd.includes("he"));
 C("positive_actual_orbit",d.body.includes("(orbit_positive 196 (by decide) (t-1))"));
 C("one_exact_seventh_application",d.body.includes("P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh."+sn+"\n      t f a e d F A E L hf ha he hd hL hp"));
 C("correct16_result_projection",d.body.includes("⟨_hLF,_hF7,_hF4,_hA5,hF5,_hA6,_hE5,_hE6Lower,_hE6Upper,\n      _hRemainder,_hCurrent6,_hALow6,_hABack5,_hELow6,_hEBack5,_hEBack6⟩"));
 C("retain_whole_parent_before_projection",d.body.includes("have hFrame := hParent.1")&&d.body.includes("exact ⟨hParent,hV6,hFar,hConditional⟩"));
 C("actual_room_projection",d.body.includes("_hBack0,_hBack1,_hBack2,hFRoom,hV5,hFarOld,hIfEleven"));
 C("v5_excluded_by_actual_f5",d.body.includes("by_cases hFive : v=5")&&d.body.includes("rw [hFive] at hAtFive")&&d.body.includes("rcases hF5 with hSix | hFifteen <;> omega"));
 C("reflection_exact_five",d.body.includes("have hReflected : F-1-(v+2)=5 := by omega"));
 C("symmetry_at_actual_v_plus_two",d.body.includes("columnSum_symmetric f F (v+2) hFRoom")&&d.body.includes("rw [hTen,hReflected] at hSym"));
 C("conditional_uses_original_previous_column",d.body.includes("hIfEleven hEleven")&&d.body.includes("columnSum a A v=11 → 7≤v"));
 C("canonical_F_admissibility",d.body.includes("NormalizationBridge.canonical_admissible\n      (orbit 196 (t-3)) f F hf"));
 C("actual_carry_bound",d.body.includes("carry_bounded (columnSum f F) F hfAdm.2.2.1 v (by omega)"));
 C("v6_indices_explicitly_rewritten",d.body.includes("rw [hSix] at hPrevious hCarryBound")&&d.body.includes("change columnSum f F 5 = 4+9*carry (columnSum f F) 6 at hPrevious"));
 C("all_f5_alternatives_retained",d.body.includes("rcases hF5 with hFifthSix | hFifthFifteen <;> omega"));
 C("no_G_cut_identification",!d.body.includes("carry (columnSum g G)")&&!d.body.includes("G=F"));
 const settings="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const expectedAudit="import "+module+"\n\n"+lexical+"\n"+settings+"\n"+newHead.replace("theorem "+name,"example")+" := by\n  exact "+module+"."+name+"\n    "+call+"\n\n#print axioms "+module+"."+name+"\n";
 C("complete_literal_audit_exact",a===expectedAudit);
 C("one_axiom_audit",a.split("#print axioms").length===2);
 const E=I.nonimported_eighth_context;
 exact("bounded_extra_supplier_source",E.content,E);
 C("Eighth_requires_seventh_current_nine",E.content.includes("(hu6 : columnSum d L 6 = 9)"));
 C("Eighth_conditional_f6",E.content.includes("(columnSum f F) 6 = 7 ∨ (columnSum f F) 6 = 16"));
 C("Eighth_not_imported",!s.includes("import P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth"));
 C("bounded_lookup_no_equivalent",I.lookup.bound_search_returncode===1&&I.lookup.bound_matches.length===0);
 C("lookup_qualification_retained",I.lookup.qualification.includes("Bounded")&&I.lookup.qualification.includes("No assertion"));
 C("author_harness_history_disclosed",I.author_history.entries.length===1&&I.author_history.entries[0].failed_assertion==="Eighth_conditional_f6"&&I.author_history.entries[0].native===0);
 const findings=[
  "The complete original16 domain is literal; no extra canonical E, G, growth, history, prefix or future-column premise is added.",
  "The entire corrected G-parent conclusion, SAME F/A and existential canonical G witness, all six alternatives and all eight actual carries are retained as the first conjunct.",
  "Canonical E is obtained internally solely to invoke the exact accepted IncomingSeventh15 API on the SAME supplied F/A/current prefix.",
  "The fifth predecessor column is 6 or15. It excludes v=5 because the retained frame has f(v)=7, hence6≤v.",
  "Failure of v+8<F together with retained v+7<F fixes the reflected index F−1−(v+2) at5. Actual symmetry transports f(v+2)=10 there, contradicting6/15.",
  "Under a(v)=11, the retained previous-column identity at v=6 would give f5=4+9c with actual c≤1. Neither6 nor15 is possible, hence7≤v.",
  "No current or reflected G carry is equated with any F carry; canonical transport and six-profile history are reused unchanged.",
  "The full1 audit expands the complete parent conclusion, every six-case carry row and all three new bounds; exact16 application and axiom suffix are present.",
  "Both source and audit explicitly open DecimalZeroGap; the historical G8fc namespace defect remains disclosed in the separate parent R1 record.",
  "Accepted Seventh is bound through the existing Root U12 admission and its exact original dependency-copy receipt and stage references; this is not a newly recovered standalone Seventh admission.",
  "No exact stronger supplier was found in the bounded current local source search. This is not a universal repository-history claim.",
  "The nearby Eighth endpoint adds d6=9. Its conditional f6=7/16 statement does not justify a further unconditional bound here.",
  "Immediate nonsharp arithmetic consequences are F≥15 and L≥18; under a(v)=11 they become F≥16 and L≥19. They are not additional public fields.",
  "This is author source/data validation only. The exact G-parent independent370+22 review is bound; its native admission remains separate. No new native, provider-original or ref action occurred."
 ];
 const endpoints={schema:"p196-full-endpoints-v1",module,source:pin(s),audit:pin(a),full_endpoint_count:1,endpoints:[{name,fully_qualified_name:module+"."+name,argument_count:16,parameters:pd,complete_public_header:newHead,complete_literal_audit:a}]};
 const report={schema:"p196-actualG-seventh-room-author-review-v1",status:"PASS_SOURCE_DATA_NATIVE_UNRUN",author:I.author,input:pin(inputRaw),program:pin(programText),module,source:pin(s),audit:pin(a),full_endpoint_count:1,argument_count:16,checks,check_count:checks.length,findings,finding_count:findings.length,native:0,provider_originals:0,refs:0};
 const proofNote="# Actual canonical predecessor room\n\nThe new conclusion appends `6≤v`, `v+8<F`, and `columnSum a A v=11 → 7≤v` to the complete literal parent result.\n\nThe accepted Seventh endpoint gives `columnSum f F 5=6 ∨ columnSum f F 5=15` for the SAME canonical predecessors and six-column current prefix. An internal canonical E supplies its existing fifteenth-argument interface. No public premise changes.\n\nAt v=5, the parent's `f(v)=7` contradicts that pair. If `v+8<F` fails, the old `v+7<F` makes `F−1−(v+2)=5`; symmetry then identifies f5 with10. Finally, if a(v)=11 and v=6, the parent's previous-column identity makes f5 equal4+9c with the actual carry c≤1, again impossible. The proof explicitly rewrites the actual indices before arithmetic.\n\nThe entire existential G predecessor and all six correlated profiles remain unchanged. This argument never identifies G and F cuts.\n\nThe accepted Seventh copy provenance is carried by an existing admitted original dependency receipt. The current G bridge has a separately bound independent370+22 source review; its native gate remains pending. This packet adds no native result.\n\nThe bounded supplier search found no exact stronger endpoint in the current local corpus. The adjacent Eighth theorem needs the additional current d6=9 premise, so it yields no further unconditional bound under this interface. The three new bounds and accepted L=F+3 give nonsharp consequences F≥15,L≥18, and conditionally F≥16,L≥19; no maximality is asserted.\n";
 const files={
  "ElevenSixFourteenActualNongrowingSevenNineTenRoom.lean.txt":s,
  "ImportedAudit.lean.txt":a,
  "ENDPOINTS.json":JSON.stringify(endpoints,null,2)+"\n",
  "AUTHOR_CHECKS.json":JSON.stringify(report,null,2)+"\n",
  "AUTHOR_HISTORY.json":JSON.stringify(I.author_history,null,2)+"\n",
  "PROOF.md":proofNote,
  "INPUTS.json":inputRaw,
  "build_packet.js":programText,
  "reproduce.mjs":reproducerText
 };
 const packet={schema:"p196-source-packet-v1",status:"SOURCE_ONLY_AUTHOR_DATA_CHECKED_NATIVE_UNRUN",author:I.author,module,full_endpoint_count:1,argument_count:16,source:pin(s),audit:pin(a),parent_packet:I.parent.packet,parent_independent_review:pin(I.parent.independent_review.text),seventh_source:pin(I.seventh.content),existing_provider_admission:pin(ctx.root_admission.text),author_report:pin(files["AUTHOR_CHECKS.json"]),files:Object.entries(files).map(([path,content])=>({path,...pin(content),content})),native:0,provider_original_acquisitions:0,ref_actions:0};
 return {packet,packet_raw:JSON.stringify(packet,null,2)+"\n",files,report};
}