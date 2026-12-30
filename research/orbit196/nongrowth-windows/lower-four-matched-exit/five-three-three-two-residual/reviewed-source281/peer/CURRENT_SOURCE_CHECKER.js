
const H=new Function(load("dPair_H"))();
const reader=load("cap_review278_full_types").doc.reader.text,R=new Function(reader+";return makeTypeReader;")()();
const S=load("cap_review281_source"),O=load("cap_review281_original_source"),A=load("cap_review281_audit"),P=load("cap_review278_source"),PA=load("cap_review278_audit");
const names=load("cap_review281_parsed").names;
const d={source:R.declaration(S.raw,names.source),audit:R.declaration(A.raw,names.audit),parent:R.declaration(P.raw,names.parent),parent_audit:R.declaration(PA.raw,names.parent_audit)};
const defs=JSON.parse(JSON.stringify(load("cap_review278_full_types").doc.definitions));defs.FiveThreeThreeTwoResidual=R.defFrom(S.raw,"FiveThreeThreeTwoResidual");
const norm=R.normalizer(defs),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const rows=[],check=(id,pass,evidence)=>rows.push({id,pass:!!pass,...(evidence===undefined?{}:{evidence})});
const inputs={
 source:S,original_source:O,audit:A,parent:P,parent_audit:PA,parent_peer:load("cap_review278_main"),retained_types:load("cap_review278_full_types"),
 headten:load("cap_review278_headten"),headten_admission:load("cap_review278_headten_admission"),
 smallness:load("cap_review278_smallness"),smallness_admission:load("cap_review278_smallness_admission"),
 phase:load("cap_review278_phase"),author_types:load("cap_review281_author_types"),
 author_main:load("cap_review281_author_main"),author_inputs:load("cap_review281_author_inputs"),
 reuse:load("cap_review281_reuse"),author_math:load("cap_review281_author_math"),
 author_history:load("cap_review281_author_history"),author_observer:load("cap_review281_author_observer"),
 author_comparisons:load("cap_review281_author_comparisons"),author_scalar:load("cap_review281_author_scalar"),author_checker:load("cap_review281_author_checker"),
 correction_delta:load("cap_review281_correction_delta")
};
for(const[name,x]of Object.entries(inputs))check("whole_"+name,same(H.fingerprint(x.raw),x.pin)&&x.whole_read===true,x.pin.git_blob_sha1);
const edit=load("cap_review281_correction_delta").doc.edits[0];
check("one_line_preimage_unique",O.raw.split(edit.before).length-1===1);
check("one_line_successor_unique",S.raw.split(edit.after).length-1===1);
check("one_line_whole_forward",O.raw.replace(edit.before,edit.after)===S.raw);
check("one_line_whole_inverse",S.raw.replace(edit.after,edit.before)===O.raw);
check("no_other_source_bytes_changed",O.raw.length-S.raw.length===33);
const declNames=[...O.raw.matchAll(/^(?:private )?(?:theorem|def)\s+(\w+)/gm)].map(x=>x[1]);
check("all37_headers_preserved",declNames.length===37&&declNames.every(n=>R.declaration(O.raw,n).header===R.declaration(S.raw,n).header));
check("other36_declaration_bodies_preserved",declNames.filter(n=>n!==names.source).every(n=>R.declaration(O.raw,n).body===R.declaration(S.raw,n).body));
check("full_audit_unchanged",A.pin.git_blob_sha1==="64f1e51d8216dbea3fee8ab552ad7b65c803546c");
check("source_single_parent_import",same(S.raw.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111FiveThreeThreeUpperTwelveContinuationCore"]));
check("audit_exact_target_import",same(A.raw.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111FiveThreeThreeTwoResidualCore"]));
check("source_single_public",(R.strip(S.raw).match(/^theorem /gm)||[]).length===1);
check("audit_single_literal",(R.strip(A.raw).match(/^theorem /gm)||[]).length===1);
check("private35",(S.raw.match(/^private theorem /gm)||[]).length===35);
check("full22_each",d.source.groups.length===22&&d.audit.groups.length===22&&d.parent.groups.length===22&&d.parent_audit.groups.length===22);
for(let i=0;i<22;i++){
 const x=d.source.groups[i],y=d.audit.groups[i],z=d.parent.groups[i],w=d.parent_audit.groups[i];
 check("input_"+i+"_names",x.name===y.name&&x.name===z.name&&x.name===w.name);
 check("input_"+i+"_same_parent",same(norm(x.ast),norm(z.ast)));
 check("input_"+i+"_full_literal",same(norm(x.ast),norm(y.ast)));
 check("input_"+i+"_parent_literal_retained",same(norm(y.ast),norm(w.ast)));
}
check("source_parent_result_first",d.source.resultAst[0]==="op"&&d.source.resultAst[1]==="∧"&&same(norm(d.source.resultAst[2]),norm(d.parent.resultAst)));
check("audit_parent_result_first",d.audit.resultAst[0]==="op"&&d.audit.resultAst[1]==="∧"&&same(norm(d.audit.resultAst[2]),norm(d.parent_audit.resultAst)));
check("whole_source_literal_result",same(norm(d.source.resultAst),norm(d.audit.resultAst)));
check("guard_author_text_matches_actual",same(norm(d.source.resultAst[3]),norm(R.parse(load("cap_review281_author_types").doc.guard))));
check("guard_expanded_text_matches_actual",same(norm(d.source.resultAst[3]),norm(R.parse(load("cap_review281_author_types").doc.expanded_guard))));
for(const name of Object.keys(defs))check("literal_no_unexpanded_"+name,!new RegExp("\\b"+name+"\\b").test(d.audit.result));
check("source_queries_exact",same(S.raw.split("\n").filter(x=>/^#(?:check|print)/.test(x)),["#check "+names.source,"#print axioms "+names.source]));
check("audit_queries_exact",same(A.raw.split("\n").filter(x=>/^#(?:check|print)/.test(x)),["#check "+names.audit,"#print axioms "+names.audit]));
check("audit_exact_direct_application",d.audit.body.replace(/\s+/g," ").trim()==="by exact P196.Research.OneEightLow111FiveThreeThreeTwoResidual."+names.source+" P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit");
check("same_parent_positional_call",d.source.body.includes("same_selected_five_three_three_upper_twelve_continuation\n    P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall atExit"));
check("whole_parent_constructed",d.source.body.includes("refine ⟨parent,?_⟩"));
check("eight_conclusion_guard_inputs",d.source.body.includes("intro pOne qEleven uNine qFifteen uFive qThree qThreeNext qTwo"));
check("no_public_omega",!/\bomega\b/.test(d.source.body));
check("no_untrusted_proof_escape",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(R.strip(S.raw)+"\n"+R.strip(A.raw)));
check("source_options_exact",same(S.raw.split("\n").filter(x=>x.startsWith("set_option ")),P.raw.split("\n").filter(x=>x.startsWith("set_option "))));
check("audit_options_exact",same(A.raw.split("\n").filter(x=>x.startsWith("set_option ")),PA.raw.split("\n").filter(x=>x.startsWith("set_option "))));
for(const name of load("cap_review281_reuse").doc.helpers){
 const x=R.declaration(S.raw,name),y=R.declaration(P.raw,name);
 check("zero_credit_copy_"+name,x.header===y.header&&x.body===y.body);
}
check("copies_zero_credit",load("cap_review281_reuse").doc.new_mathematical_credit===0);
check("normalization_fully_qualified",d.source.body.includes("NormalizationBridge.admissible_next Q L hQ")&&d.source.body.includes("NormalizationBridge.admissible_next B N hB"));
check("phase_exact3_calls",(d.source.body.match(/same_matched_ancestor_phase_step/g)||[]).length===3);
check("headten_exact_current_p_call",d.source.body.includes("P U W L p hP hU hLW hGrowP hPU hP0 pRoom lowerP"));
check("smallness_same_actual_B_m",d.source.body.includes("same_two_nongrowing_small_ports B N m hB mN hcB hcC\n    (hsmall m mN)"));
check("smallness_same_actual_C_p",d.source.body.includes("have bound := hsmall p pN"));
check("original_room_from_parent",d.source.body.includes("obtain ⟨_kRoom,mRoom,pRoom⟩ := room"));
check("further_room_internal",d.source.body.includes("room_after_nonhead P W p hP pRoom hP0\n        (four_nonhead (P p) (carry P (W-p)) matchedFour.1)"));
check("actual_delayed_growing_row",d.source.body.includes("exact row_grow Q L m hQ pL hcQ"));
check("q_after_one_definition",R.defFrom(S.raw,"FiveThreeThreeTwoResidual").raw.body.includes("carry Q (p+1)=1"));
check("q_after_one_proof",d.source.body.includes("have qAfter : carry Q (p+1)=1"));
check("no_witness_reselection",!/\b(?:Classical\.choose|let\s+finish|obtain\s+⟨finish)\b/.test(d.source.body));
check("parent_genuine_source_only",load("cap_review278_main").doc.status==="PASS_SOURCE_ONLY_NATIVE_REQUIRED");
check("headten13_exact_arity",load("cap_review281_supplier_HeadTen13").groups.length===13);
check("smallness8_exact_arity",load("cap_review281_supplier_Smallness8").groups.length===8);
check("phase11_exact_arity",load("cap_review281_supplier_Phase9").groups.length===11);
const failed=rows.filter(x=>!x.pass);
return{schema:"p196-source281-independent-current-comparisons-v1",status:failed.length?"CURRENT_FINDINGS":"CURRENT_COMPARISONS_PASS",
 source:S.pin,preimage:O.pin,audit:A.pin,parent:P.pin,full_parent_audit:PA.pin,total:rows.length,passed:rows.length-failed.length,failed,comparisons:rows,
 candidate_corrections:1,correction_scope:"One preactivation redundant-simpa expression;no281 native failure. Whole exactinverse bound.",
 old_author_or_supplier_suite_executions:0,native_executions:0,definitions:defs,names};

