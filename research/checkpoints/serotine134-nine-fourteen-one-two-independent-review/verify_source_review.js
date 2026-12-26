function reviewObstruction(I,H) {
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const s=I.source.content,a=I.audit.content,API=JSON.parse(I.docs.api.content),IN=JSON.parse(I.docs.inputs.content),PROV=JSON.parse(I.docs.provenance.content),AUTH=JSON.parse(I.docs.author.content);
const module="P196.Actual196NongrowthAdjacency.NineFourteenOneTwoObstruction",short="actual196_row_cannot_have_nine_fourteen_one_two_prefix",fqn=module+"."+short;
ck("exact_source_pair_pin",eq(H(s),{bytes:25437,sha256:"cb7040aa63bcc18613584e646d40cdb1013a857fde796a250d78ce7c49ca4963",git_blob:"0644074367c3108e616c791771a1096c27e6fd61"}));
ck("exact_audit_pair_pin",eq(H(a),{bytes:756,sha256:"840b59a4ad6205c02c7770e76494c77b00842213c8f4cc0ba694cd439db2a5f5",git_blob:"6e602023f4c5f65f602dade2db12d456c6c423b0"}));
ck("author_inputs_source_audit_exact",IN.source===s&&IN.audit===a);
ck("source_foundation_only",eq([...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
ck("full_audit_only_target",eq([...a.matchAll(/^import (\S+)/gm)].map(x=>x[1]),[module]));
ck("one_public_theorem",eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[short]));
ck("one_full_example",([...a.matchAll(/^example(?=\s)/gm)]).length===1);
ck("source_namespace",s.includes("namespace "+module+"\n")&&s.trimEnd().endsWith("end "+module));
for(const [option,value] of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","100000"],["maxHeartbeats","4000000"]]){
 ck("source_option_"+option,s.includes("set_option "+option+" "+value));
 ck("audit_option_"+option,a.includes("set_option "+option+" "+value));
}
ck("no_holes_extra_axioms_or_native_decide",!/\b(?:sorry|admit|sorryAx|native_decide|run_tac)\b/.test(s+a)&&!/^\s*(?:axiom|opaque|unsafe)\b/m.test(s));
ck("no_linter_or_resource_guard_suppression",!s.includes("set_option linter")&&!s.includes("maxRecDepth 0")&&!s.includes("maxHeartbeats 0"));
const start=s.indexOf("theorem "+short)+"theorem ".length+short.length,end=s.indexOf(":= by",start),raw=s.slice(start,end);
const ast=a.indexOf("example")+"example".length,aend=a.indexOf(":=",ast),rawA=a.slice(ast,aend);
ck("raw_source_audit_types_exact",raw===rawA);
ck("complete_trimmed_public_audit_type",raw.trim()===rawA.trim()&&raw.trim()===API.full_types[fqn]&&H(raw.trim()).bytes===223);
ck("exact_ten_arguments",API.explicit_arguments===10&&API.full_type_utf8_bytes===223&&a.includes(fqn+" k W d hk hc hW h0 h1 h2 h3"));
ck("same_original196_canonical_witness",raw.includes("(hc : Canonical (orbit 196 k) d W)"));
ck("retained_time_and_width",raw.includes("(hk : 4 ≤ k)")&&raw.includes("(hW : 5 ≤ W)"));
ck("exact_four_column_premises",[9,14,1,2].every((v,i)=>raw.includes("(h"+i+" : columnSum d W "+i+" = "+v+")")));
ck("false_conclusion_only",raw.trim().endsWith(": False")&&!raw.includes("carry ")&&!raw.includes("nextColumns "));
ck("source_and_audit_exact_fqn_print",eq([...s.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),[fqn])&&eq([...a.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),[fqn]));
ck("source_command_inside_namespace",s.indexOf("#print axioms "+fqn)<s.lastIndexOf("end "+module));
ck("fifteen_reuse_records",IN.reused.length===15&&PROV.reused.length===15);
ck("accepted_template_full_source_identity",eq(H(I.base_accepted.content),{bytes:15191,sha256:"e8cdba7f046c0d4b112c6ddbf61d8beca212e2d48db3a874f7866b6c4338ba97",git_blob:"a33f8a31d8a43906b68d2fe3a213a124caa70f2d"}));
ck("corrected_source_only_template_full_identity",eq(H(I.base_corrected.content),{bytes:11761,sha256:"127ec6bbaed9974bce69b0cdd3e7fe060a4d31443750c898c9cf9b94d05c5c09",git_blob:"578b15fee08070ff374c42d960ede2d79c490262"}));
ck("reuse_origins_exact_eleven_and_four",PROV.reused.filter(x=>x.origin_commit==="beb570ebc571a7690e8fa7f423746e98ae8ec0aa").length===11&&PROV.reused.filter(x=>x.origin_commit==="ad037a96c75a22e0a2e5825a42232105405ce3e3").length===4);
const reuse=[];
for(const h of IN.reused){
 const p=PROV.reused.find(x=>x.name===h.name),base=p.origin_commit==="beb570ebc571a7690e8fa7f423746e98ae8ec0aa"?I.base_accepted:I.base_corrected;
 const pin=H(h.body);
 ck("reuse_"+h.name+"_origin_body",base.content.includes(h.body));
 ck("reuse_"+h.name+"_current_body",s.includes(h.body));
 ck("reuse_"+h.name+"_exact_pin",pin.bytes===p.bytes&&pin.sha256===p.sha256);
 reuse.push({name:h.name,origin_commit:p.origin_commit,...pin});
}
const block=(name)=>{const re=new RegExp("^private (?:theorem|def) "+name+"(?=[\\s(])","m"),m=s.match(re);if(!m)throw Error("Missing "+name);const start=m.index,next=s.slice(start+1).search(/^private (?:theorem|def) |^theorem /m);return s.slice(start,next<0?s.length:start+1+next).replace(/\n\/--[\s\S]*$/,"").trimEnd();};
const scalarShared=block("small_growing_output_impossible");
ck("shared_root_small_output_scalar_exact",I.returned_source.content.includes(scalarShared)&&I.root_scalar_source.includes(scalarShared));
for(const [name,statement] of [
 ["ng_1_0_1","x = 0 ∧ a = 0 ∧ b = 0"],["ng_0_0_2","x = 1 ∧ a = 0 ∧ b = 0"],
 ["ng_0_1_0","x = 10 ∧ a = 1 ∧ b = 0"],["ng_0_0_8","x = 4 ∧ a = 0 ∧ b = 0"],
 ["ng_0_0_10","x = 5 ∧ a = 0 ∧ b = 0"],["ng_0_0_0","x = 0 ∧ a = 0 ∧ b = 0"]]){
 ck("new_scalar_"+name+"_exact_conclusion",block(name).includes(statement));
 ck("new_scalar_"+name+"_uses_all_NgCell_equations",block(name).includes("rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩")&&block(name).includes("omega"));
}
ck("positive_ng_head_one",block("ng_head_one_impossible").includes("(hx : 0 < x)")&&block("ng_head_one_impossible").includes("NgCell x 0 0 1 a b"));
ck("general_growing_head_range",block("growing_head_small").includes("(hy0 : 1 ≤ y) (hy9 : y ≤ 9)")&&block("growing_head_small").includes("x = y+9 ∧ a = 1"));
ck("affine_carry_retains_required_bounds",block("affine_low_carry").includes("(hr0 : 1 ≤ r) (hr8 : r ≤ 8)")&&block("affine_low_carry").includes("(hb : b ≤ 1) (hc : c ≤ 1)")&&block("affine_low_carry").includes("(r+9*b+c)/10 = b"));
ck("zero_delayed_retains_strict_lower_residue",block("zero_delayed_emission_impossible").includes("(hr2 : 2 ≤ r) (hr8 : r ≤ 8)")&&block("zero_delayed_emission_impossible").includes("(h : (x+b)%10 + (r+9*b+c)%10 = 0)"));
for(const n of ["affine_low_carry","zero_delayed_emission_impossible","growing_eight_second","growing_four_second","growing_ten_after_six","growing_five_after_three"]){
 ck(n+"_explicit_bit_cases",block(n).includes("rcases h")&&block(n).includes("with rfl | rfl"));
}
const chains=[
 {name:"nongrowing_nine_fourteen_one_two",inputs:[[0,0,9],[0,1,14],[1,0,1],[0,0,2]],out:"p 0 = 4 ∧ p 1 = 17 ∧ p 2 = 0 ∧ p 3 = 1"},
 {name:"nongrowing_four_seventeen_zero_one",inputs:[[0,0,4],[0,0,17],[0,1,0],[1,0,1]],out:"p 0 = 2 ∧ p 1 = 8 ∧ p 2 = 10 ∧ p 3 = 0"},
 {name:"nongrowing_two_eight_ten_zero",inputs:[[0,0,2],[0,0,8],[0,0,10],[0,0,0]],out:"p 0 = 1 ∧ p 1 = 4 ∧ p 2 = 5 ∧ p 3 = 0"}
];
for(const c of chains){
 const b=block(c.name);
 ck(c.name+"_retains_admissible_width_clock",b.includes("(ha : Admissible L p) (hL : 4 ≤ L) (hng : carry p L = 0)"));
 ck(c.name+"_exact_prefix",b.includes(c.out));
 c.inputs.forEach(([lo,hi,y],i)=>ck(c.name+"_cell_"+i,b.includes("ng_cell p L "+i+" "+lo+" "+hi+" "+y+" ha")&&b.includes("(p "+i+") (carry p "+(i+1)+") (carry p (L-"+(i+1)+"))")));
 ck(c.name+"_same_pL_through_chain",(b.match(/ng_cell p L/g)||[]).length===4&&b.includes("exact ⟨hp0, hp1, hp2, hp3⟩"));
}
const g9=block("growing_nine_fourteen_one_impossible"),g2=block("growing_two_eight_ten_zero_impossible"),g1=block("growing_one_four_five_zero_impossible");
ck("growing9_force18_and_affine_second",g9.includes("(p 0) (carry p 1) (carry p (L-1)) 9")&&g9.includes("growing_fourteen_second")&&g9.includes("affine_low_carry 5"));
ck("growing9_exact_small_output_cut",g9.includes("(p 2) (carry p (L-1)) (carry p (L-2)) 1 hb hc (by decide) he2.symm"));
ck("growing2_exact_two_scalar_steps",g2.includes("growing_eight_second")&&g2.includes("growing_ten_after_six")&&g2.includes("affine_low_carry 6")&&g2.includes("affine_low_carry 4"));
ck("growing2_final_positive_delayed_four",g2.includes("(p 3) 4 (carry p (L-2)) (carry p (L-3))"));
ck("growing1_exact_two_scalar_steps",g1.includes("growing_four_second")&&g1.includes("growing_five_after_three")&&g1.includes("affine_low_carry 3")&&g1.includes("affine_low_carry 2"));
ck("growing1_final_positive_delayed_two",g1.includes("(p 3) 2 (carry p (L-2)) (carry p (L-3))"));
for(const [label,b] of [["growing2",g2],["growing1",g1]]){
 ck(label+"_actual_high_equations",b.includes("high_transition p L 1")&&b.includes("high_transition p L 2"));
 ck(label+"_actual_low_equations",b.includes("folded_carry_transition p L 1")&&b.includes("folded_carry_transition p L 2"));
 ck(label+"_actual_three_emissions",[1,2,3].every(i=>b.includes("growing_emission p L "+i+" ha")));
}
for(const [name,negative] of [["incoming_nine_fourteen_one_two","growing_nine_fourteen_one_impossible"],["incoming_four_seventeen_zero_one","growing_four_seventeen_impossible"],["incoming_two_eight_ten_zero","growing_two_eight_ten_zero_impossible"]]){
 const b=block(name);
 ck(name+"_clock_derived_not_assumed",b.includes("by_cases hng : carry p L = 0")&&b.includes("carry_bounded p L ha.2.2.1 L (Nat.le_refl L)")&&b.includes(negative+" p L ha hL hg"));
}
const no=block("no_image_one_four_five_zero");
ck("final_no_image_both_clocks",no.includes("by_cases hng : carry p L = 0")&&no.includes("ng_head_one_impossible")&&no.includes("growing_one_four_five_zero_impossible"));
ck("final_ng_uses_admissible_outer_positivity",no.includes("(carry p (L-1)) ha.2.1"));
const step=block("actual_step_back");
ck("canonical_step_selects_real_predecessor",step.includes("actual_predecessor k W d hk hc hW"));
ck("canonical_step_uses_same_full_column_equality",[0,1,2,3].every(i=>step.includes("((he "+i+" (by omega)).trans h"+i+")")));
ck("canonical_step_same_width_from_proved_ng",step.includes("have hwidth : L = W")&&step.includes("simpa only [nextWidth, if_pos hng] using hstep")&&step.includes("subst L"));
ck("canonical_step_returns_canonical_same_width",step.includes("Canonical (orbit 196 (k-1)) a W")&&step.includes("exact ⟨a, hprev, hp0, hp1, hp2, hp3⟩"));
const pub=s.slice(end+2,s.indexOf("\n#print axioms",end));
ck("three_exact_canonical_step_calls",(pub.match(/actual_step_back /g)||[]).length===3);
ck("first_step_full_actual_binding",pub.includes("actual_step_back k W d 9 14 1 2 4 17 0 1"));
ck("second_step_time_width_and_prefix",pub.includes("actual_step_back (k-1) W a 4 17 0 1 2 8 10 0"));
ck("third_step_time_width_and_prefix",pub.includes("actual_step_back (k-1-1) W b 2 8 10 0 1 4 5 0"));
ck("fourth_actual_predecessor_time",pub.includes("actual_predecessor (k-1-1-1) W c (by omega) hc3 hW"));
ck("all_three_prefixes_are_proved",pub.includes("incoming_nine_fourteen_one_two")&&pub.includes("incoming_four_seventeen_zero_one")&&pub.includes("incoming_two_eight_ten_zero"));
ck("fourth_witness_applies_final_no_image",pub.includes("exact no_image_one_four_five_zero (columnSum p L) L hp hL"));
ck("no_time_reset_or_unrelated_word",!pub.includes("orbit 196 0")&&!pub.includes("choose")&&!pub.includes("classical"));
ck("author_forty_checks_not_native",AUTH.checks_passed===40&&AUTH.checks_failed===0&&AUTH.native_compilation===false&&AUTH.official_replay===false&&AUTH.imported_audit===false);
ck("new_api_native_pending",API.native_compilation===false&&API.original196_status==="UNDECIDED");
ck("tactic_local_unused_linter_default_false",I.linter.content.includes("register_builtin_option linter.unusedVariables.analyzeTactics : Bool := {\n  defValue := false"));
return {schema:"p196-r134-nine-fourteen-one-two-source-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,module,endpoints:[fqn],full_public_types:{[fqn]:raw.trim()},full_expanded_types:{[fqn]:rawA.trim()},raw_public_types:{[fqn]:raw},raw_expanded_types:{[fqn]:rawA},type_pins:{[fqn]:{full:H(raw.trim()),raw_public:H(raw),raw_audit:H(rawA)}},argument_order:["k","W","d","hk","hc","hW","h0","h1","h2","h3"],reused_declarations:reuse,native_acceptance:false,author_scalar_checks_reexecuted:false};
}
return reviewObstruction(I,H);