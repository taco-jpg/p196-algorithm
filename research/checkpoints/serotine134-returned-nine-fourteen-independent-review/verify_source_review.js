function reviewSource(I,H){
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const normalizedPin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.git_blob_sha1});
const S=I.source.content,A=I.audit.content,API=JSON.parse(I.docs.api.content),D=JSON.parse(I.docs.assembly.content),P=JSON.parse(I.v139.content).returned_nine_fourteen_source_work;
const module="P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile",short="actual196_returned_nine_fourteen_incoming_profile",fqn=module+"."+short;
ck("paired_source_full_identity",same(H(S),{bytes:17437,sha256:"e58ce03fdf138956d33bbbb2b566eb2a5d787387949e7b0cc6f998d23ed8b62c",git_blob:"30b64da8f1180753b607ff2920bc2bdbafcec73e"}));
ck("paired_audit_full_identity",same(H(A),{bytes:2165,sha256:"a56d13b338fb4eac94863a54403a280cddd96e6fd2044ab0945212ade93b9a38",git_blob:"7333642f29b4d18e5ecf24a59df74dd86a4c2e44"}));
ck("root_checkpoint_full_identity",same(H(I.v139.content),normalizedPin(D.root_partial)));
ck("accepted_template_full_identity",same(H(I.base.content),normalizedPin(D.accepted_template)));
ck("saved_template_native_record_exact",same(D.accepted_template.acceptance_record.module,I.acceptance.root_original_transcript_review.accepted[1]));
ck("accepted_template_source_hash_cross_binding",D.accepted_template.acceptance_record.module.source_sha256===H(I.base.content).sha256);
ck("sole_foundation_import",same([...S.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
ck("audit_import_current_module",same([...A.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),[module]));
ck("exact_source_namespace",S.includes("namespace "+module+"\n")&&S.trimEnd().endsWith("end "+module));
for(const [option,value] of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","100000"],["maxHeartbeats","4000000"]]){
 ck("source_option_"+option,S.includes("set_option "+option+" "+value));
 ck("audit_option_"+option,A.includes("set_option "+option+" "+value));
}
ck("no_holes_or_unsafe_axioms",!/^\s*(?:axiom|opaque|unsafe|noncomputable\s+axiom)\b/m.test(S)&&!/\b(?:sorry|admit|native_decide|run_tac|sorryAx)\b/.test(S));
ck("no_new_import_or_linter_disable",!S.includes("set_option linter")&&!S.includes("maxRecDepth 0")&&!S.includes("maxHeartbeats 0"));
ck("one_public_theorem",same([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[short]));
ck("one_expanded_audit",([...A.matchAll(/^example(?=\s)/gm)]).length===1);
const begin=S.indexOf("theorem "+short)+"theorem ".length+short.length;
const stop=S.indexOf(":= by",begin),raw=S.slice(begin,stop);
const ab=A.indexOf("example")+"example".length,ae=A.indexOf(":=",ab),rawA=A.slice(ab,ae);
ck("public_type_full_not_truncated",stop>begin&&raw.includes("∃ a : Nat → Nat, ∃ L : Nat,")&&raw.trimEnd().endsWith("= [1, b, c, e, f]))"));
ck("full_type_byte_count",H(raw.trim()).bytes===1618);
ck("full_source_audit_exact_after_trim",raw.trim()===rawA.trim());
ck("raw_type_maps_authentic",API.raw_public_types[fqn]+" "===raw&&" "+API.raw_expanded_types[fqn]+" "===rawA);
ck("complete_public_map_exact",API.full_public_types[fqn]===raw.trim());
ck("complete_audit_map_exact",API.full_expanded_types[fqn]===rawA.trim());
ck("one_fqn_in_api",same(API.endpoints,[fqn])&&same(Object.keys(API.full_public_types),[fqn]));
const argumentsExpected=["k","W","v","w","d","hk","hc","hW","hv","hw","h0","h1","h2","h3"];
ck("exact_fourteen_argument_order",same(API.argument_order,argumentsExpected));
ck("full_audit_application",A.includes(fqn+" "+argumentsExpected.join(" "))&&API.audit_application===fqn+" "+argumentsExpected.join(" "));
ck("positive_actual_time",raw.includes("(hk : 0 < k)")&&raw.includes("Canonical (orbit 196 k) d W"));
ck("explicit_width_and_independent_bits",raw.includes("(hW : 5 ≤ W)")&&raw.includes("(hv : v ≤ 1) (hw : w ≤ 1)")&&!raw.slice(0,raw.indexOf(" :\n")).includes("w ≤ v"));
ck("original_returned_prefix",raw.includes("(h2 : columnSum d W 2 = 1+9*v)")&&raw.includes("(h3 : columnSum d W 3 = 2+9*w)"));
ck("same_canonical_previous_time",raw.includes("Canonical (orbit 196 (k-1)) a L"));
ck("same_admissibility_width_and_next_width",raw.includes("Admissible L (columnSum a L) ∧ 4 ≤ L")&&raw.includes("nextWidth (columnSum a L) L = W"));
ck("full_in_range_column_equality",raw.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i)"));
ck("ng_exact_prefix",raw.includes("= [4, 17, 4*v, 1+10*v+4*w]"));
ck("ng_exact_low_array",raw.includes("= [0, 0, 1, 0, v]"));
ck("ng_exact_high_array",raw.includes("= [0, 1, 0, v, w]"));
ck("ng_same_width",raw.includes("carry (columnSum a L) L = 0 ∧ L = W"));
ck("g_forces_both_returned_bits",raw.includes("carry (columnSum a L) L = 1 ∧ L+1 = W ∧ v = 1 ∧ w = 1"));
ck("g_exact_prefix",raw.includes("= [18, 5+9*b, 5+9*c, 6+9*e]"));
ck("g_exact_low_array",raw.includes("= [0, 1, b, c, e]"));
ck("g_exact_high_array",raw.includes("= [1, b, c, e, f]"));
ck("g_all_four_bits_bounded",raw.includes("∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1"));
ck("source_print_full_fqn",same([...S.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),[fqn]));
ck("audit_print_full_fqn",same([...A.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),[fqn]));
ck("source_print_inside_namespace",S.indexOf("#print axioms "+fqn)<S.indexOf("\nend "+module));
ck("fourteen_root_helpers",P.reused_helpers.length===14&&D.fourteen_reused_helpers.length===14);
for(const helper of P.reused_helpers){
 const e=D.complete_source_assembly.find(x=>x.name===helper.name);
 ck("helper_"+helper.name+"_root_exact",!!e&&e.text===helper.body);
 ck("helper_"+helper.name+"_accepted_template_exact",I.base.content.includes(helper.body));
 ck("helper_"+helper.name+"_current_source_exact",S.includes(helper.body));
}
const scalarBlock=D.complete_source_assembly.find(x=>x.name==="five_root_scalar_proofs").text;
ck("five_scalar_proofs_root_exact",scalarBlock===P.new_scalar_source&&S.includes(scalarBlock));
ck("five_scalar_proof_names",same([...scalarBlock.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["ng_returned_third","ng_returned_fourth","small_growing_output_impossible","growing_eleven_fourth","six_nine_low_carry"]));
let cumulative=0;
for(const part of D.complete_source_assembly){
 const pin=H(part.text);
 ck("assembly_"+part.ordinal+"_"+part.name,pin.bytes===part.utf8_end-part.utf8_start&&part.utf8_start===cumulative&&same(pin,normalizedPin(part.pin)));
 cumulative+=pin.bytes;
}
ck("full_source_assembly_forward",D.complete_source_assembly.map(x=>x.text).join("")===S&&cumulative===H(S).bytes);
ck("saved_partial_inverse",same(D.complete_source_assembly.filter(x=>P.reused_helpers.some(h=>h.name===x.name)).map(x=>({name:x.name,body:x.text})),P.reused_helpers)&&scalarBlock===P.new_scalar_source);
const ng=D.complete_source_assembly.find(x=>x.name==="nongrowing_profile").text,g=D.complete_source_assembly.find(x=>x.name==="growing_profile").text,actual=D.complete_source_assembly.find(x=>x.name===short).text;
ck("ng_four_same_index_cells",["ng_cell p L 0 0 0 9","ng_cell p L 1 0 1 14","ng_cell p L 2 1 0 (1+9*v)","ng_cell p L 3 0 v (2+9*w)"].every(x=>ng.includes(x)));
ck("ng_scalar_carry_arguments_exact",ng.includes("(p 2) (carry p 3) (carry p (L-3)) v hv")&&ng.includes("(p 3) (carry p 4) (carry p (L-4)) v w hv hw"));
ck("g_reflected_bounds_use_actual_carries",[1,2,3,4].every(j=>g.includes("carry_bounded p L ha.2.2.1 (L-"+j+") (Nat.sub_le L "+j+")")));
ck("g_emissions_exact_indices",[1,2,3].every(j=>g.includes("growing_emission p L "+j+" ha")));
ck("g_small_outputs_excluded_separately",g.includes("have hv1 : v = 1")&&g.includes("have hw1 : w = 1")&&(g.match(/small_growing_output_impossible/g)||[]).length===2);
ck("g_actual_high_transitions",g.includes("high_transition p L 1")&&g.includes("high_transition p L 2")&&g.includes("high_transition p L 3"));
ck("g_low_carry_transport",g.includes("five_nine_low_carry (carry p (L-1)) 1")&&g.includes("five_nine_low_carry (carry p (L-2)) (carry p (L-1))")&&g.includes("six_nine_low_carry (carry p (L-3)) (carry p (L-2))"));
ck("g_existentials_are_same_actual_cuts",g.includes("carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)"));
ck("one_actual_predecessor_selection",(actual.match(/actual_predecessor k W d hk hc hW/g)||[]).length===1);
ck("all_four_target_coefficients_transport",[0,1,2,3].every(j=>actual.includes("(he "+j+" (by omega)).trans h"+j)));
ck("actual_carry_clock_partition",actual.includes("by_cases hng : carry (columnSum a L) L = 0")&&actual.includes("carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)"));
ck("clock_widths_from_same_step",actual.includes("simpa only [nextWidth, if_pos hng] using hstep")&&actual.includes("simpa only [nextWidth, if_neg hng] using hstep"));
ck("actual_wrapper_retains_all_witnesses",actual.includes("refine ⟨a, L, hprev, ha, hL, hstep, he, ?_⟩"));
ck("no_new_stronger_time_or_correlation",!raw.includes("4 ≤ k")&&!raw.includes("w ≤ v")&&!raw.includes("v ≤ w"));
const author=JSON.parse(I.docs.author.content);
ck("author_diagnostics_labeled_separately",author.scalar_diagnostics.status==="FINITE_DIAGNOSTICS_PASS_NOT_NATIVE_ACCEPTANCE"&&author.scalar_diagnostics.assignment_count===732&&author.source_compilations===0);
ck("no_native_claim_in_api",API.native_acceptance===false);
return {schema:"p196-r134-returned-nine-fourteen-source-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,
 module,endpoints:[fqn],raw_public_types:{[fqn]:raw},raw_expanded_types:{[fqn]:rawA},full_public_types:{[fqn]:raw.trim()},full_expanded_types:{[fqn]:rawA.trim()},
 type_pins:{[fqn]:{full:H(raw.trim()),raw_public:H(raw),raw_audit:H(rawA)}},argument_order:argumentsExpected,
 source_axiom_commands:[fqn],audit_axiom_commands:[fqn],raw_source_audit_types_equal:raw===rawA,full_expanded_audit_matches_public_type_byte_for_byte:raw.trim()===rawA.trim(),
 helper_reuse_count:14,root_scalar_count:5,author_diagnostics_reexecuted:false};
}
return reviewSource(I,H);