
function verify(input,H){
 const s=input.source,a=input.audit,api=input.api,reuse=input.reuse,checks=[];
 const check=(name,ok)=>checks.push({name,pass:!!ok});
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const pinOK=(text,p)=>{const got=H.pin(text);return got.bytes===p.bytes&&got.sha256===p.sha256&&got.git_blob_sha1===(p.git_blob_sha1||p.git_blob);};
 const module="P196.Actual196NongrowthAdjacency.FourNineFourteenAffineIncomingProfile",name="actual196_four_nine_fourteen_affine_incoming_profile",fqn=module+"."+name,pair="a17ea66809b73139a52e3fedfd2926dd82545426";
 function decl(source,n){const m=new RegExp("^private (?:def|theorem|lemma) "+n+"\\b","m").exec(source);if(!m)return null;const tail=/^(?:private )?(?:def|theorem|lemma|example)\b|^#print|^end /gm;tail.lastIndex=m.index+m[0].length;const next=tail.exec(source);return source.slice(m.index,next?next.index:source.length).trimEnd();}
 check("source.complete_pin",pinOK(s,input.sourcePin));
 check("audit.complete_pin",pinOK(a,input.auditPin));
 check("source.single_Foundation_import",eq(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 check("audit.single_target_import",eq(a.match(/^import .+$/gm),["import "+module]));
 check("single_namespace",s.match(/^namespace /gm).length===1&&s.includes("namespace "+module+"\n")&&s.endsWith("end "+module+"\n"));
 check("single_public_endpoint",eq([...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[name]));
 check("sixteen_private_declarations",[...s.matchAll(/^private (?:def|theorem) (\w+)/gm)].length===16);
 for(const op of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("option."+op,s.includes("set_option "+op+"\n"));
 check("no_placeholders_or_new_axioms",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s));
 check("no_unsupported_tactic_added",!/\bby_contra\b|\bcongrArg2\b/.test(s));
 check("failed_outer_bound_helper_absent",!s.includes("private theorem growing_outer_at_most_ten"));
 const start=s.indexOf("theorem "+name)+("theorem "+name).length,end=s.indexOf(":=",start),raw=s.slice(start,end),trim=raw.trim();
 const astart=a.indexOf("example")+"example".length,aend=a.indexOf(":=",astart),araw=a.slice(astart,aend);
 check("complete_trim_type_equality",trim===araw.trim());
 check("source_full_type_map",api.full_public_types[fqn]===trim);
 check("audit_full_type_map",api.full_expanded_types[fqn]===araw.trim());
 check("literal_source_raw_map",api.raw_public_types[fqn]===raw);
 check("literal_audit_raw_map",api.raw_expanded_types[fqn]===araw);
 check("raw_layout_truthful",raw!==araw&&api.raw_source_audit_equal===false);
 check("strict_trim_flag",api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("full_type_pin",pinOK(trim,api.type_pins[fqn].trimmed));
 check("raw_type_pins",pinOK(raw,api.type_pins[fqn].source_raw)&&pinOK(araw,api.type_pins[fqn].audit_raw));
 const callers=["k","W","b","f","v","d","hk","hcanon","hW","hb","hf","hv","h0","h1","h2"];
 check("fifteen_callers",api.caller_arities[fqn]===15&&eq(api.argument_order[fqn],callers));
 const auditCall=a.slice(aend).match(/^:= by\n  exact ([^\n]+)/);
 check("complete_audit_application",!!auditCall&&auditCall[1]===fqn+" "+callers.join(" "));
 check("one_full_example",a.match(/^example\b/gm).length===1);
 check("source_FQN_print",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[fqn]));
 check("audit_FQN_print",eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[fqn]));
 check("source_print_inside_namespace",s.indexOf("#print axioms "+fqn)>end&&s.indexOf("#print axioms "+fqn)<s.indexOf("\nend "+module));
 for(const [role,p]of [["source",api.source],["audit",api.audit]])check("current_pair."+role,p.commit===pair&&pinOK(role==="source"?s:a,p)&&p.path===input[role+"Pin"].path);
 check("api_module_and_order",api.module===module&&eq(api.endpoints,[fqn]));
 check("source_only_status",api.native_acceptance===false&&api.native_actions===0&&api.genuine_source_review===null);
 check("all_ten_donors_listed",reuse.helpers.length===10);
 for(const h of reuse.helpers){
  const body=decl(s,h.name),accepted=h.origin===reuse.accepted_structural_origin.commit;
  const primary=accepted?input.donors.accepted_donor.text:input.donors.pending_head_donor.text;
  check("donor."+h.name+".exact_current",body===h.exact_declaration&&pinOK(body,h.declaration_pin));
  check("donor."+h.name+".exact_original",body===decl(primary,h.name));
  if(accepted)check("donor."+h.name+".exact_bridge",body===decl(input.donors.bridge_donor.text,h.name));
 }
 check("eight_accepted_two_pending_partition",reuse.helpers.filter(h=>h.status==="ACCEPTED_DECLARATION_TEXT_REUSE").length===8&&reuse.helpers.filter(h=>h.status==="SOURCE_ONLY_NATIVE_PENDING_TEXT_REUSE").length===2);
 for(const [key,pin]of [["accepted_donor",reuse.accepted_structural_origin],["bridge_donor",reuse.bridge_origin],["pending_head_donor",reuse.pending_head_origin]])check("whole_donor."+key,pinOK(input.donors[key].text,pin));
 for(let i=0;i<2;i++){
  const d=input.donors["donor_review_"+i],p=JSON.parse(d.text);
  check("genuine_prior_peer."+i,pinOK(d.text,reuse.genuine_donor_source_reviews[i])&&p.schema==="p196-independent-source-api-review-v1"&&p.status==="SOURCE_API_PASS_NATIVE_PENDING"&&p.checks_failed===0&&p.blockers.length===0);
 }
 check("Foundation.identity",pinOK(input.foundation,reuse.accepted_foundation));
 const required=["folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","carry_bounded","value_injective","representation_next","decimalLength_of_canonical","columnSum_symmetric"];
 for(const n of required)check("Foundation.declaration."+n,new RegExp("\\b(?:theorem|def) "+n+"\\b").test(input.foundation));
 const scalarNames=["nongrowing_affine_second","nongrowing_affine_third","growing_affine_second","growing_affine_third"];
 check("four_new_scalar_names",eq(reuse.new_private_scalar_lemmas,scalarNames));
 for(const n of scalarNames){
  const body=decl(s,n);
  check("scalar."+n+".explicit_conjunction",body.includes("refine ⟨?_, ?_")&&body.indexOf("refine ⟨")<body.indexOf("simp only"));
  check("scalar."+n+".closed_bit_splits_and_atomic_omega",body.includes("rcases")&&body.includes("with rfl | rfl")&&body.includes("<;> omega"));
 }
 check("new_scalar_exact_case_variables",decl(s,"nongrowing_affine_second").includes("hbCases")&&["hbCases","hfCases","hvCases"].every(x=>decl(s,"nongrowing_affine_third").includes(x))&&["hbCases","heCases"].every(x=>decl(s,"growing_affine_second").includes(x))&&["heCases","hhCases","hfCases","hvCases"].every(x=>decl(s,"growing_affine_third").includes(x)));
 const ng=decl(s,"nongrowing_profile"),g=decl(s,"growing_profile");
 check("NG_same_actual_cell_chain",ng.includes("hng hl0 hh0 h0")&&ng.includes("hng hl1 hh1 h1")&&ng.includes("hng hl2 hh2 h2"));
 check("NG_exact_three_column_profile",ng.includes("[2,4+3*b,5+10*(1-b)+v]")&&ng.includes("[0,0,0,1-b]")&&ng.includes("[0,0,1-b,(1-b)*f*v]"));
 check("G_same_high_transition_calls",g.includes("(high_transition p L 1 ha (by omega)) he1.symm")&&g.includes("(high_transition p L 2 ha (by omega)) he2.symm"));
 check("G_actual_low2_transport",g.includes("have hl2 : carry p 2 = carry p (L-1)")&&g.includes("rw [hl1] at ht")&&g.includes("exact ht.trans hdiv1"));
 check("G_actual_low3_transport",g.includes("have hl3 : carry p 3 = carry p (L-2)")&&g.includes("rw [hl2] at ht")&&g.includes("exact ht.trans hdiv2"));
 check("G_witnesses_are_actual_carries",g.includes("exact ⟨hbzero,carry p (L-1),carry p (L-2),carry p (L-3),"));
 check("G_same_b_zero_rewrite",g.includes("simpa only [hbzero,Nat.sub_zero,Nat.one_mul] using h2"));
 const publicProof=s.slice(end,s.indexOf("#print axioms",end));
 check("W4_reflection_internal",publicProof.includes("by_cases hfour : W = 4")&&publicProof.includes("columnSum_symmetric d W 1")&&publicProof.includes("rw [hi,h1,h2] at hs"));
 check("W4_both_bit_cases",publicProof.includes("have hbCases : b = 0 ∨ b = 1")&&publicProof.includes("rcases hbCases with rfl | rfl"));
 check("actual_single_predecessor_call",(publicProof.match(/actual_predecessor k W d/g)||[]).length===1&&publicProof.includes("actual_predecessor k W d hk hcanon hW5"));
 check("complete_join_before_clock_split",publicProof.indexOf("refine ⟨a,L,hprev,ha,hL,hwidth,hcols,?_⟩")<publicProof.indexOf("by_cases hng"));
 check("same_target_column_transports",[0,1,2].every(i=>publicProof.includes("(hcols "+i+" (by omega)).trans h"+i)));
 check("both_actual_clock_branches",publicProof.includes("exact Or.inl ⟨hng,hLN,")&&publicProof.includes("exact Or.inr ⟨hg,hLG,"));
 check("width_relations_derived_from_actual_nextWidth",publicProof.includes("[nextWidth,if_pos hng] using hwidth")&&publicProof.includes("[nextWidth,hg,Nat.one_ne_zero,if_false] using hwidth"));
 check("public_canonical_time",trim.includes("Canonical (orbit 196 (k-1)) a L"));
 check("public_whole_column_join",trim.includes("∀ i : Nat, i < W →")&&trim.includes("nextColumns (columnSum a L) L i = columnSum d W i"));
 check("public_preserves_caller_bits",["(hb : b ≤ 1)","(hf : f ≤ 1)","(hv : v ≤ 1)"].every(x=>trim.includes(x)));
 check("public_no_extra_bit_order",!/\b(?:e ≤ h|h ≤ e|f ≤ v|v ≤ f)\b/.test(trim));
 check("public_NG_cuts",trim.includes("[0,0,0,1-b]")&&trim.includes("[0,0,1-b,(1-b)*f*v]"));
 check("public_G_cuts",trim.includes("[0,1,e,h]")&&trim.includes("[1,e,h,r]"));
 check("public_G_selects_only_b_zero",trim.includes("L+1 = W ∧ b = 0"));
 check("source_no_occurrence_or_exclusion_claim",!trim.endsWith("False")&&!trim.includes("∃ k")&&trim.includes("(hk : 0 < k)"));
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-r126-four-nine-fourteen-independent-static-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,
 source_raw_type:raw,audit_raw_type:araw,full_type:trim,raw_type_equal:raw===araw,trim_type_equal:trim===araw.trim(),argument_order:callers,
 new_scalar_census_runs:0,old_census_reruns:0,native_calls:0,original_endpoint_requests:0};
}
return verify;
