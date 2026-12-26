function reviewSource(I,H,P){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 const pin=(t,p)=>{const q=H(t);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob;};
 const balanced=t=>{const st=[],m={")":"(","]":"[","}":"{"};for(const c of t){if("([{".includes(c))st.push(c);else if(Object.hasOwn(m,c)&&st.pop()!==m[c])return false;}return st.length===0;};
 const S=I.source.content,A=I.audit.content,ds=P.declarations(S),old=P.declarations(I.original.source),pub=ds.filter(d=>!d.private),ex=P.auditExamples(A);
 add("actual_source_pin",pin(S,I.source.pin)&&I.source.reported_git===I.source.pin.git_blob);
 add("actual_audit_pin",pin(A,I.audit.pin)&&I.audit.reported_git===I.audit.pin.git_blob);
 add("actual_paired_origins",I.source.commit===I.audit.commit&&I.source.commit===I.metadata.sha);
 add("R1_exact_parent",eq(I.metadata.parents,[I.original.commit]));
 add("original_source_pin",pin(I.original.source,I.original.source_pin));
 add("original_audit_pin",pin(I.original.audit,I.original.audit_pin));
 add("foundation_only_import",eq([...S.matchAll(/^import (.*)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 add("literal_audit_import",eq([...A.matchAll(/^import (.*)$/gm)].map(x=>x[1]),[I.module]));
 add("exact_current_namespace",S.includes("namespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
 add("thirteen_declarations",ds.length===13);add("twelve_private",ds.filter(d=>d.private).length===12);
 add("full1_public_endpoint",pub.length===1&&pub[0].name===I.endpoint);add("full1_audit",ex.length===1);
 for(const d of ds)add("balanced_header_"+d.name,balanced(d.raw_type));
 add("balanced_audit_header",balanced(ex[0].raw_type));
 add("raw_type_literal_identity",pub[0].raw_type===ex[0].raw_type&&pub[0].raw_type===I.public_type);
 add("raw952_trim946",H(pub[0].raw_type).bytes===952&&H(pub[0].raw_type.trim()).bytes===946);
 const args=["k","W","a","c","d","hk","hcanon","hW","hab","hcb","h0","h1","h2"];
 add("complete13_caller_order",eq(P.explicitArguments(pub[0].raw_type),args)&&eq(I.argument_order,args));
 add("exact_direct_audit_term",ex[0].body.trim()==="by\n  exact "+I.module+"."+I.endpoint+" "+args.join(" "));
 for(const x of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add("strict_option_"+x,S.includes(x));
 add("no_admitted_or_unsafe_proof",!/\b(sorry|admit|axiom|unsafe|native_decide|set_option linter)\b/.test(S.replace(/#print axioms[^\n]*/g,"")));
 add("source_axiom_print",S.includes("#print axioms "+I.endpoint));
 add("audit_axiom_print",A.includes("#print axioms "+I.module+"."+I.endpoint));
 const L=I.lint_delta;
 add("preventive_not_measured_lint",L.classification==="PREVENTIVE_STATIC_UNUSED_BINDER_QUALIFICATION_NOT_NATIVE_FAILURE");
 add("lint_unique_old_frame",I.original.source.split(L.before).length===2);
 add("lint_unique_new_frame",S.split(L.after).length===2);
 add("lint_complete_forward",I.original.source.replace(L.before,L.after)===S);
 add("lint_complete_inverse",S.replace(L.after,L.before)===I.original.source);
 add("lint_exact_one_byte",I.source.pin.bytes===I.original.source_pin.bytes+1);
 add("literal_audit_unchanged",A===I.original.audit);
 for(const d of old){
  const n=ds.find(x=>x.name===d.name);
  add("unchanged_body_"+d.name,!!n&&n.body===d.body);
  if(d.name!=="growing_two_eleven_thirteen_impossible")add("unchanged_declaration_"+d.name,!!n&&n.whole===d.whole);
 }
 add("public_proof_type_whole_unchanged",pub[0].whole===old.find(x=>!x.private).whole);
 add("private_unused_binder_explicit",ds.find(x=>x.name==="growing_two_eleven_thirteen_impossible").raw_type.includes("(_hab : a ≤ 1)"));
 add("ten_literal_accepted_donors",I.donors.length===10);
 for(const src of I.donor_sources){
  add("complete_donor_source_"+src.commit,pin(src.content,src.pin)&&src.reported_git===src.pin.git_blob);
  const a=I.donor_accepted.find(x=>x.source_commit===src.commit&&x.source_path===src.path)?.accepted;
  add("accepted_complete_source_"+src.commit,!!a&&a.source_sha256===src.pin.sha256&&a.source_bytes===src.pin.bytes);
  add("accepted_three_stages_"+src.commit,a?.stage_receipts.length===3&&a.stage_receipts.every(x=>x.status==="PASS"));
  add("actual_accepted_record_"+src.commit,JSON.parse(I.accepted_receipt.content).accepted.some(x=>eq(x,a)));
 }
 add("saved_original_receipt_pin",pin(I.accepted_receipt.content,I.accepted_receipt.pin)&&I.accepted_receipt.reported_git===I.accepted_receipt.pin.git_blob);
 add("saved_original_result531",JSON.parse(I.accepted_receipt.content).checks_passed===531&&JSON.parse(I.accepted_receipt.content).checks_failed===0);
 for(const d of I.donors){
  const src=I.donor_sources.find(x=>x.commit===d.commit&&x.path===d.path),origin=P.declarations(src.content).find(x=>x.name===d.name),now=ds.find(x=>x.name===d.name);
  add("donor_private_"+d.name,origin.private&&now.private);
  add("donor_complete_literal_"+d.name,now.whole===origin.whole&&now.whole===d.whole);
  add("donor_pin_"+d.name,pin(d.whole,d.pin));
 }
 const E=I.bound_delta,src=I.donor_sources.find(x=>x.commit===E.baseline.commit&&x.path===E.baseline.path),origin=P.declarations(src.content).find(x=>x.name==="ng_zero_one_small"),now=ds.find(x=>x.name===E.current.name);
 add("bound_extension_accepted_baseline",origin.whole===E.baseline.whole&&pin(origin.whole,E.baseline.pin));
 let forward=origin.whole;
 for(let i=0;i<E.patches.length;i++){const p=E.patches[i];add("bound_unique_before_"+i,forward.split(p.before).length===2);forward=forward.replace(p.before,p.after);}
 let inverse=now.whole;
 for(let i=E.patches.length-1;i>=0;i--){const p=E.patches[i];add("bound_unique_after_"+i,inverse.split(p.after).length===2);inverse=inverse.replace(p.after,p.before);}
 add("bound_two_frames_only",E.patches.length===2);
 add("bound_complete_forward",forward===now.whole&&now.whole===E.current.whole&&pin(now.whole,E.current.pin));
 add("bound_complete_inverse",inverse===origin.whole);
 add("bound8_explicit_new_obligation",now.raw_type.includes("u ≤ 8")&&E.new_mathematical_obligation===true&&E.native_proof_execution===false);
 add("bound_proof_body_literal_but_premise_new",now.body===origin.body&&now.raw_type!==origin.raw_type);
 const B=pub[0].body,T=pub[0].raw_type,G=ds.find(x=>x.name==="growing_two_eleven_thirteen_impossible").body;
 add("actual_positive_time_guard",T.includes("(hk : 0 < k)")&&T.includes("Canonical (orbit 196 k) d W"));
 add("width4_caller_no_silent_strengthening",T.includes("(hW : 4 ≤ W)")&&!T.includes("(hW : 5 ≤ W)"));
 add("both_input_bit_guards",T.includes("(hab : a ≤ 1)")&&T.includes("(hcb : c ≤ 1)"));
 add("width4_explicit_target_reflection",B.includes("columnSum_symmetric d W 1")&&B.includes("W-1-1 = 2")&&B.includes("rw [hi,h1,h2] at hs"));
 add("width5_before_predecessor_helper",B.indexOf("have hW5 : 5 ≤ W")<B.indexOf("actual_predecessor k W d hk hcanon hW5"));
 add("both_incoming_modes_considered",B.includes("by_cases hzero")&&B.includes("growing_two_eleven_thirteen_impossible"));
 add("growth_head2_accepted_application",G.includes("(growing_head p L 2 ha hg h0)")&&G.includes("change p 0 = 11 at hp0"));
 add("growth_reflected1_retained_as_bit",G.includes("have hh1bound := carry_bounded")&&G.includes("have hdelay : (11+carry p (L-1))%10 = 1+carry p (L-1)"));
 add("growth_second_bound_derives_a0",G.includes("have hfront := Nat.mod_lt")&&G.includes("have ha0 : a = 0 := by omega"));
 add("growth_reflected1_forced_from_second",G.includes("have hh1 : carry p (L-1) = 1 := by omega")&&G.includes("have hrem : (p 1+1)%10 = 9 := by omega"));
 add("growth_same_back_quotient",G.includes("high_transition p L 1")&&G.includes("carry p (L-1) = (p 1+carry p (L-2))/10"));
 add("growth_x8_wrap_excluded_to_x18",G.includes("have hp1bound := ha.2.2.1 1")&&G.includes("have hp1 : p 1 = 18 := by omega"));
 add("growth_third_delay8_contradiction",G.includes("growing_emission p L 2")&&G.includes("rw [h2,hp1,ha0] at he2")&&G.includes("have hdelay2 : 8 ≤ (18+carry p (L-2))%10"));
 add("NG_head_exact_generic_application",B.includes("L 0 0 0 2 ha")&&B.includes("change columnSum r L 0 = 1 at hp0"));
 add("NG_second_exact_generic_application",B.includes("(columnSum r L 1) (11+2*a)")&&B.includes("L 1 0 0 (11+2*a) ha"));
 add("NG_second_result_and_cut",B.includes("have hp1 : columnSum r L 1 = 5+a")&&B.includes("have hh2 : carry (columnSum r L) (L-2) = 1"));
 add("NG_third_bound8_guard",B.includes("have hsmall : 5*a+3*c ≤ 8")&&B.includes(":= ng_zero_one_up_to_eight"));
 add("NG_third_same_cuts",B.includes("L 2 0 1 (5*a+3*c) ha")&&B.includes("hng hl2 hh2 ht2"));
 add("parity_normalization_same_cut",B.includes("have hh3 : carry (columnSum r L) (L-3) = (a+c)%2"));
 add("W5_same_index2_and_zero",B.includes("have hsame : carry (columnSum r L) 2 = (a+c)%2")&&B.includes("have hparity : (a+c)%2 = 0 := hsame.symm.trans hl2"));
 add("W6_same_index3_and_one",B.includes("have hsame : carry (columnSum r L) 3 = (a+c)%2")&&B.includes("have hparity : (a+c)%2 = 1 := hsame.symm.trans hl3"));
 add("W5_both_equal_bit_arms_retained",T.includes("(W = 5 → a = c)")&&!T.includes("W ≠ 5"));
 add("W6_opposite_bit_arms_retained",T.includes("(W = 6 → a+c = 1)"));
 for(const x of ["Canonical (orbit 196 (k-1)) r W","Admissible W (columnSum r W)","carry (columnSum r W) W = 0","nextWidth (columnSum r W) W = W","nextColumns (columnSum r W) W i = columnSum d W i"])add("full_SAME_field_"+x,T.includes(x));
 add("full_three_column_output",T.includes("[1,5+a,10+(5*a+3*c)/2]"));
 add("full_low_cuts",T.includes("= [0,0,0,1]"));
 add("full_reflected_cuts",T.includes("= [0,0,1,(a+c)%2]"));
 for(const x of ["hprev","ha","hng","hstep","hcols","hprefix","hlow","hhigh"])add("complete_width_transport_"+x,B.includes("simpa only [hwidth] using "+x));
 add("no_extra_history_or_fourth_column",!T.includes("columnSum d W 3")&&args.length===13);
 add("no_public_width_substitution",!/\bsubst\b/.test(B));
 add("reviewer_not_current_source_author",I.participation.current_source_authorship===false&&I.participation.source_author==="Root");
 add("prior_outline_and_upstream_authorship_disclosed",I.participation.prior_outline_received===true&&I.participation.upstream_FiveTwoSix_author===true&&I.participation.independent_discovery===false);
 add("publication_assist_not_authorship",I.participation.failed_exact_publication_assist===true);
 add("initial_observer_order_correction_preserved",I.reviewer_observation_correction.source_or_audit_change===false&&I.reviewer_observation_correction.after.source_exact&&I.reviewer_observation_correction.after.audit_exact);
 add("no_native_original_census_or_proof_execution",Object.values(I.operation_counts).every(x=>x===0));
 const failures=checks.filter(x=>x.status!=="PASS");
 return {schema:"p196-independent-static-source-checks-v1",reviewer:"R134 / verification_access",module:I.module,status:failures.length?"FAIL_STATIC_SOURCE":"PASS_STATIC_SOURCE_NATIVE_PENDING",passed:checks.length-failures.length,failed:failures.length,checks,scope:"Actual immutable source/audit identity, complete original-to-R1 inverse, accepted donor-source and saved native receipt identity, full public API, new bound-extension scope, and SAME-history proof-structure checks. No Lean parsing, scalar census, proof execution or original/native/binary action.",native_acceptance:false,lean_parse_verified:false,operation_counts:I.operation_counts};
}

