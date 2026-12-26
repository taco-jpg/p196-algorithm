function reviewFourElevenThirteen(I,pin){
 const checks=[]; const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ok=(s,h)=>{const p=pin(s);return p.bytes===h.bytes&&p.sha256===h.sha256&&p.git_blob===(h.git_blob||h.git_blob_sha1)};
 const count=(s,t)=>s.split(t).length-1;
 const S=I.source.content,A=I.audit.content,mod="P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile",pub="actual196_four_eleven_thirteen_affine_incoming_profile",fqn=mod+"."+pub;
 const api=JSON.parse(I.docs["API_BINDINGS.json"].content),corr=JSON.parse(I.docs["CORRECTION.json"].content),old=JSON.parse(I.docs["LOCAL_SCALAR_RESULT.json"].content),fixed=JSON.parse(I.docs["CORRECTED_SCALAR_RESULT.json"].content),state=JSON.parse(I.docs["RESEARCH_STATE.json"].content);
 ck("source_exact_expected_pin",ok(S,I.expected_source)&&pin(S).git_blob===I.source.api_git_blob);
 ck("audit_exact_expected_pin",ok(A,I.expected_audit)&&pin(A).git_blob===I.audit.api_git_blob);
 ck("paired_origins",I.source.commit==="e8307bbfb616b5a11ccde0b36f8e729d27eb5b0d"&&I.audit.commit===I.source.commit);
 for(const [n,d]of Object.entries(I.docs))ck("document_"+n+"_pin",ok(d.content,d)&&pin(d.content).git_blob===d.api_git_blob);
 ck("foundation_only_import",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("audit_current_module_only",eq([...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod]));
 ck("one_public_endpoint",eq([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[pub]));
 const reused=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","ng_0_0_4","growing_head_four"];
 const newScalars=["ng_four_second","ng_four_third","ng_four_fourth","growing_four_second","growing_four_zero_third","growing_four_one_third","growing_four_zero_fourth","growing_four_one_fourth"];
 const inventory=[...S.matchAll(/^private (?:theorem|def) (\w+)/gm)].map(x=>x[1]);
 ck("exact_nineteen_private_declarations",eq(inventory,[...reused,...newScalars,"nongrowing_profile","growing_profile"]));
 const type=(text,marker)=>{const p=text.indexOf(marker)+marker.length;return text.slice(p,text.indexOf(":=",p))};
 const raw=type(S,"theorem "+pub),rawA=type(A,"example"),full=raw.trim();
 ck("whole_raw_source_audit_equal",raw===rawA);
 ck("whole_raw_type_2172_bytes",pin(raw).bytes===2172);
 ck("author_raw_2171_excludes_delimiter_space",raw.trimEnd()===api.raw_public_types[fqn]&&pin(raw.trimEnd()).bytes===2171);
 ck("author_audit_raw_same_convention",rawA.trimEnd()===api.raw_expanded_types[fqn]);
 ck("canonical_full_type_2166",pin(full).bytes===2166&&full===api.full_public_types[fqn]&&full===api.full_expanded_types[fqn]);
 ck("author_exact_type_map_inventory",eq(Object.keys(api.full_public_types),[fqn])&&eq(Object.keys(api.full_expanded_types),[fqn]));
 const binderText=raw.slice(0,raw.indexOf(" :\n    ∃"));
 const args=[...binderText.matchAll(/\(([\w ]+) : /g)].flatMap(m=>m[1].split(" "));
 const expectedArgs=["k","W","b","c","e","d","hk","hcanon","hW","hb","hc","he","h0","h1","h2","h3"];
 ck("sixteen_original_arguments",eq(args,expectedArgs)&&eq(api.original_arguments,[expectedArgs])&&eq(api.public_argument_counts,[16]));
 ck("audit_calls_all_sixteen_arguments",A.includes("exact "+fqn+" "+expectedArgs.join(" ")+"\n"));
 for(const [n,t]of [["source",S],["audit",A]]){
  const options=[...t.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);
  ck(n+"_exact_options",eq(options,n==="source"?["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]:["autoImplicit false","Elab.async false"]));
  ck(n+"_one_full_axiom_command",eq([...t.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[fqn]));
  const code=t.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck(n+"_no_holes_axioms_unsafe_execution",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|#(?:eval|reduce)|run_tac/.test(code));
  ck(n+"_no_linter_suppression",!/set_option\s+(?:linter|warningAsError)/.test(code));
 }
 ck("source_axiom_command_inside_namespace",S.indexOf("#print axioms "+fqn)<S.lastIndexOf("\nend "+mod)&&count(S,"\nnamespace "+mod+"\n")===1&&count(S,"\nend "+mod)===1);
 ck("audit_no_type_abbreviation",!/^(?:abbrev|def|theorem)\s/m.test(A));
 ck("canonical_current_same_row",full.includes("(hcanon : Canonical (orbit 196 k) d W)")&&full.includes("(hk : 0 < k)")&&full.includes("(hW : 5 ≤ W)"));
 ck("canonical_actual_previous_row",full.includes("Canonical (orbit 196 (k-1)) a L"));
 ck("actual_full_width_join",full.includes("nextWidth (columnSum a L) L = W")&&full.includes("∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i"));
 ck("predecessor_admissible_width_four",full.includes("Admissible L (columnSum a L) ∧ 4 ≤ L"));
 ck("bits_all_retained",["(hb : b ≤ 1)","(hc : c ≤ 1)","(he : e ≤ 1)"].every(x=>full.includes(x)));
 ck("exact_current_affine_prefix",["columnSum d W 0 = 4","columnSum d W 1 = 11+2*b","columnSum d W 2 = 5+5*b+3*c","columnSum d W 3 = 1+15*(1-c)+2*e"].every(x=>full.includes(x)));
 ck("nongrowing_width_and_clock",full.includes("carry (columnSum a L) L = 0 ∧ L = W"));
 ck("growing_width_clock_and_c_one",full.includes("carry (columnSum a L) L = 1 ∧ L+1 = W ∧ c = 1"));
 ck("nongrowing_all_affine_arms",full.includes("[2,5+b,12+3*b+(2-b)*c,e+(1-c)*(17-10*b)+10*b*c]"));
 ck("nongrowing_low_cut_array",full.includes("= [0,0,0,1,(1-b)*(1-c)+b*c]"));
 ck("nongrowing_reflected_array",full.includes("= [0,0,1,(1-b)*(1-c)+b*c,1-c]"));
 ck("growing_zero_four_actual_bits",full.includes("b = 0 ∧ ∃ z f g h : Nat")&&full.includes("z ≤ 1 ∧ f ≤ 1 ∧ g ≤ 1 ∧ h ≤ 1"));
 ck("growing_zero_prefix",full.includes("[13,7+9*z,1+9*f,2*e+9*g]"));
 ck("growing_zero_both_cut_arrays",full.includes("= [0,1,z,f,g]")&&full.includes("= [1,z,f,g,h]"));
 ck("growing_zero_correlation",full.includes("g ≤ e+f ∧")&&full.includes("(e = 0 → g = 1 → h = 1)"));
 ck("growing_one_e_one_prefix",full.includes("b = 1 ∧ e = 1 ∧")&&full.includes("[13,18,13,9]"));
 ck("growing_one_both_cut_arrays",full.includes("= [0,1,1,1,1]")&&full.includes("= [1,1,1,0,0]"));
 ck("false_f_le_z_absent_in_public_claim",!/\bf\s*≤\s*z\b/.test(full));
 ck("no_abstract_predecessor_assumption",!binderText.includes("Admissible")&&!binderText.includes("nextColumns")&&!binderText.includes("carry"));
 ck("accepted_donor_exact_pin",ok(I.donor.content,api.reused_donor)&&ok(I.donor.content,I.donor));
 const peer=JSON.parse(I.donor_peer.content);
 ck("genuine_donor_peer_pin",ok(I.donor_peer.content,I.donor_peer)&&I.donor_peer.git_blob==="6dbc4f802667e04facad5b25ff51ad95434356d5");
 ck("genuine_donor_peer_origin",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===I.donor.commit&&peer.source.commit===I.donor.commit&&peer.source.path===I.donor.path&&ok(I.donor.content,peer.source));
 ck("genuine_donor_peer_independence",peer.reviewer!==peer.source_author&&peer.checks_failed===0&&peer.blockers.length===0);
 const reuse=[];
 for(const n of reused){const body=api.reused_private_declarations[n];ck("reuse_"+n+"_source",typeof body==="string"&&count(S,body)===1);ck("reuse_"+n+"_accepted_donor",count(I.donor.content,body)===1);reuse.push({name:n,...pin(body),origin_commit:I.donor.commit,origin_path:I.donor.path});}
 ck("reused_inventory_exact",eq(Object.keys(api.reused_private_declarations),reused));
 ck("foundation_pin",ok(I.foundation.content,I.foundation)&&I.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 for(const [n,rows]of Object.entries(I.foundation_api_signatures)){ck("foundation_api_"+n,rows.length===1&&I.foundation.content.slice(rows[0].offset,rows[0].offset+rows[0].signature.length)===rows[0].signature&&S.includes(n));}
 ck("saved_partial_acceptance_pin",ok(I.saved_acceptance.content,I.saved_acceptance)&&I.saved_acceptance.api_git_blob===I.saved_acceptance.git_blob);
 const acc=JSON.parse(I.saved_acceptance.content),a=acc.accepted_modules.find(x=>x.module==="P196.Actual196NongrowthAdjacency.FourSeventeenFourIncomingProfile");
 ck("accepted_donor_actual_original_identity",eq(acc.identity,{head:"278e7b0c491c5588f554e228ecae85f02a860431",run_id:51922331709,job_id:160532309353,run_attempt:1}));
 ck("accepted_donor_source_alignment",a&&a.status==="STANDALONE_ACCEPTED_MODULE"&&a.source_bytes===I.donor.bytes&&a.source_sha256===I.donor.sha256);
 ck("accepted_donor_three_original_stages",a&&eq(a.stage_receipts.map(x=>[x.name,x.status]),[["02-compile","PASS"],["02-replay","PASS"],["02-audit","PASS"]]));
 ck("partial_result_not_full_cohort_success",acc.native_conclusion==="failure"&&acc.accepted_modules.length===2&&acc.failed_stages.length===1&&acc.no_successful_module_rerun===true);
 ck("mathematical_parent_exact_pin",ok(I.mathematical_parent.content,I.mathematical_parent)&&I.mathematical_parent.git_blob==="4cb33f99550693414012d9796d42dcc2e5500c0a");
 ck("mathematical_parent_emits_same_prefix",I.mathematical_parent.content.includes("[4,11+2*b,5+5*b+3*c,1+15*(1-c)+2*e]"));
 const decl=n=>{const re=new RegExp("^private (?:theorem|def) "+n+"\\b","m"),m=re.exec(S);if(!m)throw Error("missing "+n);const from=m.index,next=/^(?:private (?:theorem|def)|theorem|#print|end) /gm;next.lastIndex=from+m[0].length;const e=next.exec(S);return S.slice(from,e?e.index:S.length).trimEnd()};
 const bodies=Object.fromEntries(newScalars.map(n=>[n,decl(n)]));
 const expectedConclusions={
 ng_four_second:"x = 5+b ∧ a = 0 ∧ z = 1",
 ng_four_third:"x = 12+3*b+(2-b)*c ∧ a = 1 ∧ z = (1-b)*(1-c)+b*c",
 ng_four_fourth:"x = e+(1-c)*(17-10*b)+10*b*c ∧\n    a = (1-b)*(1-c)+b*c ∧ z = 1-c",
 growing_four_second:"b ≤ z ∧ x = 7+11*b+9*(1-b)*z ∧ (x+1)/10 = z",
 growing_four_zero_third:"c = 1 ∧ x = 1+9*f ∧ (x+z)/10 = f",
 growing_four_one_third:"x = 1+3*c+9*f ∧ (x+1)/10 = f",
 growing_four_zero_fourth:"x = 2*e+9*g ∧ (x+f)/10 = g ∧ g ≤ e+f ∧\n      (e = 0 → g = 1 → h = 1)",
 growing_four_one_fourth:"c = 1 ∧ e = 1 ∧ f = 1 ∧ g = 0 ∧ h = 0 ∧\n      x = 9 ∧ (x+f)/10 = 1"
 };
 for(const n of newScalars){const b=bodies[n];ck("scalar_"+n+"_exact_conclusion",b.includes(expectedConclusions[n]+" := by"));ck("scalar_"+n+"_kernel_tactics_only",b.includes("first | omega | decide")&&!/native_decide|run_tac|#eval/.test(b));}
 ck("corrected_third_exact_current_body",bodies.growing_four_zero_third===corr.source_after.trimEnd());
 ck("correction_only_removed_false_conjunct",corr.source_before.replace(" ∧ f ≤ z := by"," := by")===corr.source_after);
 ck("corrected_third_no_hidden_f_le_z",!/f\s*≤\s*z/.test(bodies.growing_four_zero_third));
 ck("old_scalar_counterexamples_preserved",old.status==="COUNTEREXAMPLE"&&old.total_assignments===2584&&old.failures.length===2&&old.rows.filter(r=>!r.counterexamples.length).length===7);
 ck("corrected_saved_result_not_accepted_proof",fixed.status==="ALL_BOUNDED_IMPLICATIONS_HOLD"&&fixed.tested===304&&fixed.matches.length===8&&fixed.failures.length===0&&fixed.native_acceptance===false);
 const counterexamples=[];
 for(const row of old.failures){const [x,z,f,g,c]=row.assignment;const premise=f===Math.floor((x+g)/10)&&(x+z)%10+(7+9*z+f)%10===5+3*c;const corrected=c===1&&x===1+9*f&&Math.floor((x+z)/10)===f;counterexamples.push({assignment:row.assignment,premise,corrected_conclusion:corrected,removed_conjunct:f<=z});}
 ck("two_known_counterexamples_directly_confirmed",counterexamples.length===2&&counterexamples.every(r=>r.premise&&r.corrected_conclusion&&!r.removed_conjunct));
 ck("saved_corrected_result_includes_both_lost_arms",counterexamples.every(r=>fixed.matches.some(a=>eq(a,r.assignment))));
 const ng=decl("nongrowing_profile"),gr=decl("growing_profile");
 ck("nongrowing_four_exact_cell_calls",[0,1,2,3].every(i=>ng.includes("ng_cell p L "+i+" "))&&newScalars.slice(0,3).every(n=>ng.includes(n)));
 ck("profiles_minimum_width_four",ng.includes("(hL : 4 ≤ L)")&&gr.includes("(hL : 4 ≤ L)"));
 ck("growth_actual_cut_lets",["let z : Nat := carry p (L-1)","let f : Nat := carry p (L-2)","let g : Nat := carry p (L-3)","let h : Nat := carry p (L-4)"].every(s=>gr.includes(s)));
 ck("growth_all_four_actual_bounds",["have hz : z ≤ 1","have hf : f ≤ 1","have hg : g ≤ 1","have hh : h ≤ 1"].every(s=>gr.includes(s)));
 ck("growth_all_three_backward_quotients",["have back1 : z = (p 1+f)/10","have back2 : f = (p 2+g)/10","have back3 : g = (p 3+h)/10"].every(s=>gr.includes(s)));
 ck("growth_both_bit_arms_present",gr.includes("have hbCases : b = 0 ∨ b = 1")&&gr.includes("rcases hbCases with hb0 | hb1"));
 ck("growth_zero_fourth_returns_both_correlations",gr.includes("obtain ⟨hp3,hq4,hge,hlast⟩")&&gr.includes("hz,hf,hg,hh,hge,hlast"));
 ck("growth_one_low_four_is_one",gr.includes("have hl4 : carry p 4 = 1")&&gr.includes("exact t.trans hq4"));
 ck("growth_one_reflected_three_is_zero",gr.includes("obtain ⟨hc1,he1,hf1,hg0,hh0,hp3,hq4⟩")&&gr.includes("simp only [hgrow,hz1,hf1,hg0,hh0]"));
 const proof=S.slice(S.indexOf(":= by",S.indexOf("theorem "+pub)),S.indexOf("#print axioms "+fqn));
 ck("public_wrapper_calls_exact_same_predecessor",proof.includes("actual_predecessor k W d hk hcanon hW"));
 ck("public_wrapper_transports_four_columns",[0,1,2,3].every(i=>proof.includes("(hcols "+i+" (by omega)).trans h"+i)));
 ck("public_wrapper_exhaustive_actual_carry",proof.includes("carry_bounded (columnSum a L) L ha.2.2.1 L")&&proof.includes("rcases hcases with hng | hg"));
 ck("public_wrapper_preserves_both_original_widths",proof.includes("simpa only [nextWidth,if_pos hng] using hstep")&&proof.includes("simpa only [nextWidth,if_neg hn] using hstep"));
 ck("author_research_state_native_pending",state.native==="UNATTEMPTED"&&state.source_only===true&&state.P196==="UNDECIDED");
 ck("source_no_occurrence_or_global_exclusion_claim",S.includes("No occurrence or whole-arm exclusion")&&full.includes("∃ a : Nat → Nat")&&!/\bFalse\b/.test(full));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-r95-four-eleven-thirteen-source-review-checks-v1",status:failed.length?"BLOCKED":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed,raw_type:raw,raw_audit_type:rawA,full_type:full,args,reuse,new_scalar_statements:expectedConclusions,known_counterexample_point_checks:counterexamples,old_scalar_census_executions:0,corrected_scalar_census_executions:0,new_Lean_invocations:0,original_endpoint_calls:0};
}
