function checkSourcePacket(I,H,P){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 const pin=(t,p)=>{const q=H(t);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob;};
 const balanced=t=>{const st=[],m={")":"(","]":"[","}":"{"};for(const c of t){if("([{".includes(c))st.push(c);else if(Object.hasOwn(m,c)&&st.pop()!==m[c])return false;}return st.length===0;};
 const S=I.source.content,A=I.audit.content,ds=P.declarations(S),pub=ds.filter(x=>!x.private),ex=P.auditExamples(A);
 add("source_full_pin",pin(S,I.source.pin));add("audit_full_pin",pin(A,I.audit.pin));
 add("paired_source_audit_origins",I.source.commit===I.audit.commit);
 add("foundation_only_import",eq([...S.matchAll(/^import (.*)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 add("audit_import_current_module",eq([...A.matchAll(/^import (.*)$/gm)].map(x=>x[1]),[I.module]));
 add("fourteen_declarations",ds.length===14);add("thirteen_private_donors",ds.filter(x=>x.private).length===13&&I.donors.length===13);
 add("one_public_endpoint",pub.length===1&&pub[0].name===I.endpoint);
 add("one_literal_imported_audit",ex.length===1);
 for(const d of ds)add("balanced_header_"+d.name,balanced(d.raw_type));
 add("balanced_literal_audit",balanced(ex[0].raw_type));
 add("complete_raw_type_identity",pub[0].raw_type===I.public_type&&pub[0].raw_type===ex[0].raw_type);
 add("complete_raw1321_trim1315",H(pub[0].raw_type).bytes===1321&&H(pub[0].raw_type.trim()).bytes===1315);
 add("eleven_exact_caller_names",eq(P.explicitArguments(pub[0].raw_type),["k","W","z","d","hk","hcanon","hW","hz","h0","h1","h2"]));
 add("caller_manifest_exact",eq(P.explicitArguments(pub[0].raw_type),I.expected_arguments));
 add("public_body_exact",pub[0].body===" by"+I.public_body);
 add("audit_direct_application_exact",ex[0].body.trim()==="by\n  exact "+I.module+"."+I.endpoint+" "+I.expected_arguments.join(" "));
 add("source_print_before_namespace_close",S.indexOf("#print axioms "+I.endpoint)<S.lastIndexOf("end "+I.module)&&S.includes("#print axioms "+I.endpoint));
 add("audit_full_axiom_print",A.includes("#print axioms "+I.module+"."+I.endpoint));
 add("strict_options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>S.includes("set_option "+x)));
 add("no_proof_placeholder",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S+A));
 add("complete_assembly",I.assembly.map(x=>x.text).join("")===S&&I.assembly.length===16);
 for(const x of I.assembly)add("assembly_segment_"+x.index,pin(x.text,x.pin));
 add("two_exact_accepted_source_origins",I.donor_sources.length===2);
 for(const src of I.donor_sources)add("donor_source_"+src.commit,pin(src.content,src.pin));
 for(const d of I.donors){
   const src=I.donor_sources.find(x=>x.commit===d.origin.commit&&x.path===d.origin.path);
   const old=src&&P.declarations(src.content).find(x=>x.name===d.name),now=ds.find(x=>x.name===d.name);
   const suffix=d.following_declaration_comment??"";
   add("exact_private_donor_"+d.name,!!old&&!!now&&old.private&&now.private&&old.whole===d.original_parser_slice&&old.whole===d.whole+suffix&&now.whole===d.whole&&pin(d.whole,d.pin)&&pin(src.content,d.origin.source_pin??d.origin)&&src.content.includes(d.whole));
 }
 const cut=I.donors.filter(x=>x.following_declaration_comment);
 add("only_following_documentation_excluded",cut.length===1&&cut[0].name==="growing_four_seventeen_impossible"&&/^\/--[\s\S]*-\/\s*$/.test(cut[0].following_declaration_comment));
 add("NgCell_definition_identical",I.donor_sources.every(src=>P.declarations(src.content).find(x=>x.name==="NgCell").whole===ds.find(x=>x.name==="NgCell").whole));
 for(const R of I.accepted_receipts){
   const j=JSON.parse(R.content),rows=R.record_field.split(".").reduce((x,k)=>x[k],j),r=rows.find(x=>x.module===R.module);
   add("saved_acceptance_pin_"+R.module,pin(R.content,R.pin));
   add("saved_exact_module_record_"+R.module,eq(r,R.record));
   add("accepted_full_source_digest_"+R.module,r.source_sha256===R.source.sha256&&r.source_bytes===R.source.bytes);
   add("accepted_status_"+R.module,r.status==="STANDALONE_ACCEPTED_MODULE");
   add("three_actual_PASS_stages_"+R.module,r.stage_receipts.length===3&&r.stage_receipts.every(x=>x.status==="PASS")&&["compile","replay","audit"].every(t=>r.stage_receipts.some(x=>x.name.endsWith("-"+t))));
   add("accepted_object_metadata_"+R.module,r.object.bytes>0&&/^[0-9a-f]{64}$/.test(r.object.sha256));
 }
 for(const it of I.inspected_public_interfaces){
   const src=I.donor_sources.find(x=>x.commit===it.commit),ps=P.declarations(src.content).filter(x=>!x.private);
   add("full_public_provider_inspection_"+it.module,it.declarations.length===ps.length&&it.declarations.every(x=>ps.some(y=>y.name===x.name&&y.raw_type===x.raw_type&&eq(P.explicitArguments(y.raw_type),x.arguments))));
   add("public_provider_proof_not_copied_"+it.module,ps.every(x=>!ds.some(y=>y.name===x.name)));
 }
 add("old_fourth_column_premise_explicit",I.inspected_public_interfaces[0].declarations.every(x=>/\(h3 :/.test(x.raw_type)));
 const T=pub[0].raw_type,B=pub[0].body;
 add("no_fourth_current_caller",!/\(h3 :/.test(T)&&!T.includes("columnSum d W 3"));
 for(const g of ["(hk : 0 < k)","(hcanon : Canonical (orbit 196 k) d W)","(hW : 4 ≤ W)","(hz : z ≤ 1)","(h0 : columnSum d W 0 = 4)","(h1 : columnSum d W 1 = 17)","(h2 : columnSum d W 2 = 4+5*z)"])add("caller_"+g,T.includes(g));
 add("width_four_symmetry",B.includes("columnSum_symmetric d W 1")&&B.includes("have hi : W-1-1 = 2")&&B.includes("rw [hi,h1,h2] at hs"));
 add("single_actual_predecessor",B.split("actual_predecessor k W d hk hcanon hW5").length===2);
 add("all_three_actual_emission_joins",["0","1","2"].every(i=>B.includes("(hcols "+i+" (by omega)).trans h"+i)));
 add("both_modes_considered",B.includes("by_cases hzero : carry (columnSum r L) L = 0")&&B.includes("have hg : carry (columnSum r L) L = 1"));
 add("accepted_growing_exclusion_direct",B.includes("growing_four_seventeen_impossible (columnSum r L) L ha hL hg ht0 ht1"));
 add("accepted_head_four_direct",B.includes(":= ng_0_0_4\n"));
 add("accepted_second_seventeen_direct",B.includes(":= ng_0_0_17\n"));
 add("third_cell_same_reflected_cut",B.includes("NgCell (columnSum r L 2) 0 1 (4+5*z)")&&B.includes("hng hl2 hh2 ht2"));
 add("both_target_bits_retained",B.includes("rcases hzCases with hz0 | hz1"));
 add("accepted_third_four_direct",B.includes(":= ng_0_1_4\n"));
 add("accepted_third_nine_direct",B.includes(":= ng_zero_one_nine\n"));
 add("source_bit_is_same_actual_low_cut",B.includes("let a : Nat := carry (columnSum r L) 3")&&B.includes("have ha1 : a ≤ 1 := carry_bounded (columnSum r L) L ha.2.2.1 3"));
 add("width_equation_from_nongrowth",B.includes("have hwidth : L = W")&&B.includes("simpa only [nextWidth,if_pos hng] using hstep"));
 add("new_proof_has_no_subst",!/\bsubst\b/.test(B));
 add("z0_width6_typed_contradiction",B.includes("have hnot6 : W ≠ 6")&&B.includes("have hbad : carry (columnSum r L) 3 = 0")&&B.includes("have hfalse : (0 : Nat) = 1 := hbad.symm.trans hl3"));
 add("z1_width5_typed_contradiction",B.includes("have hnot5 : W ≠ 5")&&B.includes("have hbad : carry (columnSum r L) 2 = 1")&&B.includes("have hfalse : (0 : Nat) = 1 := hl2.symm.trans hbad"));
 add("z1_width6_same_cut",B.includes("have hW6cut : W = 6 → a = 1")&&B.includes("have hsame : carry (columnSum r L) 3 = 1"));
 for(const x of ["Canonical (orbit 196 (k-1)) r W","Admissible W (columnSum r W)","carry (columnSum r W) W = 0","nextWidth (columnSum r W) W = W","nextColumns (columnSum r W) W i = columnSum d W i"])add("common_SAME_field_"+x,T.includes(x));
 for(const x of ["hprev","ha","hng","hstep","hcols"])add("common_width_transport_"+x,B.includes("simpa only [hwidth] using "+x));
 add("z0_profile_and_cuts_exact",T.includes("(z = 0 ∧ W ≠ 6 ∧")&&T.includes("= [2,8,12]")&&T.includes("= [0,0,0,1]")&&T.includes("= [0,0,1,0]"));
 add("z1_profile_and_cuts_exact",T.includes("(z = 1 ∧ 6 ≤ W ∧ ∃ a : Nat, a ≤ 1 ∧ (W = 6 → a = 1)")&&T.includes("= [2,8,9+5*a]")&&T.includes("= [0,0,0,a]")&&T.includes("= [0,0,1,1]"));
 for(const x of ["hprefix","hlow","hhigh"])add("both_branch_width_transports_"+x,B.split("simpa only [hwidth] using "+x).length===3);
 add("width_five_not_globally_excluded",T.includes("5 ≤ W ∧")&&!T.includes("W ≠ 5")&&!T.includes("(hW : 6 ≤ W)"));
 add("no_new_scalar_proof_or_census",I.new_scalar_proofs===0&&I.new_scalar_diagnostics===0);
 add("ownership_append_exact",I.ownership.comment_before+I.ownership.comment_append===I.ownership.comment_after&&I.ownership.exact===true);
 add("coverage_correction_retained",I.ownership.scope_correction.actual_finding.includes("fourth"));
 add("no_native_or_original_actions",Object.values(I.operation_counts).every(x=>x===0)&&I.native_acceptance===false&&I.lean_parse_verified===false);
 const failed=checks.filter(x=>x.status!=="PASS");
 return{schema:"p196-author-static-source-checks-v1",author:"R134 / verification_access",module:I.module,status:failed.length?"FAIL_SOURCE_STATIC":"PASS_SOURCE_STATIC_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,scope:"Pure UTF-8 identity, source assembly, literal accepted donor and saved receipt binding, complete API and explicit proof-structure checks. Not Lean parsing, kernel checking, a scalar census, native replay or imported native audit.",new_scalar_proofs:0,new_scalar_diagnostics:0,native_acceptance:false,lean_parse_verified:false,independent_source_review:null,operation_counts:I.operation_counts};
}
