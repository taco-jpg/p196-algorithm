function checkFourSeventeenEightPacket(input, hash, parser) {
 const checks=[], C=(id,ok)=>checks.push({id,passed:!!ok}), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const balanced=t=>{const st=[],op="([{",cl=")]}";for(const ch of t){if(op.includes(ch))st.push(ch);else if(cl.includes(ch)&&st.pop()!==op[cl.indexOf(ch)])return false;}return st.length===0;};
 const source=input.source.content,audit=input.audit.content,ds=parser.declarations(source),es=parser.auditExamples(audit);
 const publicDs=ds.filter(d=>!d.private),pub=publicDs.find(d=>d.name===input.endpoint),fqn=input.module+"."+input.endpoint;
 C("source_pin",eq(hash(source),input.source.pin));C("audit_pin",eq(hash(audit),input.audit.pin));
 C("paired_origins",input.source.commit===input.audit.commit&&/^[0-9a-f]{40}$/.test(input.source.commit));
 C("foundation_only",eq([...source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 C("audit_import",eq([...audit.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),[input.module]));
 C("source_namespace",source.includes("namespace "+input.module+"\n")&&source.endsWith("end "+input.module+"\n"));
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false"])C("strict_"+opt,source.includes(opt)&&audit.includes(opt));
 C("decl_count14",ds.length===14);C("private_count13",ds.filter(d=>d.private).length===13);C("one_public",publicDs.length===1&&!!pub);C("one_audit",es.length===1);
 if(!pub||es.length!==1)return {schema:"p196-source-author-static-v1",status:"FAIL",checks,checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length};
 for(const d of ds)C("balanced_header_"+d.name,balanced(d.raw_type));
 C("balanced_literal_audit",balanced(es[0].raw_type));
 C("raw_public_type",pub.raw_type===input.public_type);C("raw_audit_exact",pub.raw_type===es[0].raw_type);
 const args=["k","W","d","hk","hc","hW","h0","h1","h2"];
 C("nine_callers",eq(parser.explicitArguments(pub.raw_type),args));
 C("direct_full_audit_application",audit.includes("exact "+fqn+" "+args.join(" ")));
 C("axiom_print_source",source.includes("#print axioms "+input.endpoint+"\n\nend "+input.module));
 C("axiom_print_audit",audit.includes("#print axioms "+fqn));
 C("no_holes_or_native_tactics",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(source));
 C("twelve_donors",input.donors.length===12);
 for(const f of input.donor_sources)C("donor_source_pin_"+f.commit,eq(hash(f.content),f.pin)&&f.reported_git===f.pin.git_blob);
 for(const d of input.donors){
  const origin=input.donor_sources.find(f=>f.commit===d.origin.commit&&f.path===d.origin.path),cur=ds.find(x=>x.name===d.name);
  C("origin_literal_"+d.name,!!origin&&origin.content.includes(d.original_parser_slice)&&origin.content.includes(d.whole));
  C("current_literal_"+d.name,!!cur&&cur.private&&cur.whole===d.whole&&eq(hash(d.whole),d.pin));
  C("exact_code_slice_"+d.name,d.original_parser_slice===d.whole+(d.following_declaration_comment||""));
 }
 const ngDefs=input.donor_sources.map(f=>parser.declarations(f.content).find(d=>d.name==="NgCell")?.whole);
 C("same_NgCell_definition",ngDefs[0]===ngDefs[1]);
 C("following_public_comment_not_relabelled",input.donors.filter(d=>d.following_declaration_comment).length===1&&input.donors.find(d=>d.following_declaration_comment).name==="growing_four_seventeen_impossible"&&!source.includes("/-- Every admissible image with prefix [4,17,4,9+5*b]"));
 C("two_acceptance_receipts",input.accepted_receipts.length===2);
 for(const a of input.accepted_receipts){
  C("acceptance_text_pin_"+a.module,eq(hash(a.content),a.pin));
  const j=JSON.parse(a.content),r=j[a.record_field].find(v=>v.module===a.module),f=input.donor_sources.find(v=>v.commit===a.paired_source);
  C("actual_accepted_record_"+a.module,eq(r,a.record)&&r.status==="STANDALONE_ACCEPTED_MODULE");
  C("accepted_exact_source_"+a.module,!!f&&r.source_sha256===f.pin.sha256&&r.source_bytes===f.pin.bytes);
  C("three_original_PASS_receipts_"+a.module,r.stage_receipts.length===3&&r.stage_receipts.every(x=>x.status==="PASS"));
 }
 C("historical_genuine_peer_pin",eq(hash(input.prior_four_seventeen_source_review.content),input.prior_four_seventeen_source_review.pin));
 C("two_exact_public_interfaces_inspected",input.inspected_public_interfaces.length===2&&input.inspected_public_interfaces.every(x=>x.declarations.length===2));
 C("no_old_public_proof_copy",!ds.some(d=>["nongrowing_four_seventeen_four_profile","actual196_four_seventeen_four_incoming_profile","actual196_ten_seventeen_nine_first_incoming_profile","actual196_ten_seventeen_nine_selected_growth"].includes(d.name)));
 C("complete_assembly",input.assembly.map(x=>x.content).join("")===source);
 const profile=ds.find(d=>d.name==="nongrowing_four_seventeen_eight_profile");
 C("new_adapter_exact",profile?.whole===input.private_profile);
 C("growth_mode_considered",input.private_profile.includes("by_cases hzero : carry p L = 0")&&input.private_profile.includes("carry_bounded p L")&&input.private_profile.includes("growing_four_seventeen_impossible p L ha hL hg h0 h1"));
 for(const x of ["ng_0_0_4","ng_0_0_17","ng_0_1_8"])C("accepted_cell_applied_"+x,input.private_profile.includes(":= "+x));
 C("new_wrapper_body",pub.body === " by" + input.public_body);
 C("one_canonical_choice",input.public_body.split("actual_predecessor k W d hk hc hW5").length===2);
 C("positive_clock",pub.raw_type.includes("(hk : 0 < k)"));
 C("width_four_guard",pub.raw_type.includes("(hW : 4 ≤ W)"));
 C("derived_width_five",pub.raw_type.includes("5 ≤ W ∧ W ≠ 6"));
 C("width_five_not_discarded",!pub.raw_type.includes("6 ≤ W")&&!pub.raw_type.includes("7 ≤ W"));
 C("same_actual_clock",pub.raw_type.includes("Canonical (orbit 196 (k-1)) r W"));
 C("same_width_admissibility",pub.raw_type.includes("Admissible W (columnSum r W)"));
 C("nongrowing_mode",pub.raw_type.includes("carry (columnSum r W) W = 0"));
 C("same_width_join",pub.raw_type.includes("nextWidth (columnSum r W) W = W"));
 C("full_column_join",pub.raw_type.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum r W) W i = columnSum d W i)"));
 C("exact_prefix",pub.raw_type.includes("[columnSum r W 0,columnSum r W 1,columnSum r W 2] = [2,8,14]"));
 C("exact_low_cuts",pub.raw_type.includes("carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,0,1]"));
 C("exact_reflected_cuts",pub.raw_type.includes("carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] = [0,0,1,0]"));
 C("width_four_symmetry",input.public_body.includes("columnSum_symmetric d W 1")&&input.public_body.includes("rw [hi,h1,h2] at hs"));
 C("typed_same_cut_width_six",input.public_body.includes("have hL6 : L = 6 := hwidth.trans hsix")&&input.public_body.includes("have hfalse : (1 : Nat) = 0 := hl3.symm.trans hn"));
 C("eight_explicit_width_transports",(input.public_body.match(/simpa only \[hwidth\] using/g)||[]).length===8);
 C("no_new_width_substitution",!/\bsubst\b/.test(input.public_body));
 C("no_new_scalar_proof_or_diagnostic",input.new_scalar_proofs===0&&input.new_scalar_diagnostics===0);
 C("bounded_ownership",input.ownership.comment_count===180&&input.ownership.query_results.length===3&&input.ownership.query_results[0].results.length===0&&input.ownership.query_results[1].results.length===0&&input.ownership.peer_replies.length===2&&input.ownership.claim_readback_exact);
 C("prohibited_operations_zero",Object.values(input.prohibited_operations).every(x=>x===0));
 const failures=checks.filter(x=>!x.passed);
 return {schema:"p196-source-author-static-v1",status:failures.length?"FAIL":"PASS",module:input.module,source_commit:input.source.commit,source_pin:input.source.pin,audit_pin:input.audit.pin,checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,
  full_public_types:{[fqn]:pub.raw_type.trim()},full_expanded_types:{[fqn]:es[0].raw_type.trim()},raw_public_types:{[fqn]:pub.raw_type},raw_expanded_types:{[fqn]:es[0].raw_type},argument_order:{[fqn]:args},
  new_scalar_proofs:0,new_scalar_diagnostics:0,old_scalar_or_proof_executions:0,native_execution:false,lean_parser_execution:false};
}
