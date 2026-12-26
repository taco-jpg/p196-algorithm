function checkAuthorPacket(I,H,P) {
  const checks=[];
  const add=(id,ok,detail=null)=>checks.push({id,status:ok?"PASS":"FAIL",detail});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(text,p)=>{const q=H(text);return q.bytes===p.bytes&&q.git_blob===p.git_blob&&q.sha256===p.sha256;};
  const balanced=text=>{const stack=[],close={")":"(","]":"[","}":"{"};for(const ch of text){if("([{".includes(ch))stack.push(ch);else if(Object.hasOwn(close,ch)&&stack.pop()!==close[ch])return false;}return stack.length===0;};
  const S=I.source.content,A=I.audit.content;
  const ds=P.declarations(S),pub=ds.filter(d=>!d.private),ax=P.auditExamples(A);
  add("source_full_pin",pin(S,I.source.pin));
  add("audit_full_pin",pin(A,I.audit.pin));
  add("paired_origins_equal",I.source.commit===I.audit.commit);
  add("foundation_only_import",eq([...S.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
  add("audit_imports_current_module",eq([...A.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[I.module]));
  add("one_public_endpoint",pub.length===1&&pub[0].name===I.endpoint);
  add("thirteen_declarations",ds.length===13);
  add("twelve_private_declarations",ds.filter(d=>d.private).length===12);
  add("one_literal_audit",ax.length===1);
  for(const d of ds)add("balanced_header_"+d.name,balanced(d.raw_type));
  add("balanced_audit_header",balanced(ax[0]?.raw_type??"("));
  add("full_public_type_exact",pub[0]?.raw_type===I.public_type);
  add("full_literal_audit_type_exact",ax[0]?.raw_type===pub[0]?.raw_type);
  add("raw_type_948_bytes",H(pub[0]?.raw_type??"").bytes===948);
  add("trimmed_type_942_bytes",H((pub[0]?.raw_type??"").trim()).bytes===942);
  add("all_thirteen_caller_names_and_order",eq(P.explicitArguments(pub[0].raw_type),["k","W","b","c","d","hk","hcanon","hW","hb","hc","h0","h1","h2"]));
  add("explicit_caller_manifest_exact",eq(P.explicitArguments(pub[0].raw_type),I.expected_arguments));
  add("literal_direct_audit_application",ax[0].body.trim()==="by\n  exact "+I.module+"."+I.endpoint+" "+I.expected_arguments.join(" "));
  add("public_proof_body_exact",pub[0].body===" by"+I.public_body);
  add("strict_options_retained",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>S.includes("set_option "+x)));
  add("no_proof_placeholder",!/\b(sorry|admit|axiom|unsafe)\b/.test(S+A));
  add("no_private_native_call",!/\b(native_decide|run_tac|IO\.|lake env|lean4checker)\b/.test(S+A));
  add("source_axiom_print_inside_namespace",S.indexOf("#print axioms "+I.endpoint)>S.indexOf("theorem "+I.endpoint)&&S.indexOf("#print axioms "+I.endpoint)<S.lastIndexOf("end "+I.module));
  add("audit_axiom_print_exact",A.includes("#print axioms "+I.module+"."+I.endpoint));
  add("complete_source_assembly",I.assembly.map(x=>x.text).join("")===S);
  add("fifteen_assembly_segments",I.assembly.length===15);
  for(const seg of I.assembly)add("assembly_segment_pin_"+seg.index,pin(seg.text,seg.pin));
  add("eleven_literal_donors",I.donors.length===11);
  add("three_actual_donor_sources",I.donor_sources.length===3);
  for(const src of I.donor_sources)add("donor_source_pin_"+src.commit,pin(src.content,src.pin));
  for(const d of I.donors){
    const src=I.donor_sources.find(x=>x.commit===d.origin.commit&&x.path===d.origin.path);
    const old=src&&P.declarations(src.content).find(x=>x.name===d.name);
    const now=ds.find(x=>x.name===d.name);
    add("literal_private_donor_"+d.name,!!old&&!!now&&old.private&&now.private&&old.whole===d.whole&&now.whole===d.whole&&pin(d.whole,d.pin)&&pin(src.content,d.origin));
  }
  const cell=ds.find(d=>d.name==="NgCell").whole;
  add("common_NgCell_definition_exact",I.donor_sources.every(x=>P.declarations(x.content).find(d=>d.name==="NgCell")?.whole===cell));
  add("only_two_new_declarations",eq(ds.filter(x=>!I.donors.some(d=>d.name===x.name)).map(x=>x.name),["nongrowing_eighteen_five_four_profile",I.endpoint]));
  add("new_private_profile_exact",ds.find(x=>x.name==="nongrowing_eighteen_five_four_profile")?.whole===I.private_profile);
  for(const it of I.inspected_public_interfaces){
    const src=I.donor_sources.find(x=>x.commit===it.commit);
    const oldPublic=src?P.declarations(src.content).filter(x=>!x.private):[];
    add("existing_public_interface_inspected_"+it.module,oldPublic.length===it.declarations.length&&it.declarations.every(x=>oldPublic.some(d=>d.name===x.name&&d.raw_type===x.raw_type&&eq(P.explicitArguments(d.raw_type),x.arguments)))&&it.gap.length>0);
    add("no_public_donor_theorem_copied_"+it.module,oldPublic.every(x=>!ds.some(d=>d.name===x.name)));
  }
  for(const R of I.accepted_receipts){
    const J=JSON.parse(R.content);
    const rows=R.record_field.split(".").reduce((a,k)=>a[k],J);
    const r=rows.find(x=>x.module===R.module);
    add("saved_receipt_pin_"+R.module,pin(R.content,R.pin));
    add("saved_accepted_record_exact_"+R.module,!!r&&eq(r,R.record));
    add("accepted_source_digest_and_size_"+R.module,r?.source_sha256===R.source.sha256&&r?.source_bytes===R.source.bytes);
    add("accepted_status_"+R.module,r?.status==="STANDALONE_ACCEPTED_MODULE");
    add("three_original_PASS_stages_"+R.module,r?.stage_receipts?.length===3&&r.stage_receipts.every(x=>x.status==="PASS")&&["compile","replay","audit"].every(t=>r.stage_receipts.some(x=>x.name.endsWith("-"+t))));
    add("original_object_metadata_retained_"+R.module,Number.isInteger(r?.object?.bytes)&&r.object.bytes>0&&/^[0-9a-f]{64}$/.test(r.object.sha256));
  }
  const T=pub[0].raw_type,B=pub[0].body,L=I.private_profile;
  for(const x of ["(hk : 0 < k)","(hW : 4 ≤ W)","(hb : b ≤ 1)","(hc : c ≤ 1)","(h0 : columnSum d W 0 = 18)","(h1 : columnSum d W 1 = 5+9*b)","(h2 : columnSum d W 2 = 4+9*c)"])add("caller_guard_"+x,T.includes(x));
  add("width_four_symmetry_checked",B.includes("columnSum_symmetric d W 1")&&B.includes("have hi : W-1-1 = 2")&&B.includes("rw [hi,h1,h2] at hs"));
  add("single_actual_predecessor_application",B.split("actual_predecessor k W d hk hcanon hW5").length===2);
  add("canonical_clock_retained",T.includes("Canonical (orbit 196 (k-1)) r W"));
  add("all_three_emission_joins",["0","1","2"].every(i=>B.includes("(hcols "+i+" (by omega)).trans h"+i)));
  add("growth_exclusion_uses_accepted_helper",L.includes("growing_eighteen_impossible p L ha.1 hg h0"));
  add("head_cell_uses_accepted_eighteen",L.includes(":= ng_eighteen\n"));
  add("second_cell_uses_accepted_affine",L.includes(":= ng_affine_second\n"));
  add("third_cell_retains_correlated_reflected_bit",L.includes("NgCell (p 2) 0 (1-b) (4+9*c)")&&L.includes("ha (by omega) hng hl2 hh2 h2"));
  add("both_binary_cases_explicit",L.includes("rcases hbCases with hb0 | hb1")&&L.includes("rcases hcCases with hc0 | hc1"));
  for(const n of ["ng_0_1_4","ng_four_third","ng_0_0_4","ng_four_second"])add("third_cell_direct_supplier_"+n,L.split("have hr := "+n+" ").length===2);
  add("third_thirteen_uses_two_fixed_bit_arguments",L.includes("1 1 (by decide) (by decide) ht"));
  add("second_thirteen_uses_one_fixed_bit_argument",L.includes("1 (by decide) ht"));
  add("all_four_accepted_cases_reassembled",L.includes("rcases hthird with ⟨hp2,hl3,hh3⟩")&&L.includes("exact ⟨hng,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩"));
  add("equal_width_from_nongrowth",B.includes("have hwidth : L = W")&&B.includes("simpa only [nextWidth,if_pos hng] using hstep"));
  add("no_new_width_substitution",!/\bsubst\b/.test(B+L));
  add("width_five_condition_in_interface",T.includes("(W = 5 → c = 0)"));
  add("width_six_condition_in_interface",T.includes("(W = 6 → c = 1-b)"));
  add("width_five_typed_cut_identity",B.includes("have hsame : carry (columnSum r L) 2 = c")&&B.includes("simpa only [hL5,Nat.reduceSub] using hh3")&&B.includes("exact hsame.symm.trans hl2"));
  add("width_six_typed_cut_identity",B.includes("have hsame : carry (columnSum r L) 3 = c")&&B.includes("simpa only [hL6,Nat.reduceSub] using hh3")&&B.includes("exact hsame.symm.trans hl3"));
  add("current_width_is_derived_five",T.includes("5 ≤ W ∧")&&!T.includes("(hW : 5 ≤ W)"));
  for(const f of I.expected_fields){add("complete_interface_field_"+f.name,T.includes(f.type));add("same_width_transport_"+f.name,B.includes(f.transport));}
  add("eight_complete_predecessor_fields",I.expected_fields.length===8);
  add("four_scalar_applications_not_census",I.new_scalar_proofs===0&&I.new_scalar_diagnostics===0);
  add("source_only_native_pending_status",I.source_status==="SOURCE_ONLY_GENUINE_REVIEW_AND_NATIVE_PENDING");
  add("all_prohibited_operation_counts_zero",Object.values(I.prohibited_operations).every(x=>x===0));
  add("ownership_appended_without_overwrite",I.ownership.comment_after===I.ownership.comment_before+I.ownership.appended_text);
  add("ownership_exact_readback",I.ownership.readback_exact===true);
  const failed=checks.filter(x=>x.status!=="PASS");
  return {schema:"p196-author-static-source-checks-v1",author:"R134 / verification_access",module:I.module,
    status:failed.length?"FAIL_SOURCE_STATIC":"PASS_SOURCE_STATIC_NATIVE_PENDING",
    passed:checks.length-failed.length,failed:failed.length,checks,
    scope:"Pure UTF-8, source-assembly, literal reuse, complete API, saved acceptance binding and explicit proof-structure checks. Not a Lean parser, arithmetic census, kernel check, official replay or imported native audit.",
    new_scalar_proofs:0,new_scalar_diagnostics:0,native_acceptance:false,lean_parse_verified:false,
    independent_source_review:null,operation_counts:I.prohibited_operations};
}
