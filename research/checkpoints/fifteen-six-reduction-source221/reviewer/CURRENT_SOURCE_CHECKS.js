
function reviewQ6Current(files, descriptor, carrierManifest, original5, ctx, H, S) {
  const checks=original5.slice();
  function add(id,ok,detail){checks.push({id,status:ok?"PASS":"FAIL",detail});}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function pinEqual(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;}
  function queries(body){return body.split("\n").filter(s=>/^#(?:check|print axioms) /.test(s));}
  const P=ctx.parsed, A=ctx.accepted, C=JSON.parse(files["LITERAL_SCOPE_CORRECTION.json"]);
  for(const [path,body]of Object.entries(files))add("whole_member:"+path,pinEqual(H.fingerprint(body),carrierManifest[path]),{actual:H.fingerprint(body),expected:carrierManifest[path]});
  add("candidate_body_count32",Object.keys(files).length===32&&Object.keys(carrierManifest).length===32,{bodies:Object.keys(files).length,manifest:Object.keys(carrierManifest).length});
  add("immutable_carrier_pin",pinEqual(ctx.carrierPin,descriptor.complete_carrier),ctx.carrierPin);
  add("immutable_readback_pin",pinEqual(ctx.readbackPin,descriptor.complete_whole_readback),ctx.readbackPin);
  for(const [path,pin]of Object.entries(descriptor.sources))add("operative_source_pin:"+path,pinEqual(H.fingerprint(files[path]),pin),pin);
  const initial=files["history/INITIAL_WRAPPER_AUDIT.lean"], current=files["draft/OneEightLow111Q4FifteenCurrentSixReturnAudit.lean"];
  add("rejected_initial_audit_preserved",pinEqual(H.fingerprint(initial),C.before),C.before);
  add("corrected_audit_pin",pinEqual(H.fingerprint(current),C.after),C.after);
  const pre=initial.slice(0,C.common_prefix_chars),suf=initial.slice(initial.length-C.common_suffix_chars);
  add("literal_scope_forward_exact",pre+C.before_span+suf===initial&&pre+C.after_span+suf===current,{prefix_chars:C.common_prefix_chars,suffix_chars:C.common_suffix_chars,before_span_chars:C.before_span.length,after_span_chars:C.after_span.length});
  add("literal_scope_inverse_exact",current.slice(0,C.common_prefix_chars)+C.before_span+current.slice(current.length-C.common_suffix_chars)===initial,{full_preimage_pin:C.before,full_current_pin:C.after});
  let i=0,j=0,deleted="";
  while(i<C.before_span.length&&j<C.after_span.length){if(C.before_span[i]===C.after_span[j]){i++;j++;}else deleted+=C.before_span[i++];}
  deleted+=C.before_span.slice(i);
  add("three_delimiter_only_correction",j===C.after_span.length&&deleted==="())"&&H.fingerprint(initial).bytes-H.fingerprint(current).bytes===3,{deleted,byte_difference:H.fingerprint(initial).bytes-H.fingerprint(current).bytes,code_changes:C.source_changes,core_audit_changes:C.core_audit_changes});
  const scope=JSON.parse(files["SOURCE_SCOPE_AND_PROVENANCE.json"]);
  for(const [kind,path]of Object.entries({source:"reference/OneEightLow111ZeroNineFiniteRun.lean",audit:"reference/OneEightLow111ZeroNineFiniteRunAudit.lean",admission:"reference/ROOT_208_NATIVE_ADMISSION.json"}))add("accepted208_"+kind,pinEqual(H.fingerprint(files[path]),scope.accepted_provider[kind]),scope.accepted_provider[kind]);
  const admission=JSON.parse(files["reference/ROOT_208_NATIVE_ADMISSION.json"]);
  add("accepted208_actual_scope",admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT",{component_status:admission.component_status,publication:scope.accepted_provider.publication});
  for(const [kind,path]of Object.entries({source:"reference/OneEightLow111Q4FifteenOuterRestriction.lean",audit:"reference/OneEightLow111Q4FifteenOuterRestrictionAudit.lean",genuine_peer:"reference/Q10_INDEPENDENT_SOURCE_REVIEW.json"}))add("source_only_Q10_parent_"+kind,pinEqual(H.fingerprint(files[path]),scope.source_only_parent[kind]),scope.source_only_parent[kind]);
  for(const n of ["row_bit","row_high","row_low","row_ng","room_after_nonhead","zero_nine_raw_step"]){
    add("accepted208_private_body_reuse:"+n,P.core[n].raw.trimEnd()===A[n].raw.trimEnd(),{current:H.fingerprint(P.core[n].raw.trimEnd()),accepted:H.fingerprint(A[n].raw.trimEnd()),new_mathematical_credit:false,separator_qualification:n==="zero_nine_raw_step"?"One terminal separating LF differs; declaration body and statement exact.":"Entire declaration span exact."});
  }
  add("accepted208_public_finite17",A.same_zero_nine_low010_has_finite_first_exit.arity===17&&same(A.same_zero_nine_low010_has_finite_first_exit.binderNames,["P","U","W","L","i","hP","hU","hT","hR","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","state"]),{arity:A.same_zero_nine_low010_has_finite_first_exit.arity});
  const ancestor=S.declaration(files["reference/ActualAncestorPhaseClosure.lean"],"same_matched_ancestor_phase_step");
  add("same_matched_ancestor_public11",ancestor.arity===11,{arity:ancestor.arity,header:S.leanTokens(ancestor.raw).slice(0,100)});
  for(const [n,v]of Object.entries(ctx.literalCore)){
    add("complete_literal_type:"+n,v.equal===true&&same(v.expanded_source,v.literal),{arity:v.arity,literal_arity:v.literal_arity,canonical_source:H.fingerprint(JSON.stringify(v.expanded_source)),canonical_literal:H.fingerprint(JSON.stringify(v.literal))});
    add("literal_direct_public_application:"+n,same(P.audit["literal_"+n].body,[n,...P.core[n].binderNames]),{actual:P.audit["literal_"+n].body});
  }
  add("complete_literal_wrapper26",ctx.literalWrapper.equal===true&&same(ctx.literalWrapper.expected,ctx.literalWrapper.actual),{arity:26,canonical_source:H.fingerprint(JSON.stringify(ctx.literalWrapper.expected)),canonical_literal:H.fingerprint(JSON.stringify(ctx.literalWrapper.actual)),entire_parent:true,same_witnesses:true});
  const wn="same_low111_one_q_four_fifteen_current_six_return",wd=P.wrapper[wn];
  add("literal_direct_wrapper_application",same(ctx.wrapperAudit.body,[wn,...wd.binderNames]),{actual:ctx.wrapperAudit.body});
  const sourceFiles=["draft/OneEightLow111FifteenSixReduction.lean","draft/OneEightLow111FifteenSixReductionAudit.lean","draft/OneEightLow111Q4FifteenCurrentSixReturn.lean","draft/OneEightLow111Q4FifteenCurrentSixReturnAudit.lean"];
  const names=[
    "P196.Research.OneEightLow111FifteenSixReduction",
    "P196.Research.OneEightLow111FifteenSixReductionLiteralAudit",
    "P196.Research.OneEightLow111Q4FifteenCurrentSixReturn",
    "P196.Research.OneEightLow111Q4FifteenCurrentSixReturnLiteralAudit"];
  const bases=["same_matched_nine_low011_finite_high_exit","same_matched_six_fifteen_current_six_reduction"];
  const expectations=[
    bases.flatMap(n=>["#check "+n,"#print axioms "+n]),
    bases.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n]),
    ["#check "+wn,"#print axioms "+wn],
    ["#check literal_"+wn,"#print axioms literal_"+wn]];
  for(let z=0;z<sourceFiles.length;z++){
    const path=sourceFiles[z],body=files[path],tokens=S.leanTokens(body);
    const ns=body.split("\n").filter(x=>/^(namespace|end) /.test(x));
    add("namespace_pair:"+path,same(ns,["namespace "+names[z],"end "+names[z]]),{actual:ns});
    const forbidden=tokens.filter(x=>["sorry","admit","axiom","native_decide","by_contra"].includes(x));
    add("no_unproved_or_unsupported_bypass:"+path,forbidden.length===0,{matches:forbidden});
    add("ordered_full_query_inventory:"+path,same(queries(body),expectations[z]),{commands:queries(body),expected:expectations[z]});
  }
  add("sole_core_import_208",same(files[sourceFiles[0]].split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111ZeroNineFiniteRun"]),{native_wrapper_excluded:true});
  add("wrapper_exact_two_imports",same(files[sourceFiles[2]].split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111Q4FifteenOuterRestriction","import OneEightLow111FifteenSixReduction"]),{parent_source_only:true});
  const priorSix=S.declaration(files["reference/OneEightLow111FifteenTenExclusion.lean"],"FifteenLow011Entry");
  add("broader_entry_same_as_Q10",same(P.core.FifteenLow011SixEntry.body,priorSix.body),{no_current_Q9_premise:true});
  const finite=P.core.same_matched_nine_low011_finite_high_exit.raw;
  add("finite_witness_same_shift",finite.includes("same_zero_nine_low010_has_finite_first_exit")&&finite.includes("P U W L (i+1)"),{supplier:"same_zero_nine_low010_has_finite_first_exit",index:"i+1"});
  add("same_wrapper_parent_application",wd.raw.includes("have previous := same_low111_one_q_four_fifteen_current_not_ten")&&wd.raw.includes("refine ⟨previous,?_⟩")&&wd.raw.includes("previous.2 qFour"),{parent_retained:true});
  add("same_selected_finish_base",wd.raw.includes("obtain ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,")&&wd.raw.includes("refine ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,"),{witness_reselection:false});
  add("Q6_only_new_guard",wd.raw.includes("intro nine uFifteen qSix")&&wd.raw.includes("entry qSix"),{current_Q_guard:6});
  add("source_only_scope_exact",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_executions===0&&scope.ref_mutations===0,{scope:scope.status,new_native:0});
  return checks;
}
