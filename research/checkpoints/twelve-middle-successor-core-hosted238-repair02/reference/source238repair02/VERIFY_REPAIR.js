function verify238Repair02(F,H){
 const records=[],check=(id,pass,extra={})=>records.push({id,pass:!!pass,...extra}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const old=F["history/SOURCE238_REPAIR01.lean"],current=F["draft/OneEightLow111TwelveMiddleSuccessor.lean"],audit=F["draft/OneEightLow111TwelveMiddleSuccessorAudit.lean"],delta=JSON.parse(F["PROOF_DELTA.json"]),hook=JSON.parse(F["failure/ACTUAL_LEAF_FAILURE.json"]),visible=F["failure/OBSERVED_COMPILE.log"];
 check("old_source_exact",H.fingerprint(old).git_blob_sha1==="378a74577970ac8eb16f228b08a0dbbebcf67178");
 check("new_source_exact",H.fingerprint(current).git_blob_sha1==="adac9d57ecc2d9f0896a7dcaa590a24dfef570bc");
 check("full_audit_unchanged",H.fingerprint(audit).git_blob_sha1==="f4330bd39de8c0438734f7f7e5ebaada1c809dab"&&H.fingerprint(audit).bytes===19772);
 check("byte_delta237",H.fingerprint(current).bytes-H.fingerprint(old).bytes===237);
 check("four_operations",delta.operations.length===4);
 let fwd=old;for(const op of delta.operations){check("forward_unique/"+op.id,fwd.split(op.before).length===2);fwd=fwd.replace(op.before,op.after);}
 check("whole_forward",fwd===current);
 let inv=current;for(const op of [...delta.operations].reverse()){check("inverse_unique/"+op.id,inv.split(op.after).length===2);inv=inv.replace(op.after,op.before);}
 check("whole_inverse",inv===old);
 const declarations=raw=>{
  const ms=[...raw.matchAll(/^(private theorem|theorem|def) ([A-Za-z0-9_]+)/gm)],out={};
  for(let n=0;n<ms.length;n++){
   const m=ms[n],end=n+1<ms.length?ms[n+1].index:raw.indexOf("\n#check ",m.index),text=raw.slice(m.index,end<0?raw.length:end),cut=text.indexOf(":=");
   if(cut<0)throw Error("Header terminator "+m[2]);
   out[m[2]]={kind:m[1],header:text.slice(0,cut+2),body:text.slice(cut+2),text};
  }return out;
 };
 const before=declarations(old),after=declarations(current),oldNames=Object.keys(before);
 check("old29_current30",oldNames.length===29&&Object.keys(after).length===30);
 check("one_new_private_helper",eq(Object.keys(after).filter(n=>!Object.hasOwn(before,n)),["middle_wrapper_selection"])&&after.middle_wrapper_selection.kind==="private theorem");
 for(const name of oldNames){
  let header=after[name]?.header??"";
  if(name==="middle_entry_arithmetic")header=header.replace("(_bit : d≤1)","(bit : d≤1)");
  if(name==="middle_upper_selection")header=header.replace("(_choices : base=3 ∨ base=4)","(choices : base=3 ∨ base=4)");
  check("old_header/"+name,header===before[name].header,{only_private_binder_alpha:name==="middle_entry_arithmetic"||name==="middle_upper_selection"});
  if(name!=="same_small_low110_twelve_middle_reduction")check("old_body/"+name,after[name].body===before[name].body);
 }
 const publicNames=oldNames.filter(n=>before[n].kind==="theorem"),exactHeaderNames=oldNames.filter(n=>!["middle_entry_arithmetic","middle_upper_selection"].includes(n));
 check("two_public_headers_byte_exact",publicNames.length===2&&publicNames.every(n=>before[n].header===after[n].header));
 check("remaining27_headers_byte_exact",exactHeaderNames.length===27&&exactHeaderNames.every(n=>before[n].header===after[n].header));
 check("new_nat_scalar_header",after.middle_wrapper_selection.header===`private theorem middle_wrapper_selection
    (base returnedBase u : Nat) (baseTwo : base=2)
    (emission : u=base+returnedBase) (middle : u=5 ∨ u=6) :
    (returnedBase=3 ∨ returnedBase=4) ∧ u=returnedBase+2 :=`);
 check("new_nat_scalar_proof",after.middle_wrapper_selection.body.trim()==="by\n  omega");
 check("new_helper_no_dependent_terms",!/\b(?:P|U|W|L|carry|nextColumns|Exists|choose)\b/.test(after.middle_wrapper_selection.text));
 check("wrapper_positional_call",after.same_small_low110_twelve_middle_reduction.body.includes("middle_wrapper_selection base returnedBase (U j) baseTwo emission middleValue"));
 check("wrapper_alias_normalization_before_call",after.same_small_low110_twelve_middle_reduction.body.includes("change U j=5 ∨ U j=6 at middleValue")&&after.same_small_low110_twelve_middle_reduction.body.includes("change U j=base+returnedBase at emission"));
 check("wrapper_same_witness_and_parent",after.same_small_low110_twelve_middle_reduction.body.includes("refine ⟨previous,?_⟩")&&after.same_small_low110_twelve_middle_reduction.body.includes("exact ⟨returnedBase,selectedBase,\n    same_twelve_middle_low011_support P U W L j returnedBase"));
 const imports=s=>s.split("\n").filter(x=>/^import /.test(x)),queries=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
 check("one_import_exact",eq(imports(old),imports(current))&&eq(imports(current),["import OneEightLow111SmallSurvivorSuccessor"]));
 check("source_four_queries_exact",eq(queries(old),queries(current))&&queries(current).length===4);
 check("audit_four_queries_retained",queries(audit).length===4);
 check("no_new_sorry_or_axiom_or_linter_disable",!/\b(?:sorry|admit|axiom)\b/.test(current)&&!current.includes("linter.unusedVariables false"));
 check("all_set_options_unchanged",eq(old.split("\n").filter(x=>x.startsWith("set_option ")),current.split("\n").filter(x=>x.startsWith("set_option "))));
 check("observed_log_exact5509",H.fingerprint(visible).git_blob_sha1==="eee4e6b7c1b614f1d9eff4b46010c5cd2296cfb0"&&H.fingerprint(visible).bytes===5509);
 check("actual_hook_exact5936",H.fingerprint(F["failure/ACTUAL_LEAF_FAILURE.json"]).git_blob_sha1==="5c9107d6f317bb1d8c05c4a8a9b06399135dd627");
 check("original_hook_reports5510_nontruncated",hook.source_log_bytes_read===5510&&hook.source_log_bytes_total===5510&&hook.excerpt_truncated===false&&hook.returncode===1);
 check("visible_text_matches_hook_without_reconstruction",hook.log_excerpt===visible);
 const errors=visible.split("\n").filter(x=>/^OneEightLow111TwelveMiddleSuccessor\.lean:\d+:\d+: error:/.test(x));
 check("three_visible_error_headers",eq(errors,["OneEightLow111TwelveMiddleSuccessor.lean:270:5: error: unused variable `bit`","OneEightLow111TwelveMiddleSuccessor.lean:321:5: error: unused variable `choices`","OneEightLow111TwelveMiddleSuccessor.lean:646:60: error: application type mismatch"]));
 check("failed_wrapper_sorryAx_retained",visible.includes("sorryAx"));
 check("prior_genuine120_receipt_unchanged",H.fingerprint(F["reference/ROOT_SOURCE238R1_REVIEW.json"]).git_blob_sha1==="cc20062a465d4591f805a45854f5a47014182e54");
 const s240=F["reference/source240/UNCHANGED_SOURCE.lean"],a240=F["reference/source240/UNCHANGED_AUDIT.lean"];
 check("source240_unchanged340",H.fingerprint(s240).git_blob_sha1==="340168fc9c8aadef9aaf96da9d0f8557f80c02dc");
 check("audit240_unchangedfc750",H.fingerprint(a240).git_blob_sha1==="fc750bfe4e75a970124aa9688e42231a51908825");
 check("source240_exact_wrapper_overlap",s240.includes("  obtain ⟨returnedBase,_lower,_upper,nextMatched,emission⟩ := q4 qFour\n  change U j=base+returnedBase at emission\n  have selectedBase : returnedBase=4 ∨ returnedBase=5 := by omega\n  have selectedValue : U j=returnedBase+1 := by omega\n"));
 check("source240_no_shared_new_private_binders",!s240.includes("private theorem middle_entry_arithmetic")&&!s240.includes("private theorem middle_upper_selection"));
 return{schema:"p196-source238repair02-current-author-comparisons-v1",records,total:records.length,passed:records.filter(r=>r.pass).length,failed:records.filter(r=>!r.pass),native:0,old_source_suites_repeated:0,original_raw_log_reconstructed:false};
}
