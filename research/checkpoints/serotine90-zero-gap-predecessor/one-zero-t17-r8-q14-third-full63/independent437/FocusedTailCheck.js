function reviewQ14ThirdFocusedTail437(originalInput,F,U){
 const checks=[],C=(name,pass,evidence)=>checks.push({name,pass:!!pass,...evidence===undefined?{}:{evidence}});
 const identity=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 try {
  C("focused-original-input",same(identity(originalInput),originalInput.record)&&same(originalInput.record,F.original_input)&&originalInput.record.computed_git_blob==="ecd2d4bb23b4f88861958bbb8e74b2709b155228");
  C("focused-prefix-result-whole",same(identity(F.prefix_result),F.prefix_result.record)&&F.prefix_result.record.computed_git_blob==="e23c5dd136f953fa1f8a3571386740e8f3ba3a90");
  const recovered=JSON.parse(F.prefix_result.body);
  C("focused-prefix508-retained",recovered.status==="PASS_PREFIX_RECOVERY_SOURCE_ONLY"&&recovered.check_count===508&&recovered.passed===508&&recovered.failed===0&&recovered.checks.every(x=>x.pass));
  C("focused-first-error-retained",same(identity(F.first_error),F.first_error.record)&&F.first_error.record.computed_git_blob==="3ddef8670c0f0ddb1862144e6c93d5aa3038032b"&&JSON.parse(F.first_error.body).status==="ERROR_SOURCE_COMPARISON_NATIVE_UNRUN");
  const I=JSON.parse(originalInput.body),w=I.whole;
  C("focused-prefix-selected-pair",same(recovered.selected.source,w.source.record)&&same(recovered.selected.audit,w.audit.record));
  const P=Function(I.tools.parser.body+";return parseDH16Declaration;")();
  const X=Function("return ("+I.tools.lexical.body+")")()();
  const norm=s=>X.strip(s).replace(/\s+/g,"");
  function canon(s){s=X.strip(s);for(const op of ["→","∨","∧"]){const ps=X.split(s,op);if(ps.length>1)return[op,...ps.map(canon)];}return norm(s);}
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const d=P(w.source.body,"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_third");
  const p=P(w.parent_source.body,"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_second");
 const inv=JSON.parse(w.inverse.body);let stages=0,positions=0;
 for(const[sha,b]of Object.entries(inv.pool))C("inverse-body-"+sha,same(identity(b),b.record)&&b.record.computed_git_blob===sha);
 for(const pair of inv.pairs){
  let last=pair.before;
  for(const stage of pair.stages){
   stages++;const before=inv.pool[stage.before].body,after=inv.pool[stage.after].body;
   C("inverse-continuity-"+pair.role,same(last,inv.pool[stage.before].record));
   let forward=before,reverse=after;
   for(const span of stage.positions.slice().sort((a,b)=>b.before_start-a.before_start)){
    positions++;C("inverse-removed-"+pair.role,forward.slice(span.before_start,span.before_start+span.removed.length)===span.removed);
    forward=forward.slice(0,span.before_start)+span.inserted+forward.slice(span.before_start+span.removed.length);
   }
   for(const span of stage.positions.slice().sort((a,b)=>b.after_start-a.after_start)){
    C("inverse-inserted-"+pair.role,reverse.slice(span.after_start,span.after_start+span.inserted.length)===span.inserted);
    reverse=reverse.slice(0,span.after_start)+span.removed+reverse.slice(span.after_start+span.inserted.length);
   }
   C("inverse-forward-"+pair.role,forward===after);C("inverse-reverse-"+pair.role,reverse===before);last=inv.pool[stage.after].record;
  }
  C("inverse-pair-end-"+pair.role,same(last,pair.after));
  C("inverse-selected-end-"+pair.role,same(pair.after,w[pair.role].record));
 }
 C("creation-2-2-2-3",inv.pairs.length===2&&stages===2&&positions===2&&Object.keys(inv.pool).length===3);
 const pi=JSON.parse(w.parent_peer_index.body),pr=JSON.parse(w.parent_peer_review.body);
 C("closed-parent-exact-pair",JSON.stringify(pi).includes(w.parent_source.record.computed_git_blob)&&JSON.stringify(pr).includes(w.parent_audit.record.computed_git_blob));
 C("closed-parent-status",pi.status==="SEALED_SOURCE_ONLY_PEER_PASS299_NO_SELECTED_CORRECTION"&&pr.status==="PASS_INDEPENDENT_SOURCE_INTERFACE_NO_SELECTED_CORRECTION_NATIVE_PENDING");
 const idx=JSON.parse(w.author_index.body),ar=JSON.parse(w.author_review.body),ac=JSON.parse(w.author_checks.body);
 C("author-selected-pair",JSON.stringify(idx).includes(w.source.record.computed_git_blob)&&JSON.stringify(idx).includes(w.audit.record.computed_git_blob)&&JSON.stringify(ar).includes(w.source.record.computed_git_blob));
 C("author-input-binding",JSON.stringify(idx).includes(I.author_input.record.computed_git_blob)&&JSON.stringify(ar).includes(I.author_input.record.computed_git_blob));
 C("author-checks-bound",JSON.stringify(idx).includes(w.author_checks.record.computed_git_blob)&&JSON.stringify(ar).includes(w.author_checks.record.computed_git_blob));
 C("author-first-outcome-retained",ac.count===246&&ac.checks.length===246&&ac.checks.filter(x=>x.pass).length===245&&ac.failures.length===1&&ac.failures[0].name==="No unproved terms");
 const af=JSON.parse(w.author_focused_checks.body),av=JSON.parse(w.author_correction_inverse.body);
 C("author-focused-nine",af.status==="PASS_FOCUSED_SOURCE_ONLY"&&af.count===9&&af.checks.every(x=>x.pass)&&af.failures.length===0&&af.effective_original_observations===246);
 C("author-no-full-replay",af.full_replay===0&&af.corrected_main_invocations===0&&af.source_changes===0&&idx.comparison.corrected_main_invocations===0&&idx.comparison.full_comparison_replays===0);
 C("author-final-status",idx.status==="AUTHOR246_EFFECTIVE_SOURCE_CLOSED_NATIVE_PENDING"&&ar.status===idx.status);
 C("author-result-pins",same(idx.comparison.first_result,w.author_checks.record)&&same(idx.comparison.focused_result,w.author_focused_checks.record)&&same(idx.comparison.correction_inverse,w.author_correction_inverse.record));
 C("author-correction-pair",same(av.before,w.author_original_checker.record)&&same(av.after,w.author_corrected_checker.record)&&av.counts.pairs===1&&av.counts.stages===1&&av.counts.positions===1&&av.counts.pooled_bodies===2);
 for(const[sha,b]of Object.entries(av.pool))C("author-correction-body-"+sha,same(identity(b),b.record)&&b.record.computed_git_blob===sha);
 const avBefore=av.pool[av.before.computed_git_blob].body,avAfter=av.pool[av.after.computed_git_blob].body,avp=av.position;
 C("author-correction-original-whole",avBefore===w.author_original_checker.body&&avAfter===w.author_corrected_checker.body);
 C("author-correction-forward",avBefore.slice(avp.before_start,avp.before_start+avp.removed.length)===avp.removed&&avBefore.slice(0,avp.before_start)+avp.inserted+avBefore.slice(avp.before_start+avp.removed.length)===avAfter);
 C("author-correction-inverse",avAfter.slice(avp.after_start,avp.after_start+avp.inserted.length)===avp.inserted&&avAfter.slice(0,avp.after_start)+avp.removed+avAfter.slice(avp.after_start+avp.inserted.length)===avBefore);
 const doc="/-! SOURCE_ONLY_UNCOMPILED. Complete original63–69 applications; axiom query unrun. -/";
 C("author-correction-exact-comment",w.audit.body.split(doc).length===2&&avp.inserted.includes("A.split(documentation).length===2")&&avp.inserted.includes('S+A.replace(documentation,"")'));
 C("author-proof-token-comment-boundary",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(w.source.body+w.audit.body.replace(doc,"")));
 C("author-correction-scope",av.source_edits===0&&av.full_comparison_replays===0&&av.corrected_main_invocations===0&&same(av.selected.source,w.source.record)&&same(av.selected.audit,w.audit.record));
 const map=JSON.parse(w.map.body);
 C("map-selected-pair",same(map.selected.source,w.source.record)&&same(map.selected.audit,w.audit.record));
 C("map-literal-original63",map.literal_header===d.header&&map.original_arity===63&&JSON.stringify(map.ordered_arguments)===JSON.stringify(d.args));
 C("map-audit-arities",JSON.stringify(map.audit_arities)===JSON.stringify([63,64,65,66,67,68,69]));
 C("map-whole-parent",eq(map.whole_parent_result,p.result)&&eq(map.complete_result,d.result)&&map.complete_public_proof===d.proof);
 C("map-no-new-caller",Array.isArray(map.new_caller_hypotheses)&&map.new_caller_hypotheses.length===0);
 C("map-explicit-guardK",eq(map.guard_K,I.expected.conditions[5]));
 C("source-and-audit-still-uncompiled",idx.native_result===null&&idx.object===null&&idx.observed_axioms===null&&ar.native_result===null);

 C("eighteen-manual-topics",I.manual_topics.length===18);
 C("source-only",I.operations.native===0&&I.operations.author_replay===0&&I.operations.ancestor_replay===0&&I.operations.finite_search===0&&I.operations.original_intake===0&&I.operations.ref_mutation===0);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-r179-437-q14third-focused-tail-result-v1",status:failed.length?"FAIL_FOCUSED_TAIL":"PASS_FOCUSED_TAIL_SOURCE_ONLY",selected:{source:w.source.record,audit:w.audit.record},check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,reused_prefix:{record:F.prefix_result.record,count:508,replayed:false},original_error:F.first_error.record,inverse:{pairs:inv.pairs.length,stages,positions,complete_bodies:Object.keys(inv.pool).length},whole_checker_recovery_invocations:0,focused_tail_invocations:1,operations:I.operations,native_result:null,object:null,observed_axioms:null};
 } catch(error) {
  const failed=checks.filter(x=>!x.pass);
  return{schema:"p196-r179-437-q14third-focused-tail-error-v1",status:"ERROR_FOCUSED_TAIL_PARTIAL_RETAINED",error:String(error),stack:String(error.stack??""),check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,native_result:null};
 }
}