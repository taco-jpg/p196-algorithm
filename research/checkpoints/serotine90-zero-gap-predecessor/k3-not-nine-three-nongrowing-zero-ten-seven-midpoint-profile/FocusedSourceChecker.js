function verifySevenMidpointFocusedCorrection437(I,U){
 const observations=[],add=(n,p)=>observations.push({name:n,pass:!!p});
 const id=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const C=I.correction,R=JSON.parse(C.first_result.body),S=I.source.body;
 add("selected-source-unchanged",id(I.source).computed_git_blob==="b7444618fa2cb2dcdd828c64f67d4364fd47b044"&&eq(id(I.source),I.source.record));
 add("selected-audit-unchanged",id(I.audit).computed_git_blob==="257e7821cab3a599f70b9fd5518ddf78d8effb82"&&eq(id(I.audit),I.audit.record));
 add("first155-retained",eq(id(C.first_result),C.first_result.record)&&R.check_count===155&&R.passed===154&&R.failed.length===1&&R.failed[0].name==="no-new-induction-or-find");
 add("checker-whole-identities",eq(id(C.before),C.before.record)&&eq(id(C.after),C.after.record));
 const sp=C.span;
 add("one-exact-predicate-change",C.before.body.slice(sp.offset_utf16,sp.offset_utf16+sp.before.length)===sp.before&&C.before.body.slice(0,sp.offset_utf16)+sp.after+C.before.body.slice(sp.offset_utf16+sp.before.length)===C.after.body&&sp.before.replace(".test(S)",".test(code)")===sp.after);
 add("reverse-exact",C.after.body.slice(0,sp.offset_utf16)+sp.before+C.after.body.slice(sp.offset_utf16+sp.after.length)===C.before.body);
 const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("failed-original-observation-resolved",/\binduction\b/.test(S)&&!/\b(induction|strongRecOn|Nat\.find)\b/.test(code));
 add("all-other-original-observations-reused",R.observations.filter(x=>x.name!=="no-new-induction-or-find").length===154&&R.observations.filter(x=>x.name!=="no-new-induction-or-find").every(x=>x.pass));
 add("corrected-main-uninvoked",C.corrected_whole_invocations===0);
 return {schema:"p196.seven-midpoint.focused-comparison.v1",status:observations.every(x=>x.pass)?"PASS":"FAIL",check_count:observations.length,passed:observations.filter(x=>x.pass).length,observations,effective_original_count:155,qualification:"Only the failed source-comment observer and exact correction are assessed. The whole comparison is not repeated; no Lean/native execution."};
}