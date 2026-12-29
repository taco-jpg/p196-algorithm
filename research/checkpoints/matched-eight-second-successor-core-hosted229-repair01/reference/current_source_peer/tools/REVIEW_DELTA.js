function review229Repair(original,current,audit,prior,delta,hook,H,U) {
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const fp=x=>H.fingerprint(x),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const before=delta.replacement.before,after=delta.replacement.after;
 const count=(s,x)=>s.split(x).length-1;
 add("original-full-pin",same(fp(original),delta.original_failed_source),fp(original));
 add("current-full-pin",same(fp(current),delta.current_source),fp(current));
 add("unchanged-full-audit-pin",same(fp(audit),delta.unchanged_full_audit),fp(audit));
 add("prior-reviewed-original-pin",same(prior.candidate.source,fp(original)),prior.candidate.source);
 add("prior-reviewed-audit-pin",same(prior.candidate.audit,fp(audit)),prior.candidate.audit);
 add("one-old-span",count(original,before)===1,count(original,before));
 add("one-new-span",count(current,after)===1,count(current,after));
 add("forward-whole",original.replace(before,after)===current,"entire source equality");
 add("inverse-whole",current.replace(after,before)===original,"entire original source recovered");
 add("byte-delta",fp(current).bytes-fp(original).bytes===68,fp(current).bytes-fp(original).bytes);
 const a=U.decls(original),b=U.decls(current);
 add("same-declaration-inventory",same(a.map(d=>[d.name,d.kind,d.private]),b.map(d=>[d.name,d.kind,d.private])),a.map(d=>d.name));
 for(let i=0;i<a.length;i++){
  add("header:"+a[i].name,a[i].header===b[i].header,H.fingerprint(b[i].header));
  if(a[i].name!=="same_matched_eight_nine_low011_second_support")
   add("other-complete-body:"+a[i].name,a[i].block===b[i].block,H.fingerprint(b[i].block));
  else add("only-local-proof-delta",a[i].body.replace(before.trimStart(),after.trimStart())===b[i].body||a[i].body.replace(before,after)===b[i].body,H.fingerprint(b[i].body));
 }
 const ps=b.filter(d=>d.kind==="theorem"&&!d.private);
 add("full-public-arities",same(ps.map(d=>U.telescope(d.header).args.length),[17,18]),ps.map(d=>U.telescope(d.header).args));
 const imports=s=>Array.from(s.matchAll(/^import .+$/gm),m=>m[0]);
 const query=s=>Array.from(s.matchAll(/^#(?:check|print axioms) .+$/gm),m=>m[0]);
 add("imports-exact",same(imports(original),imports(current)),imports(current));
 add("source-queries-exact",same(query(original),query(current))&&query(current).length===4,query(current));
 add("full-audit-four-queries",query(audit).length===4,query(audit));
 add("unchanged-options",same(Array.from(original.matchAll(/^set_option .+$/gm),m=>m[0]),Array.from(current.matchAll(/^set_option .+$/gm),m=>m[0])),"no linter or option change");
 for(const s of ["let R := nextColumns T L","let Q := nextColumns R L","let j := i+1","let c := carry R (L-(j+1))","let oldC := carry R (L-(i+1))","have highR : (R j+c)/10=oldC := by","have currentQ : Q i=1+oldC := by"])
  add("exact-local-interface:"+s,current.includes(s)&&original.includes(s),s);
 const physical=b.find(d=>d.name==="MatchedEightNextRows");
 add("exact-target-field",physical.body.trimEnd().endsWith("Q i=1+(R j+c)/10"),physical.body.trim().split("\n").slice(-1)[0]);
 add("proof-change-is-conversion-and-equality",after==="      highU,highT,by\n        change Q i=1+(R j+c)/10\n        rw [highR]\n        exact currentQ⟩",after);
 add("actual-failure-label",hook.label==="01_OneEightLow111MatchedEightSecondSuccessor_compile"&&hook.returncode===1&&hook.status==="FAILED_ACTUAL_STAGE",hook.label);
 add("actual-error-context",hook.log_excerpt.includes(".lean:243:21: error: omega could not prove the goal:")&&hook.log_excerpt.includes("nextColumns (nextColumns U L) L (i + 1)")&&hook.log_excerpt.includes("sorryAx"),"actual failed elaboration retained; no admission");
 add("hook-read-complete",hook.source_log_bytes_read===2278&&hook.source_log_bytes_total===2278&&hook.excerpt_truncated===false,{read:hook.source_log_bytes_read,total:hook.source_log_bytes_total,rendered_bytes:fp(hook.log_excerpt).bytes});
 add("leaf-only-cost",hook.charge_scope==="closed_leaf_stage"&&hook.stage_elapsed_seconds==="158.302853161"&&delta.original_native.whole_wrapper_cost===null&&delta.original_native.leaf_not_added_as_whole===true,"whole wrapper pending, no cost addition");
 add("prior-suite-not-rerun",prior.current_data.count===158&&prior.manual_assessments.length===18,{retained:158,assessments:18,rerun:0});
 return {schema:"p196-independent229-proof-delta-review-data-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAILED",comparisons:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,native:0,prior158_rerun:0,old_suites:0};
}
