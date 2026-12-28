function reviewQX16TwoObservationCorrection437(F,U){
 const checks=[],C=(name,ok,evidence)=>checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const hash=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 for(const [k,w]of Object.entries(F.whole))C("whole-"+k,same(hash(w),w.record));
 const priorInput=JSON.parse(F.whole.prior_input.body),A=JSON.parse(priorInput.author_package.input.body),R=JSON.parse(F.whole.prior_result.body),inv=JSON.parse(F.whole.inverse.body);
 C("one-prior412",R.check_count===412&&R.passed===410&&R.failed===2&&R.source_comparison_invocations===1);
 C("exact-two-prior-failures",JSON.stringify(R.checks.filter(x=>!x.pass).map(x=>x.name))===JSON.stringify(["map-whole-result-proof","row-filter-thirteen-parent-rows"]));
 C("retain410-results",R.checks.filter(x=>x.pass).length===410);
 C("corrected-main-uninvoked",F.corrected_main_invocations===0&&inv.corrected_main_invocations===0);
 const old=F.whole.old_checker,now=F.whole.corrected_checker;
 C("complete-two-checker-inverse",inv.counts.pairs===1&&inv.counts.stages===1&&inv.counts.positions===2&&inv.counts.whole_bodies===2&&inv.pool[old.record.computed_git_blob].body===old.body&&inv.pool[now.record.computed_git_blob].body===now.body);
 const ps=inv.pairs[0].stages[0].positions;
 let forward=old.body,reverse=now.body;
 for(const p of [...ps].sort((a,b)=>b.before_start-a.before_start)){
  C("before-span-"+p.before_start,old.body.slice(p.before_start,p.before_start+p.removed.length)===p.removed);
  forward=forward.slice(0,p.before_start)+p.inserted+forward.slice(p.before_start+p.removed.length);
 }
 for(const p of [...ps].sort((a,b)=>b.after_start-a.after_start)){
  C("after-span-"+p.after_start,now.body.slice(p.after_start,p.after_start+p.inserted.length)===p.inserted);
  reverse=reverse.slice(0,p.after_start)+p.removed+reverse.slice(p.after_start+p.inserted.length);
 }
 C("forward-whole",forward===now.body);C("reverse-whole",reverse===old.body);
 C("only-named-comparison-sites",ps.length===2&&ps[0].removed.startsWith("map.selected_public_result")&&ps[1].removed.startsWith("rowHelper.header"));
 const D=Function("return ("+priorInput.tools.declaration.body+")")(),X=Function("return ("+priorInput.tools.lexical.body+")")()();
 const eq=(a,b)=>X.strip(a).replace(/\s+/g,"")===X.strip(b).replace(/\s+/g,"");
 const get=k=>A.pool[A.roles[k]],src=get("source"),aud=get("audit"),map=JSON.parse(get("map").body);
 C("source-selected-unchanged",src.record.computed_git_blob==="cca26a7353e3a39979c17f6c5a93ea8585cbc731"&&same(src.record,R.selected.source));
 C("audit-selected-unchanged",aud.record.computed_git_blob==="7dc91438903b4b4c6c0dcf14234b14a2cf0d1eb9"&&same(aud.record,R.selected.audit));
 const d=D(src.body,A.endpoint),p=D(get("parent_source").body,A.parent_endpoint);
 C("map-result-byte-identical",map.selected_public_result===d.result);
 C("map-leading-by-only",/^by\s+/.test(map.exact_public_proof)&&map.exact_public_proof.replace(/^by\s+/,"")===d.proof);
 const project=(s,path)=>{for(const bit of path.split(".").filter(Boolean)){const a=X.split(X.strip(s),"∧");s=bit==="1"?a[0]:a.slice(1).join(" ∧ ");}return s;},apply=s=>X.split(X.strip(s),"→").slice(1).join(" → ");
 const common=apply(project(apply(project(apply(project(p.result,"1.1.1.2")),"2")),"2")),rows=X.split(X.strip(common),"∧")[7];
 const h=D(src.body,"q16_row"),scalar=h.header.slice(h.header.indexOf("(hRows :")+8,h.header.lastIndexOf(") (hQ"));
 const instantiated=scalar.replace(/\b([durqs])\b/g,"$1 (i+8)");
 C("exact-five-row-operands",d.proof.includes("q16_row (d (i+8)) (u (i+8)) (r (i+8))\n    (q (i+8)) (s (i+8)) hRows hQX"));
 C("whole-thirteen-instantiated-rows",eq(instantiated,rows));
 const sr=X.split(X.strip(instantiated),"∨"),pr=X.split(X.strip(rows),"∨");
 C("thirteen-each",sr.length===13&&pr.length===13);
 for(let n=0;n<13;n++)C("literal-instantiated-row-"+n,eq(sr[n],pr[n]));
 const resolved=["map-whole-result-proof","row-filter-thirteen-parent-rows"];
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-r179-zero-gap437-qx16-focused-source-correction-checks-v1",status:failed.length?"FAIL_FOCUSED_SOURCE_CORRECTION":"PASS_FOCUSED_REVIEWER_CORRECTION_NATIVE_PENDING",check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,resolves:resolved,reused_prior_passed:410,effective_original_observations:failed.length?410:412,full_source_comparison_invocations:1,focused_comparison_invocations:1,corrected_main_invocations:0,selected_source_correction:false,operations:{native:0,author_or_ancestor_replay:0,finite_search:0,original_request:0,actual_reader_or_decoder:0}};
}