function checkQ14ThirdLexicalCorrection179(I,first,V,U){
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass});
 const rec=s=>U.rawIdentity(U.utf8Encode(s)),same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.computed_git_blob===(b.computed_git_blob||b.git_blob);
 const S=I.pool[I.refs.source].body,A=I.pool[I.refs.audit].body;
 const doc="/-! SOURCE_ONLY_UNCOMPILED. Complete original63–69 applications; axiom query unrun. -/";
 const re=/\b(sorry|admit|axiom|unsafe|native_decide)\b/g;
 const sm=[...S.matchAll(re)],am=[...A.matchAll(re)],start=A.indexOf(doc);
 add("Frozen first outcome preserved",first.count===246&&first.checks.filter(x=>x.pass).length===245&&first.failures.length===1&&first.failures[0].name==="No unproved terms");
 add("Selected source and audit unchanged",same(rec(S),I.selected.source)&&same(rec(A),I.selected.audit)&&I.source_changes_after_first_pair===0);
 add("Only one exact documentation comment",start>=0&&A.indexOf(doc,start+1)<0&&doc.startsWith("/-!")&&doc.endsWith("-/"));
 add("Raw matches are documentation only",sm.length===0&&am.length===1&&am[0][0]==="axiom"&&am[0].index>=start&&am[0].index+5<=start+doc.length);
 add("No forbidden proof token after pinned comment exclusion",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S+A.replace(doc,"")));
 const before=V.pool[V.before.computed_git_blob].body,after=V.pool[V.after.computed_git_blob].body,p=V.position;
 add("Correction whole-body identities",same(rec(before),V.before)&&same(rec(after),V.after));
 const forward=before.slice(0,p.before_start)+p.inserted+before.slice(p.before_start+p.removed.length);
 const backward=after.slice(0,p.after_start)+p.removed+after.slice(p.after_start+p.inserted.length);
 add("Single exact correction forward and inverse",before.slice(p.before_start,p.before_start+p.removed.length)===p.removed&&after.slice(p.after_start,p.after_start+p.inserted.length)===p.inserted&&forward===after&&backward===before&&V.counts.positions===1);
 add("Correction changes only the named lexical observation",p.removed.includes('add("No unproved terms"')&&p.inserted.includes('add("No unproved terms"')&&p.inserted.includes('A.split(documentation).length===2')&&p.inserted.includes('S+A.replace(documentation,"")'));
 add("No full replay or native claim",V.full_comparison_replays===0&&V.corrected_main_invocations===0&&V.source_edits===0&&I.native_result===null&&I.object===null&&I.observed_axioms===null);
 return{schema:"p196-r179-q14-third-focused-lexical-correction-v1",status:C.every(c=>c.pass)?"PASS_FOCUSED_SOURCE_ONLY":"FAIL_FOCUSED",count:C.length,checks:C,failures:C.filter(c=>!c.pass),first_result_preserved:true,effective_original_observations:246,original_first_pass:245,corrected_observations:1,source_changes:0,full_replay:0,corrected_main_invocations:0,native_result:null,object:null,observed_axioms:null,qualification:"Only the failed lexical observation and exact one-span correction were checked. The original245 passing observations are reused, not rerun. No Lean compilation."};
}
