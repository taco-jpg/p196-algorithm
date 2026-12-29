
function reviewQ18Independent(f,H,u){
 const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const norm=u.q18Compact,hand=JSON.parse(f.handoff),rec=JSON.parse(f.author_records),peer=JSON.parse(f.root217_peer);
 const names={core:"same_fifteen_nine_next_eighteen_impossible",audit:"literal_same_fifteen_nine_next_eighteen_impossible",wrapper:"same_low111_one_q_four_fifteen_next_not_eighteen",wrapper_audit:"literal_same_low111_one_q_four_fifteen_next_not_eighteen",parent_wrapper:"same_low111_one_q_four_fifteen_high_return_reduction",parent_wrapper_audit:"literal_same_low111_one_q_four_fifteen_high_return_reduction"};
 const s={};for(const [k,n]of Object.entries(names))s[k]=u.q18Sig(f[k],n,k==="audit"?names.core:k==="wrapper_audit"?names.wrapper:k==="parent_wrapper_audit"?names.parent_wrapper:undefined);
 const map={core:"OneEightLow111FifteenEighteenExclusion.lean",audit:"OneEightLow111FifteenEighteenExclusionAudit.lean",wrapper:"OneEightLow111Q4FifteenEighteenExclusion.lean",wrapper_audit:"OneEightLow111Q4FifteenEighteenExclusionAudit.lean"};
 for(const [k,path]of Object.entries(map)){
  const p=H.fingerprint(f[k]),e=hand.source_files[path];
  ck("whole candidate "+k,p.bytes===e.bytes&&p.sha256===e.sha256&&p.git_blob_sha1===e.git_blob_sha1);
  ck("strict source options "+k,/set_option autoImplicit false/.test(f[k])&&/set_option Elab.async false/.test(f[k]));
  const clean=f[k].replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms[^\n]*$/gm,"");
  ck("no proof escape "+k,!/\b(?:sorry|admit|axiom|unsafe)\b|native_decide|debug\.skipKernelTC/.test(clean));
  ck("one public endpoint "+k,(f[k].match(/^theorem /gm)||[]).length===1);
  const queries=f[k].split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  ck("paired exact queries "+k,queries.length===2&&queries[0]==="#check "+names[k]&&queries[1]==="#print axioms "+names[k]);
 }
 ck("core accepted imports",JSON.stringify([...f.core.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]))===JSON.stringify(["HeadTenTransientReflectedCarries","OneEightLow111FifteenNineRepeatLower"]));
 ck("wrapper separate pending imports",JSON.stringify([...f.wrapper.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]))===JSON.stringify(["OneEightLow111Q4FifteenHighReturnReduction","OneEightLow111FifteenEighteenExclusion"]));
 for(const [a,b,arity]of [["core","audit",18],["wrapper","wrapper_audit",26]]){
  ck("public/full literal arity "+a,s[a].args.length===arity&&s[b].args.length===arity);
  ck("public/full literal argument names "+a,JSON.stringify(s[a].args)===JSON.stringify(s[b].args));
  ck("binder group count "+a,s[a].binders.length===s[b].binders.length);
  s[a].binders.forEach((x,n)=>{
   const y=s[b].binders[n];ck("binder names "+a+" "+n,JSON.stringify(x.names)===JSON.stringify(y.names));
   if(a==="core"&&!x.names.includes("entry"))ck("complete literal binder "+a+" "+n,norm(x.type)===norm(y.type));
   if(a==="wrapper")ck("original full literal binder retained "+n,norm(y.raw)===norm(s.parent_wrapper_audit.binders[n].raw));
  });
 }
 const md=u.q18Sig(f.nineMatched,"Matched").body.replace(/\bA\b/g,"P").replace(/\bV\b/g,"W").replace(/\bbase\b/g,"6");
 const ed=u.q18Sig(f.accepted207,"FifteenNineEntry").body;
 ck("one exact entry Matched occurrence",ed.split("Matched P W i 6").length===2);
 const expanded=ed.replace("Matched P W i 6","("+md+")"),entry=s.audit.binders.find(x=>x.names.includes("entry")).type;
 ck("full18 literal entry expanded from actual definitions",norm(u.q18Outer(expanded))===norm(u.q18Outer(entry)));
 ck("full18 literal False result",norm(s.core.result)==="False"&&norm(s.audit.result)==="False");
 ck("core literal exact full application",s.audit.body.trim().startsWith(names.core+"\n")&&norm(s.audit.body)===norm(names.core+" "+s.core.args.join(" ")));
 ck("wrapper literal exact full application",norm(s.wrapper_audit.body)===norm(names.wrapper+" "+s.wrapper.args.join(" ")));
 ck("no opaque new aliases in literals",!/\b(?:FifteenNineEntry|Q4FifteenNoEighteenFirstReturn|Matched|UpperMismatch|LowerMismatch|FutureBoundary|OneEightLow111ExitPorts)\b/.test(f.audit+"\n"+f.wrapper_audit));
 ck("unchanged original26 public telescope",s.wrapper.groups.length===s.parent_wrapper.groups.length&&s.wrapper.groups.every((x,n)=>norm(x)===norm(s.parent_wrapper.groups[n])));
 const left=u.q18Split(s.wrapper.result,"∧"),aleft=u.q18Split(s.wrapper_audit.result,"∧");
 ck("entire original26 source parent retained",norm(u.q18Outer(left[0]))===norm(u.q18Outer(s.parent_wrapper.result)));
 ck("entire original26 literal parent retained",norm(u.q18Outer(aleft[0]))===norm(u.q18Outer(s.parent_wrapper_audit.result)));
 const oldLast=u.q18Split(s.parent_wrapper_audit.result,"∧")[1],oldImp=u.q18Split(oldLast,"→"),newImp=u.q18Split(aleft[1],"→");
 ck("same literal currentQ4 guard",norm(oldImp[0])===norm(newImp[0]));
 const oe=u.q18Exists(oldImp[1]),ne=u.q18Exists(newImp[1]);
 ck("same selected finish/base scope",oe.binders==="finish base"&&ne.binders===oe.binders);
 ck("complete selected literal parent prefix",norm(ne.body).startsWith(norm(oe.body)+" ∧"));
 const guard="(base=9 → U (finish+2)=15 → nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 → nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠18)";
 ck("only new literal Q18 appendix inside same witness",norm(ne.body).slice(norm(oe.body).length)===" ∧ "+norm(guard));
 const od=u.q18Sig(f.parent_wrapper,"Q4FifteenHighReducedFirstReturn").body,nd=u.q18Sig(f.wrapper,"Q4FifteenNoEighteenFirstReturn").body;
 ck("selected source parent prefix",norm(nd).startsWith(norm(od)+" ∧"));
 ck("same new source implication",norm(nd).slice(norm(od).length)===" ∧ "+norm(guard));
 const pc=names.parent_wrapper+" "+s.wrapper.args.join(" ");
 ck("full original26 parent call",norm(s.wrapper.body).includes(norm(pc)));
 ck("original whole parent value reused",s.wrapper.body.includes("refine ⟨previous,?_⟩"));
 ck("one selected parent witness obtained",(s.wrapper.body.match(/obtain ⟨finish,base,/g)||[]).length===1&&s.wrapper.body.includes(":= previous.2 qFour"));
 ck("same witness all parent fields forwarded",s.wrapper.body.includes("refine ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,\n    profiles,ports,notSeven,previousReturns,fifteenReturn,?_⟩"));
 const inlet=b=>{const p=b.indexOf("  let n := finish+1"),q=b.indexOf("  rw [← indexNext]",p);if(p<0||q<0)throw Error("Inlet span");return b.slice(p,q);};
 ck("exact inherited inlet derivation reused",inlet(s.wrapper.body)===inlet(s.parent_wrapper.body));
 ck("new generic18 full application",norm(s.wrapper.body).includes(norm(names.core+" P U W L m hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qEighteen")));
 ck("next index normalized before call",s.wrapper.body.includes("rw [← indexNext] at qEighteen")&&s.wrapper.body.includes("change Q (m+1)=18 at qEighteen"));
 for(const n of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"])ck("accepted207 private copy "+n,norm(u.q18Decl(f.core,n))===norm(u.q18Decl(f.accepted207,n)));
 for(const n of ["row_bit","initial_fifteen_nine_scalar"])ck("parent private copy "+n,norm(u.q18Decl(f.wrapper,n))===norm(u.q18Decl(f.parent_wrapper,n)));
 const original18=u.q18Sig(f.accepted207,"same_fifteen_nine_repeat_frame");
 ck("original18 context except new nextQ guard",s.core.groups.slice(0,-1).length===original18.groups.slice(0,-1).length&&s.core.groups.slice(0,-1).every((x,n)=>norm(x)===norm(original18.groups[n])));
 ck("room derived from SAME P head10",s.core.body.includes("room_after_nonhead P W i hP inside hP0 different"));
 ck("all actual high indices normalized",["change carry U (L-(i+1))=(U j+a)/10 at step","change carry T (L-(i+1))=(T j+b)/10 at step","change carry R (L-(i+1))=(R j+c)/10 at step"].every(x=>s.core.body.includes(x)));
 ck("matched6 supplier same P U witnesses",norm(s.core.body).includes(norm("same_matched_ancestor_phase_step P U W i 6 hP jInside hGrowP hPU (by decide) matched")));
 ck("upper-reflected supplier same successor j",norm(s.core.body).includes(norm("same_head_ten_upper_reflected_zero P U W L j hP hU hLW hGrowP hPU hP0 jInside upper")));
 ck("scalar retains its original u bound with safe name",u.q18Decl(f.core,"eighteen_scalar").includes("(_uBound : u≤18)"));
 const corr=JSON.parse(f.scope_correction);
 ck("prefreeze literal exact forward",f.initial_wrapper_audit.split(corr.before).length===2&&f.initial_wrapper_audit.replace(corr.before,corr.after)===f.wrapper_audit);
 ck("prefreeze literal exact inverse",f.wrapper_audit.split(corr.after).length===2&&f.wrapper_audit.replace(corr.after,corr.before)===f.initial_wrapper_audit);
 ck("correction unchanged byte count",H.fingerprint(f.initial_wrapper_audit).bytes===H.fingerprint(f.wrapper_audit).bytes);
 ck("source-only status retained",hand.status==="SOURCE_ONLY_UNCOMPILED"&&JSON.parse(f.author_report).status==="SOURCE_ONLY_UNCOMPILED");
 ck("author145 records authenticated without execution",rec.pass===145&&rec.fail===0&&rec.checks.length===145&&rec.checks.every(x=>x.pass===true));
 ck("genuine217 parent source matches",peer.wrapper.source.git_blob_sha1===H.fingerprint(f.parent_wrapper).git_blob_sha1&&peer.wrapper.audit.git_blob_sha1===H.fingerprint(f.parent_wrapper_audit).git_blob_sha1);
 ck("genuine217 review reused source-only",peer.current_comparisons.pass===131&&peer.current_comparisons.fail===0&&peer.manual_assessments.length===14&&peer.status==="PASS_SOURCE_ONLY_UNCOMPILED_NATIVE_REQUIRED");
 return {checks,signatures:s,expanded_core_entry:expanded,exact_new_guard:guard,old_literal_selected:oe,current_literal_selected:ne};
}
