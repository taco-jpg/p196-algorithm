
function reviewQ16Independent(f,H,u,e,q16Norm){
 const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const norm=x=>q16Norm(x,u),compact=u.q18Compact,outer=u.q18Outer;
 const hand=JSON.parse(f.handoff),readback=JSON.parse(f.readback),author=JSON.parse(f.author_records),report=JSON.parse(f.author_report);
 const names={core:"same_fifteen_nine_next_sixteen_first_return",audit:"literal_same_fifteen_nine_next_sixteen_first_return",wrapper:"same_low111_one_q_four_fifteen_remaining_high_return",wrapper_audit:"literal_same_low111_one_q_four_fifteen_remaining_high_return",parent_wrapper:"same_low111_one_q_four_fifteen_next_not_eighteen",parent_wrapper_audit:"literal_same_low111_one_q_four_fifteen_next_not_eighteen"};
 const paths={core:"OneEightLow111FifteenSixteenFirstReturn.lean",audit:"OneEightLow111FifteenSixteenFirstReturnAudit.lean",wrapper:"OneEightLow111Q4FifteenRemainingHighReturn.lean",wrapper_audit:"OneEightLow111Q4FifteenRemainingHighReturnAudit.lean"};
 const artifactPaths={author_report:"AUTHOR_SOURCE_REPORT.json",author_records:"CURRENT_AUTHOR_CHECKS_AND_FULL_INTERFACES.json",author_checker:"VERIFY_CURRENT_SOURCE.js",expansions:"LITERAL_DEFINITION_EXPANSIONS.json",literal_build:"WRAPPER_LITERAL_BUILD.json",assembly_history:"PREFREEZE_ASSEMBLY_SELECTOR_HISTORY.json",initial_core:"history/InitialAssembly.lean",author_recipe:"AUTHOR_DATA_INPUT_RECIPE.json"};
 for(const[k,p]of Object.entries({...paths,...artifactPaths})){
  const expected=(hand.source_files[p]||hand.artifacts[p]),fp=H.fingerprint(f[k]);
  ck("whole candidate body "+p,fp.bytes===expected.bytes&&fp.sha256===expected.sha256&&fp.git_blob_sha1===expected.git_blob_sha1);
  const rb=readback.files.find(x=>x.name===p);
  ck("saved candidate whole-read identity "+p,!!rb&&rb.whole_body_equal===true&&rb.bytes===fp.bytes&&rb.sha256===fp.sha256&&rb.git_blob_sha1===fp.git_blob_sha1);
 }
 const sig={};for(const[k,name]of Object.entries(names))sig[k]=u.q18Sig(f[k],name,k==="audit"?names.core:k==="wrapper_audit"?names.wrapper:k==="parent_wrapper_audit"?names.parent_wrapper:undefined);
 for(const[k,p]of Object.entries(paths)){
  const s=f[k],clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms[^\n]*$/gm,"");
  ck("strict options "+k,/set_option autoImplicit false/.test(s)&&/set_option Elab.async false/.test(s));
  ck("no proof escape "+k,!/\b(?:sorry|admit|axiom|unsafe)\b|native_decide|debug\.skipKernelTC/.test(clean));
  ck("one public theorem "+k,(s.match(/^theorem /gm)||[]).length===1);
  ck("no known unsupported tactic "+k,!/\bby_contra\b|Nat\.strong_induction_on|have cases\b|rcases cases\b/.test(clean));
  const q=s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  ck("exact paired queries "+k,q.length===2&&q[0]==="#check "+names[k]&&q[1]==="#print axioms "+names[k]);
 }
 ck("accepted-only two direct core imports",JSON.stringify([...f.core.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]))===JSON.stringify(["HeadTenTransientReflectedCarries","OneEightLow111FifteenNineRepeatLower"]));
 ck("pending wrapper imports explicit",JSON.stringify([...f.wrapper.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]))===JSON.stringify(["OneEightLow111Q4FifteenEighteenExclusion","OneEightLow111FifteenSixteenFirstReturn"]));
 ck("one exact core audit import",/^import OneEightLow111FifteenSixteenFirstReturn\n/.test(f.audit));
 ck("one exact wrapper audit import",/^import OneEightLow111Q4FifteenRemainingHighReturn\n/.test(f.wrapper_audit));
 for(const[k,n]of Object.entries({core:18,audit:18,wrapper:26,wrapper_audit:26}))ck("public/literal arity "+k,sig[k].args.length===n);
 const original18=u.q18Sig(f.accepted207,"same_fifteen_nine_repeat_frame");
 sig.core.groups.slice(0,-1).forEach((g,i)=>ck("unchanged original18 group "+i,compact(g)===compact(original18.groups[i])));
 for(const[k,old]of [["wrapper","parent_wrapper"],["wrapper_audit","parent_wrapper_audit"]]){
  ck("old26 same group count "+k,sig[k].groups.length===sig[old].groups.length);
  sig[k].groups.forEach((g,i)=>ck("unchanged26 group "+k+" "+i,compact(g)===compact(sig[old].groups[i])));
 }
 const defs=e.q16Definitions(f,u),entry=e.q16Expand("FifteenNineEntry P U W L i",defs,u),result=e.q16Expand(sig.core.result,defs,u);
 sig.core.binders.forEach((b,i)=>{
  const literal=sig.audit.binders[i];
  ck("generic18 literal binder "+b.names.join(" "),JSON.stringify(b.names)===JSON.stringify(literal.names)&&(b.names[0]==="entry"?norm(outer(entry.text))===norm(outer(literal.type)):compact(b.type)===compact(literal.type)));
 });
 ck("whole generic result expands exactly",norm(outer(result.text))===norm(outer(sig.audit.result)));
 const sourceParts=u.q18Split(sig.wrapper.result,"∧"),auditParts=u.q18Split(sig.wrapper_audit.result,"∧");
 ck("whole source parent left conjunct",compact(outer(sourceParts[0]))===compact(outer(sig.parent_wrapper.result)));
 ck("whole expanded audit parent left conjunct",compact(outer(auditParts[0]))===compact(outer(sig.parent_wrapper_audit.result)));
 const oldGuarded=u.q18Split(u.q18Split(sig.parent_wrapper_audit.result,"∧")[1],"→"),newGuarded=u.q18Split(auditParts[1],"→");
 ck("same outer Q4 guard",compact(oldGuarded[0])===compact(newGuarded[0]));
 const oldLit=u.q18Exists(oldGuarded[1]),newLit=u.q18Exists(newGuarded[1]);
 const oldNamed=u.q18Exists(u.q18Sig(f.parent_wrapper,"Q4FifteenNoEighteenFirstReturn").body),newNamed=u.q18Exists(u.q18Sig(f.wrapper,"Q4FifteenRemainingHighFirstReturn").body);
 function conjuncts(s){const out=[];let rest=s;for(let i=0;i<100;i++){try{const p=u.q18Split(rest,"∧");out.push(p[0]);rest=p[1];}catch(err){if(!String(err.message).startsWith("No top "))throw err;out.push(outer(rest));return out;}}throw Error("Conjunction bound");}
 const oldCs=conjuncts(oldNamed.body),newCs=conjuncts(newNamed.body),oldLCs=conjuncts(oldLit.body),newLCs=conjuncts(newLit.body);
 ck("same named selected finish/base",compact(oldNamed.binders)===compact(newNamed.binders));
 ck("same literal selected finish/base",compact(oldLit.binders)===compact(newLit.binders));
 ck("only one named selected appendix",oldCs.length===14&&newCs.length===15);
 ck("only one literal selected appendix",oldLCs.length===14&&newLCs.length===15);
 oldCs.forEach((v,i)=>ck("whole named selected field "+i,norm(outer(v))===norm(outer(newCs[i]))));
 oldLCs.forEach((v,i)=>ck("whole literal selected field "+i,norm(outer(v))===norm(outer(newLCs[i]))));
 const extra=e.q16Expand(newCs.at(-1),defs,u);
 ck("whole new SAME-index literal appendix",norm(outer(extra.text))===norm(outer(newLCs.at(-1))));
 ck("fresh internal run witnesses in full literal",/∃ runFinish runBase/.test(newLCs.at(-1))&&!/∃ finish base/.test(newLCs.at(-1)));
 const aliases=/\b(?:FifteenNineEntry|FifteenSixteenFirstReturn|UpperLow110High01Frame|UpperLow110High01ExitPorts|UpperLow110High01ReturnAt|HeadTenTransientStep|HeadTenTransient|UpperMismatch|LowerMismatch|Matched|Q4FifteenRemainingHighFirstReturn)\b/;
 for(const k of ["audit","wrapper_audit"])ck("literal custom predicates expanded "+k,!aliases.test(sig[k].binders.map(x=>x.type).join("\n")+"\n"+sig[k].result));
 for(const[k,target]of [["audit","core"],["wrapper_audit","wrapper"]]){
  const exact=names[target]+"\n    "+sig[k].args.join(" ");
  ck("complete exact applied literal endpoint "+k,compact(sig[k].body)===compact(exact));
 }
 const copies=[];
 for(const[name,from,key]of [...["row_bit","row_high","row_low","row_ng","room_after_nonhead"].map(n=>[n,"accepted207","core"]),["upper_transient_edge","q15core","core"],["row_bit","parent_wrapper","wrapper"],["initial_fifteen_nine_scalar","parent_wrapper","wrapper"]]){
  const a=u.q18Decl(f[key],name),b=u.q18Decl(f[from],name);
  ck("exact reused private body "+name+" from "+from,a===b);
  copies.push({name,current_module:key,reference:from,current:H.fingerprint(a),reference_body:H.fingerprint(b),exact:a===b});
 }
 const expectedGuard="base=9 → U (finish+2)=15 → nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 → nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=16 → FifteenSixteenFirstReturn P U W L (finish+2)";
 ck("exact existing guards plus next16 implication",norm(outer(newCs.at(-1)))===norm(expectedGuard));
 const orig= u.q18Sig(f.parent_wrapper,names.parent_wrapper),now=sig.wrapper;
 const sliceInlet=s=>s.slice(s.indexOf("  let n := finish+1"),s.indexOf("  rw [← indexNext]",s.indexOf("  let n := finish+1")));
 ck("exact inherited 1643-char SAME inlet derivation",sliceInlet(orig.body).length===1643&&sliceInlet(orig.body)===sliceInlet(now.body));
 ck("one old selected-exit destructure",now.body.split(":= previous.2 qFour").length===2);
 ck("full old tuple forwarded",now.body.includes("profiles,ports,notSeven,previousReturns,fifteenReturn,notEighteen,?_"));
 ck("new core applied at SAME local m",compact(now.body).includes(compact("same_fifteen_nine_next_sixteen_first_return P U W L m hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qSixteen")));
 const transition=u.q18Decl(f.core,"fifteen_sixteen_upper"),continued=u.q18Decl(f.core,"upper_high_t_continued_row"),finite=u.q18Decl(f.core,"upper_high_t_finite_return");
 ck("same matched6 phase supplier",compact(transition).includes(compact("same_matched_ancestor_phase_step P U W i 6 hP jInside hGrowP hPU (by decide) matched")));
 ck("initial scalar exact all six ports",u.q18Decl(f.core,"sixteen_scalar").includes("u=16 ∧ t=13 ∧ r=8 ∧ a=0 ∧ b=1 ∧ c=0"));
 ck("scalar modulo balances explicit",["t+20=2*u+1+a","r+20=2*t+1+b"].every(x=>u.q18Decl(f.core,"sixteen_scalar").includes(x)));
 ck("exact successor index normalization",transition.includes("have indexAfter : j+1=i+2 := by omega")&&transition.includes("rw [indexAfter] at cc"));
 ck("continued actual reflected R kept",continued.includes("have qActual : Q j=c")&&continued.includes("nextNine,tNine,rZero,qActual"));
 ck("existing first-positive supplier invoked once",finite.split("same_head_ten_transient_finite_positive_exit").length===2);
 ck("same existing finite witness destructured",finite.includes("obtain ⟨finish,after,room,atExit,states,steps⟩ := original"));
 ck("supported strong recursor",finite.includes("induction s using Nat.strongRecOn with\n    | ind s ih =>"));
 ck("transport only saved interval",finite.includes("steps prev prevAfter (by omega)")&&finite.includes("ih prev prevLess prevAfter prevBefore"));
 ck("strict backward R-cut range",finite.includes("∀ s,k≤s → s<finish → carry R (L-(s+1))=0"));
 ck("strict Q0 range in literal contract",u.q18Sig(f.core,"UpperLow110High01ReturnAt").body.includes("∀ s,k<s → s<finish → Q s=0"));
 ck("full states steps forwarded",finite.includes("matched,upper,emission,states,steps,"));
 ck("extra room derived not a caller premise",finite.includes("room_after_nonhead P W (finish+1) hP room hP0 different"));
 ck("actual two-way R-cut endpoint implications",u.q18Sig(f.core,"UpperLow110High01ExitPorts").body.includes("(carry R (L-j)=0 → base≤7) ∧")&&u.q18Sig(f.core,"UpperLow110High01ExitPorts").body.includes("(carry R (L-j)=1 → 7≤base)"));
 const hist=JSON.parse(f.assembly_history);
 ck("preserved initial assembly exact forward",f.initial_core.split(hist.before).length===2&&f.initial_core.replace(hist.before,hist.after)===f.core);
 ck("preserved initial assembly exact inverse",f.core.split(hist.after).length===2&&f.core.replace(hist.after,hist.before)===f.initial_core);
 ck("author164 records authenticated without execution",author.pass===164&&author.fail===0&&author.checks.length===164&&author.checks.every(x=>x.pass===true));
 ck("source-only status retained",hand.status==="SOURCE_ONLY_UNCOMPILED"&&report.status==="SOURCE_ONLY_UNCOMPILED"&&readback.native===0);
 const pp=JSON.parse(f.parent_peer_main);
 ck("current Q18 genuine peer matches parent source",pp.candidate.sources.wrapper.git_blob_sha1===H.fingerprint(f.parent_wrapper).git_blob_sha1&&pp.candidate.sources.wrapper_audit.git_blob_sha1===H.fingerprint(f.parent_wrapper_audit).git_blob_sha1);
 ck("Q18 current independent145/14 authority reused",pp.current_evidence.new_independent_comparisons_pass===145&&pp.current_evidence.new_independent_comparisons_fail===0&&pp.current_evidence.proof_type_assessments===14);
 return {checks,signatures:sig,definitions:defs,expanded_entry:entry,expanded_result:result,expanded_appendix:extra,old_named_fields:oldCs,current_named_fields:newCs,old_literal_fields:oldLCs,current_literal_fields:newLCs,copied_helpers:copies};
}
