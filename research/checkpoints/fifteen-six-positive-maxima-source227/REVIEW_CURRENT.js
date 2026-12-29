function review227Current(files,carrier,handoff,readback,retained226,parserSource,H) {
 const p=new Function(parserSource)(),checks=[],norm=x=>JSON.stringify(p.normalizedNode(x));
 function small(x){const s=JSON.stringify(x);return s&&s.length>800?{whole_value:H.fingerprint(s)}:x;}
 function ck(label,a,b){const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({label,pass,actual:small(a),expected:small(b)});if(!pass)throw Object.assign(new Error(label),{checks});}
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode});
 ck("complete candidate29 bodies",Object.keys(files).length,29);
 ck("manifest29 exact paths",Object.keys(carrier.manifest).sort(),Object.keys(files).sort());
 ck("readback29 distinct paths",new Set(readback.members.map(x=>x.path)).size,29);
 for(const [path,body]of Object.entries(files)){
  ck("whole candidate body "+path,H.fingerprint(body),pin(carrier.manifest[path]));
  ck("saved complete readback "+path,pin(readback.members.find(x=>x.path===path)),pin(carrier.manifest[path]));
 }
 const names={core:"same_matched_six_fifteen_current_six_excludes_positive_maxima",parentCore:"same_matched_six_fifteen_current_six_reduction",wrapper:"same_low111_one_q_four_fifteen_six_positive_filter",parentWrapper:"same_low111_one_q_four_fifteen_six_future_filter"};
 const c=files["draft/OneEightLow111FifteenSixPositiveMaxima.lean"],ca=files["draft/OneEightLow111FifteenSixPositiveMaximaAudit.lean"],w=files["draft/OneEightLow111Q4FifteenSixPositiveFilter.lean"],wa=files["draft/OneEightLow111Q4FifteenSixPositiveFilterAudit.lean"],old=files["reference/OneEightLow111FifteenSixReduction.lean"],olda=files["reference/OneEightLow111FifteenSixReductionAudit.lean"],ow=files["reference/OneEightLow111Q4FifteenSixFutureFilter.lean"],owa=files["reference/OneEightLow111Q4FifteenSixFutureFilterAudit.lean"];
 for(const m of handoff.modules){
  ck("operative source "+m.module,H.fingerprint(files["draft/"+m.module+".lean"]),m.source);
  ck("operative audit "+m.module,H.fingerprint(files["draft/"+m.module+"Audit.lean"]),m.audit);
  ck("direct imports "+m.module,[...files["draft/"+m.module+".lean"].matchAll(/^import (.+)$/gm)].map(x=>x[1]),m.direct_imports);
 }
 const s={
 core:p.signature(c,names.core,"theorem"),coreAudit:p.signature(ca,"literal_"+names.core,"theorem"),
 parentCore:p.signature(old,names.parentCore,"theorem"),parentCoreAudit:p.signature(olda,"literal_"+names.parentCore,"theorem"),
 wrapper:p.signature(w,names.wrapper,"theorem"),wrapperAudit:p.signature(wa,"literal_"+names.wrapper,"theorem"),
 parentWrapper:p.signature(ow,names.parentWrapper,"theorem"),parentWrapperAudit:p.signature(owa,"literal_"+names.parentWrapper,"theorem")
 };
 for(const [key,arity]of [["core",18],["coreAudit",18],["wrapper",26],["wrapperAudit",26]])ck("complete arity "+key,s[key].groups.flatMap(x=>x.names).length,arity);
 for(const [name,a,b]of [["source18",s.core,s.parentCore],["literal18",s.coreAudit,s.parentCoreAudit],["source26",s.wrapper,s.parentWrapper],["literal26",s.wrapperAudit,s.parentWrapperAudit]]){
  ck(name+" binder-group count",a.groups.length,b.groups.length);
  a.groups.forEach((g,i)=>{ck(name+" original argument names "+i,g.names,b.groups[i].names);ck(name+" full argument type "+i,norm(p.parse(g.type)),norm(p.parse(b.groups[i].type)));});
 }
 const core=p.parse(s.core.result),clit=p.parse(s.coreAudit.result),wrapper=p.parse(s.wrapper.result),wlit=p.parse(s.wrapperAudit.result),oldw=p.parse(s.parentWrapper.result),oldwlit=p.parse(s.parentWrapperAudit.result);
 ck("core outer conjunction",core.op,"∧");ck("literal outer conjunction",clit.op,"∧");
 ck("complete source221 conclusion retained",norm(core.left),norm(p.parse(s.parentCore.result)));
 ck("complete literal221 conclusion retained",norm(clit.left),norm(p.parse(s.parentCoreAudit.result)));
 ck("complete new two-exclusion literal tail",norm(clit.right),norm(core.right));
 ck("exact U7Q9 and U8Q17 output",norm(core.right),norm(p.parse("(U (i+1)=7 → nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠9) ∧ (U (i+1)=8 → nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠17)")));
 ck("complete wrapper226 source parent retained",norm(wrapper.left),norm(oldw));
 ck("complete wrapper226 literal parent retained",norm(wlit.left),norm(oldwlit));
 ck("same named original Q4 guard",norm(wrapper.right.left),norm(oldw.right.left));
 ck("same literal original Q4 guard",norm(wlit.right.left),norm(oldwlit.right.left));
 ck("new wrapper exact predicate application",norm(wrapper.right.right),norm(p.parse("Q4FifteenSixPositiveFirstReturn P U W L (i+2)")));
 const selected=p.parse(p.signature(w,"Q4FifteenSixPositiveFirstReturn","def").body),oldSelected=p.parse(p.signature(ow,"Q4FifteenSixFutureFirstReturn","def").body);
 ck("SAME selected finish/base names",selected.names,oldSelected.names);
 ck("whole selected named parent retained",norm({...selected,body:selected.body.left}),norm(oldSelected));
 ck("whole selected literal parent retained",norm({...wlit.right.right,body:wlit.right.right.body.left}),norm(oldwlit.right.right));
 const appendix=p.parse("base=9 → U (finish+2)=15 → nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=6 → FifteenSixPositiveFutureFilter U L (finish+2)");
 ck("exact SAME selected three-guard appendix",norm(selected.body.right),norm(appendix));
 p.define("FifteenSixPositiveFutureFilter",w);p.define("FifteenSixFutureFilter",ow);p.define("SixElevenFutureSuccessorPorts",files["reference/SixElevenFutureSupport.lean"]);
 const expected={k:"op",op:"∧",left:oldwlit,right:{...oldwlit.right,right:{...oldwlit.right.right,body:{k:"op",op:"∧",left:oldwlit.right.right.body,right:appendix}}}};
 ck("complete175725-byte wrapper literal",norm(wlit),norm(expected));
 const filter=p.signature(w,"FifteenSixPositiveFutureFilter","def");
 ck("full narrowed ranges and prior future ports",norm(p.parse(filter.body)),norm(p.parse("FifteenSixFutureFilter U L i ∧ (U (i+1)=7 → nextColumns (nextColumns (nextColumns U L) L) L (i+1)=3 ∨ nextColumns (nextColumns (nextColumns U L) L) L (i+1)=4 ∨ nextColumns (nextColumns (nextColumns U L) L) L (i+1)=5 ∨ nextColumns (nextColumns (nextColumns U L) L) L (i+1)=8) ∧ (U (i+1)=8 → nextColumns (nextColumns (nextColumns U L) L) L (i+1)=12 ∨ nextColumns (nextColumns (nextColumns U L) L) L (i+1)=13 ∨ nextColumns (nextColumns (nextColumns U L) L) L (i+1)=14)")));
 for(const [label,sig,name]of [["core",s.coreAudit,names.core],["wrapper",s.wrapperAudit,names.wrapper]])ck(label+" literal exact fully applied proof",sig.body.trim().replace(/\s+/g," "),name+" "+sig.groups.flatMap(x=>x.names).join(" "));
 for(const [label,body,name]of [["core source",c,names.core],["core audit",ca,"literal_"+names.core],["wrapper source",w,names.wrapper],["wrapper audit",wa,"literal_"+names.wrapper]]){
  ck(label+" paired query commands",body.split("\n").filter(x=>x.trimStart().startsWith("#")),["#check "+name,"#print axioms "+name]);
  ck(label+" autoImplicit false",body.includes("set_option autoImplicit false"),true);
  ck(label+" async false",body.includes("set_option Elab.async false"),true);
  ck(label+" no unproved or native substitution",/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(body),false);
  ck(label+" no known unsupported tactic form",/\bby_contra\b|Nat\.strong_induction_on|rw\s*\[[^\]]*Nat\.reduceMod/.test(body),false);
 }
 for(const [path,sha]of [
 ["reference/OneEightLow111FifteenSixReduction.lean","bff3256ab85d94c2da1c5a9f1a82353955686a93"],
 ["reference/OneEightLow111FifteenSixReductionAudit.lean","7acbb5ebfc21aec0df12847ca0d23ff2a2be1f81"],
 ["reference/SixElevenFutureSupport.lean","4c498917fea8f1949c249ce2a4d710ea51549096"],
 ["reference/OneEightLow111Q4FifteenSixFutureFilter.lean","0100f4c2aac063ff0b756b2926a0dad1d73225eb"],
 ["reference/OneEightLow111Q4FifteenSixFutureFilterAudit.lean","173a0747ae14bb7029697d5f2eba2b197f7f5b2c"],
 ["reference/parent226/INDEPENDENT_SOURCE_REVIEW.json","7f76357b9be5ae932b059065a20f5b8b8aed4b3d"],
 ["reference/parent226/PEER_COMPLETE.json","cbfc94c949c8293b805e61a317203c13561b72eb"],
 ["reference/parent226/PEER_READBACK.json","60ce56214e4083c92827f5183759c3e9192cb8a4"],
 ["reference/accepted221/ROOT_COMPONENT_ADMISSION.json","11ba739b66d273f31272d9dc966af0ba9bb15923"]
 ])ck("exact existing source or authority "+path,H.fingerprint(files[path]).git_blob_sha1,sha);
 ck("whole reused226 peer main",files["reference/parent226/INDEPENDENT_SOURCE_REVIEW.json"],retained226.main);
 ck("whole reused226 peer descriptor",files["reference/parent226/PEER_COMPLETE.json"],retained226.descriptor);
 ck("whole reused226 peer readback",files["reference/parent226/PEER_READBACK.json"],retained226.readback);
 ck("whole defining Foundation source",H.fingerprint(files["reference/LychrelDigitSums.lean"]),pin(JSON.parse(files["reference/Foundation_SOURCE_BINDING.json"])));
 const outer=p.signature(files["reference/LychrelDigitSums.lean"],"next_column_overflow_outer","theorem");
 ck("head emission exact defining API",norm(p.parse(outer.result)),norm(p.parse("nextColumns q L 0 + 10 * carry q 1 = q 0 + 1")));
 const step=p.signature(files["reference/ActualAncestorPhaseClosure.lean"],"same_matched_ancestor_phase_step","theorem");
 ck("accepted matched-step arity11",step.groups.flatMap(x=>x.names).length,11);
 ck("exact SAME P U matched-step application",c.includes("same_matched_ancestor_phase_step P U W j nextBase\n      hP room hGrowP hPU (by omega) matched"),true);
 for(const name of ["row_bit","row_high","row_low","row_ng"])ck("exact accepted221 utility copy "+name,p.block(c,name,"theorem"),p.block(old,name,"theorem"));
 ck("exact new declaration inventory",p.declarationNames(c).map(x=>x.name),["row_bit","row_high","row_low","row_ng","head_ten_next_low_zero","seven_eight_maximum_forces_high111","low011_high111_not_small",names.core]);
 ck("exact wrapper declaration inventory",p.declarationNames(w).map(x=>x.name),["FifteenSixPositiveFutureFilter","Q4FifteenSixPositiveFirstReturn",names.wrapper]);
 for(const [label,condition]of [
 ["headU0=1 implies lowU1=0",c.includes("have uOne : U 0=1 := by omega")&&c.includes("change (U 0+0)/10=0")],
 ["room internally from terminal contradiction",c.includes("have terminal : W=j+1 := by omega")&&c.includes("have index : L-(j+1)=1 := by omega")&&c.includes("exact headLow")],
 ["nextU bound12 explicit",c.includes("have smallNext : U k≤12 := by")],
 ["three SAME ancestor alternatives",c.includes("⟨bNext,bound,_nextMatched,emission⟩ |\n        ⟨_lower,emission⟩ | ⟨_upper,emission⟩")],
 ["complete parent retained in core proof",c.includes("refine ⟨previous,?_,?_⟩")],
 ["SAME finish/base/data retained",w.includes("obtain ⟨finish,base,data⟩ := previous.2 qFour")&&w.includes("refine ⟨finish,base,data,?_⟩")],
 ["whole parent future ports retained",w.includes("have filtered := data.2 nine uFifteen qSix")&&w.includes("refine ⟨filtered,?_,?_⟩")],
 ["SAME base6 derived internally",w.includes("have baseSix : nextBase=6 := by omega")&&w.includes("simpa only [baseSix] using nextMatched")],
 ["exact18 core call",w.includes("P U W L m hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet qSix")],
 ["same m index restored",w.includes("rw [← indexM] at uFifteen qSix filtered")&&w.includes("simpa only [indexM] using narrowed")]
 ])ck(label,condition,true);
 const cleanup=JSON.parse(files["history/PREFREEZE_LOCAL_PORT_CLEANUP.json"]),before=files["history/INITIAL_CORE_UNUSED_PORT.lean"];
 ck("prefreeze original full source",H.fingerprint(before),cleanup.before);
 let forward=before;
 cleanup.operations.forEach((op,index)=>{ck("prefreeze forward occurrence "+index,forward.split(op.before).length-1,op.count);forward=forward.replace(op.before,op.after);});
 ck("four prefreeze spans yield current exact source",forward,c);
 let recovered=c;
 for(const op of [...cleanup.operations].reverse()){
  const at=op.offset_before;
  if(op.after==="")recovered=recovered.slice(0,at)+op.before+recovered.slice(at);
  else{ck("prefreeze inverse span "+op.label,recovered.slice(at,at+op.after.length),op.after);recovered=recovered.slice(0,at)+op.before+recovered.slice(at+op.after.length);}
 }
 ck("prefreeze exact complete inverse",recovered,before);
 const beforeSig=p.signature(before,names.core,"theorem");
 ck("prefreeze exact public arguments unchanged",beforeSig.groups,s.core.groups);
 ck("prefreeze exact public result unchanged",beforeSig.result,s.core.result);
 ck("no225 integration",/^import .*225|^import .*TripleNine.*Finite/m.test(c+"\n"+w),false);
 ck("no current native admission",handoff.native_admission,false);
 ck("no author or old suite action",handoff.execution.old_suite,0);
 return {schema:"p196-positive-maxima227-independent-current-source-comparisons-v1",status:"ALL_CURRENT_COMPARISONS_PASS_SOURCE_ONLY",checks,count:checks.length,failed:checks.filter(x=>!x.pass),source_edits:0,native:0,author143_suite_runs:0,old226_source_peer_suite_runs:0,parser_provenance:"Reviewer-owned bounded parser38203f19 reused; candidate TYPE_UTILITIES and author checker were not executed."};
}