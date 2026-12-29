function review233(files,carrier,descriptor,readback,H,U,S,comparisons,actualParent) {
 const checks=[]; const add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const fp=x=>H.fingerprint(x);
 const sn="draft/OneEightLow111SmallThreeTripleNineExit.lean",an="draft/OneEightLow111SmallThreeTripleNineExitAudit.lean";
 const src=files[sn],audit=files[an],ds=U.decls(src),ad=U.decls(audit),by=Object.fromEntries(ds.map(d=>[d.name,d]));
 const parent=files["reference/OneEightLow111SmallSurvivorSuccessor.lean"],pd=U.decls(parent),pb=Object.fromEntries(pd.map(d=>[d.name,d]));
 const sd=U.decls(files["reference/OneEightLow111ZeroNineFiniteRun.lean.txt"]),sb=Object.fromEntries(sd.map(d=>[d.name,d]));
 const imports=x=>Array.from(x.matchAll(/^import\s+([^\n]+)$/gm),m=>m[1].trim());
 const queries=x=>Array.from(x.matchAll(/^#(check|print axioms)\s+([^\n]+)$/gm),m=>[m[1],m[2].trim()]);
 const publicNames=["same_three_six_low011_has_finite_first_high_exit","same_matched_three_low_four_zero_or_high_support","same_small_low110_three_four_first_exit"];
 const literalNames=publicNames.map(n=>"literal_"+n);
 add("whole-source-pin",fp(src).git_blob_sha1==="0994566716530685da18544a5446570ba1fc4d30",fp(src));
 add("whole-audit-pin",fp(audit).git_blob_sha1==="a26828e8ae2eed004c2ffd0274a83239d8b84eca",fp(audit));
 add("carrier-body-count",Object.keys(files).length===27&&carrier.body_count===27,Object.keys(files).length);
 add("whole-readback-count",readback.whole_bodies.length===27,readback.whole_bodies.length);
 for(const row of readback.whole_bodies) add("whole-body:"+row.path,typeof files[row.path]==="string"&&same(fp(files[row.path]),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode}),{expected:row,actual:typeof files[row.path]==="string"?fp(files[row.path]):null});
 add("sole-project-import",same(imports(src),["OneEightLow111SmallSurvivorSuccessor"]),imports(src));
 add("audit-sole-project-import",same(imports(audit),["OneEightLow111SmallThreeTripleNineExit"]),imports(audit));
 add("exact-public-inventory",same(ds.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),publicNames),publicNames);
 add("exact-literal-inventory",same(ad.filter(d=>d.kind==="theorem").map(d=>d.name),literalNames),literalNames);
 add("source-query-inventory",same(queries(src),publicNames.flatMap(n=>[["check",n],["print axioms",n]])),queries(src));
 add("literal-query-inventory",same(queries(audit),literalNames.flatMap(n=>[["check",n],["print axioms",n]])),queries(audit));
 for(const [name,text] of [["source",src],["audit",audit]]) {
  add(name+":autoImplicit-false",text.includes("set_option autoImplicit false"),"exact option");
  add(name+":async-false",text.includes("set_option Elab.async false"),"exact option");
  add(name+":no-proof-placeholder",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms.*$/gm,"")),"source text scan only");
 }
 const helpers=JSON.parse(files["EXACT_HELPER_REUSE.json"]);
 add("helper-reuse-six",helpers.length===6&&helpers.every(r=>r.new_math_credit===0),helpers.map(r=>r.name));
 for(const h of helpers) {
  const orig=h.name==="room_after_nonhead"?sb[h.name]:pb[h.name];
  add("helper-whole-block:"+h.name,!!orig&&by[h.name].block.trim()===orig.block.trim(),{current:fp(by[h.name].block.trim()),origin:fp(orig.block.trim())});
  add("helper-record:"+h.name,by[h.name].block.trim()===h.body.trim(),h.origin);
 }
 add("parent-source-actual",parent===actualParent.source.raw,actualParent.source.pin);
 add("parent-audit-actual",files["reference/OneEightLow111SmallSurvivorSuccessorAudit.lean"]===actualParent.audit.raw,actualParent.audit.pin);
 add("parent-actual-admission",fp(actualParent.admission.raw).git_blob_sha1==="90c0e2b005f8568e6dbef48e29d0daeea483b4d5",actualParent.admission.pin);
 add("parent-actual-source-repair-pin",fp(parent).git_blob_sha1==="1a17abdd414655d401c1c4517140ec49e3f2457f",fp(parent));
 const old=JSON.parse(files["DEPENDENCY_STATUS.json"]);
 add("pending-history-retained",old.accepted_object===null&&old.actual_parent_object===null&&old.repair_native==="NOT_STARTED_LAST_REPORTED_BY_CAP","historical preparation status; external actual admission joined separately");
 const parentHeader=S.binders(pb.same_small_low110_surviving_next_support.header);
 const compNames=comparisons.map(c=>c.name);
 add("retained-current-literal-comparison-inventory",same(compNames,publicNames),compNames);
 for(const [i,name] of publicNames.entries()) {
  const d=by[name],a=ad.find(x=>x.name===literalNames[i]),h=S.binders(d.header),ah=S.binders(a.header),c=comparisons[i];
  add("arity:"+name,h.args.length===17&&ah.args.length===17,{source:h.args,literal:ah.args});
  add("retained-source-result:"+name,h.result===c.source_result,{sha:fp(h.result)});
  add("retained-literal-result:"+name,ah.result===c.literal_result,{sha:fp(ah.result)});
  add("retained-source-args:"+name,same(h.args,c.source_args),h.args);
  add("retained-literal-args:"+name,same(ah.args,c.literal_args),ah.args);
  const flat=g=>g.groups.flatMap(x=>x.names.map(n=>({name:n,type:x.type})));
  const hb=flat(h),ab=flat(ah);
  for(let j=0;j<17;j++) {
   const z=c.binders[j];
   add("full-binder:"+name+":"+j,z.name===hb[j].name&&z.literal_name===ab[j].name&&z.source_type===hb[j].type&&z.literal_type===ab[j].type&&z.pass&&same(z.source_ast,z.literal_ast),{name:hb[j].name,type:hb[j].type,retained_current_comparison:true});
  }
  add("full-conclusion:"+name,c.result.pass&&same(c.result.source_ast,c.result.literal_ast)&&c.result.literal_expansions.length===0,{expansions:c.result.source_expansions,retained_current_comparison:true});
  add("literal-direct-application:"+name,a.body.trim()==="by\n  exact "+name+" "+h.args.join(" "),a.body);
  const ph=flat(parentHeader);
  add("same-original-first16:"+name,hb.slice(0,16).every((x,j)=>x.name===ph[j].name&&x.type.replace(/\s+/g,"")===ph[j].type.replace(/\s+/g,"")),hb.slice(0,16));
 }
 const root=by.same_small_low110_three_four_first_exit,rootHead=S.binders(root.header);
 add("whole-original17-telescope",same(rootHead.groups,parentHeader.groups),rootHead.groups);
 const expanded=S.expanded(rootHead.result).ast,expandedParent=S.expanded(parentHeader.result).ast;
 add("whole-parent-result-left",expanded.op==="∧"&&same(expanded.left,expandedParent),{parent_result:parentHeader.result,new_result:rootHead.result});
 add("one-parent-application",(root.body.match(/same_small_low110_surviving_next_support/g)||[]).length===1,"exact existing supplier once");
 add("parent-retained-before-destructure",root.body.includes("have retained := previous")&&root.body.includes(":= retained")&&root.body.includes("refine ⟨previous,?_⟩"),"same previous result, no reconstruction");
 add("same-selected-j",root.body.includes("let j := i+1")&&root.body.includes("FourMatchedThreeLow011Entry P U W L j")&&root.body.includes("same_matched_three_low_four_zero_or_high_support P U W L j"),"same i+1");
 add("only-original-guard",rootHead.result.includes("L i=3 →")&&rootHead.result.includes("U (i+1)=4 →"),rootHead.result);
 const finite=by.ThreeSixFirstHighExit.body,high=by.ThreeSixHighExit.body,state=by.ThreeSixRunState.body,step=by.three_six_run_step.body,ind=by.same_three_six_low011_has_finite_first_high_exit.body;
 for(const [id,needle] of [["finish-start-inclusive","start≤finish"],["strict-finish-room","finish+2<W"],["full-states","∀ s,start≤s → s≤finish → ThreeSixRunState"],["later-nine-strict","∀ s,start<s → s≤finish → U s=9"],["full-edges","∀ s,start≤s → s<finish → ThreeSixNineEdge"],["same-high-exit","ThreeSixHighExit P U W L finish"]]) add(id,finite.includes(needle),needle);
 add("low011-run",state.includes("carry U i=0 ∧ carry T i=1 ∧ carry R i=1"),"actual incoming carries");
 add("reflected101-run",state.includes("carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=0")&&state.includes("carry R (L-(i+1))=1"),"actual reflected carries");
 add("four-or-nine-run",state.includes("(U i=4 ∨ U i=9)")&&state.includes("T i=9 ∧ R i=9")&&state.includes("Q i=0"),"first four allowed");
 add("base3-upper13-retained",high.includes("UpperMismatch P W j ∧ U j=13"),"upper high exit retained");
 add("base3-matched9-retained",high.includes("Matched P W j 9 ∧ U j=12"),"matched high exit retained");
 add("base6-range-retained",high.includes("6≤nextBase ∧ nextBase≤8")&&high.includes("U j=6+nextBase"),"all bases 6..8 retained");
 add("actual-high-bits-free",high.includes("a≤1 ∧ b≤1 ∧ c≤1"),"no fixed next a,b,c");
 add("all-three-high-equations",high.includes("(U j+a)/10=1 ∧ (T j+b)/10=0 ∧ (R j+c)/10=1"),"physical quotient cuts");
 add("two-room-calls",(step.match(/room_after_nonhead/g)||[]).length===2,"room before phase and after high exit");
 add("same-phase-call",step.includes("same_matched_ancestor_phase_step P U W i base")&&step.includes("hP room hGrowP hPU (by omega) matched"),"exact accepted eleven-argument API");
 add("strict-finite-measure",ind.includes("induction fuel using Nat.strongRecOn")&&ind.includes("W-(k+1)<fuel")&&ind.includes("ih (W-(k+1)) smaller (k+1) rfl next"),"W-k strictly decreases");
 add("immediate-exit-retained",ind.includes("⟨k,Nat.le_refl k,room"),"finish=start");
 add("whole-current-state-retained",ind.includes("have retainedCurrent := current"),"no destruction/reuse hazard");
 const four=by.FourMatchedThreeZeroOrHighSupport.body;
 add("all-inlet-q-choices",four.includes("(Q i=0 ∨ Q i=15 ∨ Q i=16 ∨ Q i=17 ∨ Q i=18)"),"five choices retained");
 add("only-zero-finite",four.includes("Q i=0 →")&&four.includes("ThreeSixFirstHighExit P U W L i"),"no claim on other branches");
 add("source-only-status",descriptor.status==="SOURCE_ONLY_UNCOMPILED"&&descriptor.native_admission===null,"no native inference");
 return {schema:"p196-independent-source-review-data-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"REVIEWER_CHECK_FAILURE",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,execution:{candidate_author_suite:0,native:0,provider_replay:0,old_suite:0,environment_probe:0,ref_mutation:0},comparison_provenance:"51 full binders and three complete result AST comparisons were computed once in the current independent review; this checker binds their retained exact source/literal strings and outputs, without running author176."};
}
