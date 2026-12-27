function reviewHigh17ThirdContinuation(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const checks=[],ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});};
 for(const x of input.files)U.exactPin(x.raw,x.pin,x.role);
 const by=n=>{const f=input.files.find(x=>x.role===n);if(!f)throw Error(n);return f.raw;};
 const specifications=[
 ["physical","physical_input","high_seventeen_double_zero_initial_growth",[7,8,8]],
 ["actual_initial","actual_initial_input","actual_high_seventeen_double_zero_initial_growth",[7,7,7]],
 ["actual_next","actual_next_input","actual_high_seventeen_double_zero_next_profiles",[7,7,7,7]],
 ["matched_third","matched_third_input","high_seventeen_double_zero_matched_third_column",[30,31]]
 ];
 for(const [role,ir,endpoint,arities] of specifications){
  const src=by(role+"_source"),audit=by(role+"_audit"),bi=JSON.parse(by(ir)),meta=JSON.parse(by(role+"_metadata"));
  const added="\n"+bi.declaration+"\n#print axioms "+endpoint+"\n";
  const prelude=(bi.extraImports||[]).map(x=>"import "+x+"\n").join("");
  ok(src===prelude+bi.parentSource.raw.replace("\nend "+bi.module+"\n",added+"\nend "+bi.module+"\n"),role+" exact complete additive source inverse");
  ok(audit.startsWith(bi.parentAudit.raw),role+" whole parent audit prefix");
  const ns=[...src.matchAll(/^theorem\s+(\S+)/gm)].map(x=>x[1]);
  const sigs=ns.map(n=>U.signature(src,n));
  ok(JSON.stringify(sigs.map(s=>s.names.length))===JSON.stringify(arities),role+" all public arities");
  for(let i=0;i<ns.length;i++){
   ok(audit.includes(ns[i]+" "+sigs[i].names.join(" ")),role+" fully applied public audit "+ns[i]);
   ok(meta.endpoints[i].header===sigs[i].header,role+" exact metadata statement "+ns[i]);
  }
  ok(!/\b(sorry|admit|native_decide|axiom|unsafe|by_contra)\b/.test(src.replace(/^#print axioms.*$/gm,"")),role+" no proof escape");
 }
 const a=by("actual_next_source"),an=U.signature(a,"actual_high_seventeen_double_zero_next_profiles");
 ok(JSON.stringify(an.names)===JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix"]),"actual next keeps original seven callers");
 ok(an.returnType.includes("13≤W"),"actual next derives width thirteen in conclusion");
 ok(a.includes("ThreeGrowingNineSmallFollowing.three_growing_nine_small_following"),"actual next calls exact full26 supplier");
 ok(a.includes("actual_high_seventeen_double_zero_restrictions"),"actual next retains same palindrome consequence");
 ok(a.includes("actual_high_seventeen_double_zero_initial_growth"),"actual next uses same exposed three growth chain");
 const m=by("matched_third_source"),ms=U.signature(m,"high_seventeen_double_zero_matched_third_column"),old=U.signature(m,"high_seventeen_double_zero_matched_two_column");
 ok(JSON.stringify(ms.names)===JSON.stringify([...old.names,"hThird"]),"matched third retains original30 plus one stated third-value premise");
 ok(ms.binderText.includes("(hRoom : i+2<N)"),"matched third explicit required room");
 ok(ms.returnType.includes("f (i+2)=1 ∨ f (i+2)=9"),"matched third excludes zero");
 for(const q of ["M","K","J","C","B"])ok(m.includes("+9 at h"+q+"Third"),"full third-bound normalization "+q);
 ok(m.includes("hBNextFourteen"),"prior B14 retained without bound shadow");
 for(const p of ["k (i+2)=9 ∧ j (i+2)=0 ∧ c (i+2)=1 ∧ b (i+2)=4","k (i+2)=10 ∧ j (i+2)=2 ∧ c (i+2)=4 ∧ b (i+2)=9","k (i+2)=11 ∧ j (i+2)=4 ∧ c (i+2)=9 ∧ b (i+2)=9"])ok(ms.returnType.includes(p),"correlated third tuple "+p);
 const data=JSON.parse(by("local_current_data")),history=JSON.parse(by("local_correction"));
 ok(data.status==="COMPUTATIONAL_LOCAL_RELAXATION_ONLY"&&data.count===32,"saved local relaxation correctly scoped");
 ok(history.original.status==="WITHDRAWN_LOCAL_DATA_REFLECTED_INDEX_ERROR","wrong-index data explicitly withdrawn");
 const contract=r=>r.branch==="K13"?r.columns.join(",")==="9,9,9,0,1"&&[8,17].includes(r.m)&&r.afterBacks.join(",")==="1,0,1,0":r.columns.join(",")==="9,0,1,4,9"?[4,13].includes(r.m)&&r.afterBacks.join(",")==="1,1,1,0":r.columns.join(",")==="10,2,4,9,9"?[5,14].includes(r.m)&&r.afterBacks.join(",")==="1,0,0,0":r.columns.join(",")==="11,4,9,9,9"&&[6,15].includes(r.m)&&r.afterBacks.join(",")==="1,1,0,0";
 ok(data.records.every(contract),"all saved local records satisfy complete correlated third result");
 ok(data.records.some(r=>r.priorM===1)&&data.records.some(r=>r.priorM===10)&&data.records.some(r=>r.priorM===5)&&data.records.some(r=>r.priorM===14),"both previous M phases retained in each branch");
 const failure=JSON.parse(by("builder_failure"));
 ok(failure.candidate_outputs_created===false&&failure.native_failure===false,"import generator failure is not a native proof failure");
 return {schema:"p196-high17-third-continuation-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:8,findings_detail:["All original physical and actual parent statements are retained byte-for-byte.","All public audits are fully applied, including inherited endpoints.","The actual next profile adds no caller premise and derives width13 internally.","The third matched result strengthens its explicit room and adds precisely its stated third-value premise.","The zero alternative is excluded by the B-row nongrowing column equation.","K13 and K14 remain distinct, with all four correlated third-column tuples retained.","Both M phases and reflected-after bits remain correlated.","Saved local data and author construction are not Lean compilation or global realization."],sources:Object.fromEntries(specifications.map(([r])=>[r,H.textPin(by(r+"_source"))])),native:0,global_conclusion:false};
}