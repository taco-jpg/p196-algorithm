function buildSelectedExitRefinement(I){
 const {H,U}=new Function(I.utils+"return {H,U};")();
 const checks=[];const ck=(name,v)=>{checks.push({name,passed:!!v});if(!v)throw new Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const k of ["rich","rich_audit","full37","shape","bound"])ck(k+" exact frozen pin",eq(H.textPin(I[k]),I.pins[k]));
 const oldName="actual196_older_third_group3_matched_nine_exit";
 const sig=U.signature(I.rich,oldName);
 ck("whole parent twenty-four inputs",sig.names.length===24);
 const auditFake=I.rich_audit.replace(/^example\b/m,"theorem inherited_audit");
 ck("one parent audit example",(I.rich_audit.match(/^example\b/gm)||[]).length===1);
 const as=U.signature(auditFake,"inherited_audit");
 ck("parent audit names match",eq(as.names,sig.names));
 const g=U.signature(I.full37,"physical_matched_nine_first_exit");
 const cutMarker="∃ cut, ";
 ck("single rich cut marker",g.returnType.split(cutMarker).length===2);
 const cutBody=g.returnType.slice(g.returnType.indexOf(cutMarker)+cutMarker.length);
 const map={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",cut:"matchedStop"};
 const richCut=cutBody.replace(/\b(?:m|k|j|c|b|f|cut)\b/g,x=>map[x]);
 const portMap={K:"(columnSum k K matchedStop)",J:"(columnSum j J matchedStop)",C:"(columnSum c C matchedStop)",B:"(columnSum b B matchedStop)",F:"(columnSum f U matchedStop)",
 lk:"(carry (columnSum k K) (matchedStop+1))",lj:"(carry (columnSum j J) (matchedStop+1))",lc:"(carry (columnSum c C) (matchedStop+1))",lb:"(carry (columnSum b B) (matchedStop+1))",
 bk:"(backCarry (columnSum k K) (N+1) (matchedStop+1))",bj:"(backCarry (columnSum j J) (N+1) (matchedStop+1))",bc:"(backCarry (columnSum c C) (N+1) (matchedStop+1))",bb:"(backCarry (columnSum b B) (N+1) (matchedStop+1))"};
 const refinedPorts=I.refined_port.replace(/\b(?:K|J|C|B|F|lk|lj|lc|lb|bk|bj|bc|bb)\b/g,x=>portMap[x]);
 const extra="r=6 → columnSum d L 5=14 →\n"+
 "    wordPrefix (columnSum c C) 5=[4,14,2,16,8] →\n"+
 "    ∃ (j k m w : Nat → Nat) (J K N Q : Nat),\n"+
 "      Canonical (orbit 196 (t-6)) j J ∧\n"+
 "      Canonical (orbit 196 (t-7)) k K ∧\n"+
 "      Canonical (orbit 196 (t-8)) m N ∧\n"+
 "      Canonical (orbit 196 (t-11)) w Q ∧\n"+
 "      J=N+1 ∧ K=N+1 ∧ C=N+1 ∧ B=N+1 ∧ U=N+1 ∧ L=N+4 ∧\n"+
 "      wordPrefix (columnSum f U) 5=[18,16,13,5,17] ∧\n"+
 "      (columnSum m N 1=11 →\n"+
 "        wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14] →\n"+
 "        columnSum f U 5=6 →\n"+
 "        ∃ matchedStop, ("+richCut+") ∧ 2*matchedStop≤N ∧\n"+
 "          (13≤matchedStop → ∀ (runWidth : Nat) (terminal start : Nat → Nat),\n"+
 "            FullProfiledRun (t+6) runWidth 3 terminal start →\n"+
 "            columnSum f U matchedStop<15 ∧ ("+refinedPorts+")))";
 const module="P196.Direct196Nongrowth.ActualElevenOlderThirdSelectedExitPorts";
 const name="actual196_older_third_selected_exit_ports";
 const fq=module+"."+name;
 const imports=["P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNineExit","P196.Direct196Nongrowth.ActualPrecenterFirstHitBounds","P196.Direct196Nongrowth.ActualElevenTwoRankRefinedClock00111"];
 const opens=I.rich.split("\n").filter(x=>x.startsWith("open ")).join("\n");
 const tableHelper=U.decl(I.shape,"retained_third_six_f_prefix");
 ck("exact table helper provenance",tableHelper===I.table_helper);
 const defs="private def OriginalExitPorts (K J C B F lk lj lc lb bk bj bc bb : Nat) : Prop :=\n"+I.original_port+"\n\n"+
 "private def RefinedExitPorts (K J C B F lk lj lc lb bk bj bc bb : Nat) : Prop :=\n"+I.refined_port+"\n\n";
 const prelude=imports.map(x=>"import "+x).join("\n")+"\n\n"+opens+"\nopen Direct196Nongrowth.FullProfiledFrontier\n"+
 "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+module+"\n\n";
 const result="("+sig.returnType+") ∧\n    ("+extra+")";
 const source=prelude+defs+I.port_helper+"\n"+tableHelper+"\n"+
 "theorem "+name+sig.binderText+":\n    "+result+" := by\n"+I.proof+
 "\n#print axioms "+name+"\nend "+module+"\n";
 const current=U.signature(source,name);
 ck("current original twenty-four names",eq(current.names,sig.names));
 ck("current original binders literal",current.binderText===sig.binderText);
 ck("entire rich parent literal",current.returnType.startsWith("("+sig.returnType+") ∧"));
 ck("whole same rich cut literal",extra.includes("("+richCut+") ∧ 2*matchedStop≤N"));
 ck("same stop obtained from parent",I.proof.includes("obtain ⟨matchedStop, hMatchedRich, hMatchedMid⟩ := hDetailed"));
 ck("no generic stop reselection",!I.proof.includes("physical_matched_nine_first_exit"));
 ck("both phase-six M0/M9 records retained",richCut.includes("(columnSum m N) matchedStop=0")&&richCut.includes("(columnSum m N) matchedStop=9"));
 ck("conditional cut thirteen",extra.includes("(13≤matchedStop →"));
 ck("selected terminal k3 literal",extra.includes("FullProfiledRun (t+6) runWidth 3 terminal start"));
 ck("run width distinct from current width",!extra.includes("FullProfiledRun (t+6) L 3 d"));
 ck("single full19 bound application",(I.proof.match(/actual_precenter_six_exit_lt_fifteen/g)||[]).length===1);
 const boundSig=U.signature(I.bound,"actual_precenter_six_exit_lt_fifteen");
 ck("bound supplier nineteen",boundSig.names.length===19);
 ck("same canonical F used",I.proof.includes("t U runWidth matchedStop f terminal start ht hf hRun"));
 ck("room derived from same midpoint",I.proof.includes("hCut (by omega) h0.1"));
 ck("current F4 exact17 from retained table",I.proof.includes("(Or.inr h4.1) hF6 hBeforeF"));
 ck("no new canonical next-step transport",!I.proof.includes("representation_next")&&!I.proof.includes("iterPairs_representation"));
 ck("only seventh port formula changes",I.original_port.replace(I.old_seventh,I.new_seventh)===I.refined_port);
 ck("both old and refined eight alternatives",I.original_port.split(") ∨").length===8&&I.refined_port.split(") ∨").length===8);
 ck("new actual proof ordinary",!/\bsorry\b|\badmit\b|\bnative_decide\b/.test(source));
 const auditType="∀ "+as.binderText.trim()+",\n    ("+as.returnType+") ∧\n    ("+extra+")";
 const audit="import "+module+"\n"+opens+"\nopen Direct196Nongrowth.FullProfiledFrontier\n"+
 "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
 "example : "+auditType+" := @"+fq+"\n\n#print axioms "+fq+"\n";
 ck("entire expanded inherited audit retained",audit.includes("("+as.returnType+") ∧"));
 ck("new public predicates fully literal",!current.returnType.includes("OriginalExitPorts")&&!current.returnType.includes("RefinedExitPorts")&&!auditType.includes("RefinedExitPorts"));
 const fullType="∀ "+current.binderText.trim()+",\n    "+current.returnType;
 const meta={schema:"p196-actual-selected-exit-endpoints-v1",module,source_path:"ActualElevenOlderThirdSelectedExitPorts.lean.txt",audit_path:"ImportedAudit.lean.txt",source:H.textPin(source),audit:H.textPin(audit),imports,full_endpoints:1,endpoints:[{name,fully_qualified_name:fq,arguments:24,argument_names:current.names,complete_type:fullType}],status:"SOURCE_ONLY; PEER_AND_NATIVE_PENDING"};
 const report={schema:"p196-actual-selected-exit-author-review-v1",passed:checks.every(x=>x.passed),checks,findings:[
 "Whole richR3 parent and original24 callers retained literally.",
 "The exact parent matchedStop and full rich cut record are retained.",
 "All earlier nine rows and both matched M0/M9 exit alternatives remain.",
 "The new condition is only conclusion-side cut>=13 and SAME selected k3 frame.",
 "The runWidth/terminal/start parameters are separate from the original current D row.",
 "Actual canonical F, exact prefix17, full nine interval and midpoint supply full19 internally.",
 "Only the seventh port family is narrowed; both reflected inner bits become zero.",
 "The three excluded bit instances leave18 of the prior21 ports and all eight structural families.",
 "No new table census, actual row transport, first-hit existence or unconditional cut bound.",
 "No old producer, source-review suite or native action was run."
 ],source:H.textPin(source),audit:H.textPin(audit),parent:I.pins.rich,full37:I.pins.full37,bound:I.pins.bound,bound_peer:I.bound_peer,actions:{native:0,host:0,provider_original:0,ref:0,old_producer:0,graph:0}};
 const inverse={schema:"p196-actual-selected-exit-preservation-v1",parent_source:I.pins.rich,parent_audit:I.pins.rich_audit,parent_binder_text:sig.binderText,parent_type:sig.returnType,parent_audit_type:as.returnType,new_extra:extra,same_cut_body:richCut,old_port_body:I.original_port,new_port_body:I.refined_port,port_edit:{before:I.old_seventh,after:I.new_seventh},helper_source:I.pins.shape,all_original_callers_preserved:true};
 return {source,audit,metadata:U.json(meta),report:U.json(report),preservation:U.json(inverse)};
}
