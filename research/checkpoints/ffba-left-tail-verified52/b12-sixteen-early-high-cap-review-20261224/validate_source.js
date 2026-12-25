function validate(input,p,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const r of input.files)ck("exact-file:"+r.path,typeof p[r.path]==="string"&&H.sha256(p[r.path])===r.sha256&&H.utf8(p[r.path]).length===r.utf8_bytes);
 for(const c of input.commits)ck("actual-commit:"+c.sha,c.actual.sha===c.sha&&c.actual.tree.sha===c.tree&&same(c.actual.parents.map(x=>x.sha),c.parents));
 for(const group of ["early_author","high_author"]){
  const man=JSON.parse(p[group+"/manifest.json"]);
  for(const r of man.files)ck("manifest:"+group+"/"+r.path,H.sha256(p[group+"/"+r.path])===r.sha256&&H.utf8(p[group+"/"+r.path]).length===(r.utf8_bytes??r.bytes));
 }
 const early=p["early_author/RootEightThirteenTwelveSixteenEarlyNext.lean"],high=p["high_author/RootEightThirteenTwelveSixteenHighOpening.lean"],parent=p["early_author/support/RootEightPhaseSixThirteenTwelveSixteenPeel.lean"],late=p["early_author/support/RootEightThirteenTwelveSixteenNextHead.lean"],upper=p["high_author/support/RootEightOpeningSixteenThreeNextBound.lean"];
 const ei=H.inspectLeanSource(early),hi=H.inspectLeanSource(high),pi=H.inspectLeanSource(parent),li=H.inspectLeanSource(late),ui=H.inspectLeanSource(upper);
 ck("early-source-pin",H.sha256(early)===input.early_source_sha256);
 ck("high-source-pin",H.sha256(high)===input.high_source_sha256);
 ck("current-early-dependency",p["high_author/support/RootEightThirteenTwelveSixteenEarlyNext.lean"]===early);
 ck("current-upper-namespace",upper.includes("open PhaseSixThirteenTwelveSixteenSources\n")&&H.sha256(upper)==="624440d7756834ee2f254ebb16a0c64393219ec91af53b9d5e43f4257581df21");
 ck("audits2-plus1",ei.audits.length===2&&hi.audits.length===1);
 ck("headers4-plus2",Object.keys(ei.declarations).length===4&&Object.keys(hi.declarations).length===2);
 for(const [group,ins]of [["early_author",ei],["high_author",hi]]){const m=JSON.parse(p[group+"/manifest.json"]);ck(group+"-imports",same(ins.imports,m.imports??JSON.parse(p[group+"/dependency_bindings.json"]).dependencies.map(x=>x.module)));ck(group+"-audits",same(ins.audits,m.endpoints||[m.endpoint]));}
 const rows=[...early.slice(early.indexOf("abbrev NineSourceRows"),early.indexOf("private theorem scalar_source_rows")).matchAll(/\(i=(\d+) ∧ r=(\d+) ∧ n=(\d+) ∧ c=(\d+) ∧ b=(\d+) ∧ h=(\d+)\)/g)].map(m=>m.slice(1).map(Number));
 ck("exact-nine-manual-rows",same(rows,input.manual_nine_rows));
 ck("corrected-high-five-row-retained",early.includes("(i=1 ∧ r=0 ∧ n=5 ∧ c=1 ∧ b=12 ∧ h=2)"));
 ck("author-table-matches-source",same(JSON.parse(p["early_author/author_validation.json"]).surviving_rows,rows));
 const ni=p["review_support/NeutralRunInverse.lean"];
 ck("accepted-kernel-pattern",ni.includes("∀ x : Fin 19, ∀ l h : Fin 2,")&&ni.includes("unfold canHold; decide +kernel")&&early.includes("∀ n : Fin 19, ∀ c i : Fin 2,")&&early.includes("decide +kernel"));
 const final=x=>{const t=x.slice(x.lastIndexOf("\n  exact ⟨"));return t.slice("\n  exact ⟨".length,t.indexOf("⟩\n\n#print")).split(",").map(s=>s.trim()).filter(Boolean);};
 const pc=final(parent),ec=final(early),hc=final(high);
 ck("parent156",pc.length===156);
 ck("early157-prefix156",ec.length===157&&same(ec.slice(0,156),pc)&&ec[156]==="hsixteen_next");
 ck("high158-prefix157",hc.length===158&&same(hc.slice(0,157),ec)&&hc[157]==="hhigh");
 const ph=pi.declarations["UniformCapLeftTailDynamics.returning_phase0_seven_thirteen_twelve_sixteen_two_sources"].header;
 const eh=ei.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_earlier_next"].header;
 const hh=hi.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_high_opening"].header;
 const concl=h=>h.slice(h.indexOf("    ∃ ")).replace(/ :=$/,"");
 ck("literal-early-old-conclusion",concl(eh).startsWith(concl(ph)+" ∧\n"));
 ck("literal-high-old-conclusion",concl(hh).startsWith(concl(eh)+" ∧\n"));
 const tokens={raw_actual_L_reverse:"hLr : exitCarry L.reverse 0=1",raw_complete_terminal4:"hfull : phase6Residual L 9=H++[4]",raw_same_aligned_N:"himage : L=N152CarrySeparation.NeutralRunInverse.aligned N i 1",raw_actual_N_reverse:"hports : EarlyPorts i (exitCarry N.reverse 1)",raw_actual_N_tail:"let c := exitCarry M.reverse 1",raw_tail_bound:"fun x hx => hM x (List.mem_reverse.mp hx)",source_nil:"| nil => simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at himage",target_nil:"| nil => exact False.elim (hHne rfl)",actual_L_nonempty:"| nil => simp only [List.reverse_nil,exitCarry] at hLr",full_head_reduction:"using he.symm",same_Q7_F_identification:"(h7word.symm.trans hrow7)",late_projection:"hnext.2.2.2.1",same_early_LjN:":= hsixteen_two h16",same_true_ports:"hLmap hLimage hports hheadset"};
 for(const [n,t]of Object.entries(tokens))ck(n,early.includes(t));
 const ht={single_original_provider:"returning_phase10_twelve_one_sixteen_earlier_next\n      Q h F7 hrow7 R z hz hrow10 V B12 htrace",same_strengthened_N:":= hsixteen_next h16",same_phase4_identity:"simpa only [hp3,hJ4] using h4rest",raw_upper_on_same_C1_N:"C1 N w hC1 hw h4).2",actual_low0:"simpa only [hj4,hp3,ht3,Nat.reduceDiv,Nat.reduceAdd] using hrows",remaining_high:"exact ⟨ht7,hm15,hp13⟩"};
 for(const [n,t]of Object.entries(ht))ck(n,high.includes(t));
 ck("no-second-existential-upper-producer",!high.includes("returning_phase0_seven_thirteen_twelve_sixteen_three_next_bound"));
 ck("raw-upper-complete-header",ui.declarations["UniformCapLeftTailDynamics.OpeningSixteenThreeNextBound.phase4_three_four_complete_tail"].header.includes("(hfull : phase4Residual C w=(3::4::N)++[10])"));
 const lateHeader=li.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_next_head"].header;
 ck("late-projection-position",lateHeader.includes("F.tail≠[] ∧ D.headD 0=10 ∧ D.tail≠[] ∧\n            ThirteenTwelveSixteenNextHead.NextHeadSet (F.tail.headD 0)"));
 for(const r of input.accepted_support_tuples){const file=r.module.split(".").pop()+".lean";ck("accepted-tuple:"+r.module,H.sha256(p["review_support/"+file])===r.source_sha256);}
 ck("no-added-proof-bypass",![early,high].some(s=>/\b(sorry|admit|axiom|native_decide|run_tac)\b/.test(s.replace(/#print axioms[^\n]*/g,""))));
 ck("fixed-resource-options",[early,high].every(s=>s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000")));
 ck("no-reviewer-runtime",input.native_executions===0&&input.numeric_enumeration_executions===0&&input.object_reads===0);
 return {schema:"p196-independent-text-api-validation/v1",status:checks.every(x=>x.pass)?"PASS_TEXT_HASH_API_TRANSPORT":"FAIL",checks,check_count:checks.length,failed:checks.filter(x=>!x.pass),native_execution:false,numeric_enumeration_execution:false};
}
