function verifyVariablePhaseSource(F,H) {
 const checks=[]; const add=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail});
 const s=F["OneTenEightSeventeenNinePhase.lean"],a=F["OneTenEightSeventeenNinePhaseAudit.lean"];
 const pub=JSON.parse(F["PUBLIC_INTERFACES.json"]),delta=JSON.parse(F["INITIAL_DRAFT_NORMALIZATION.json"]);
 add("source-binding",H.fingerprint(s).sha256===pub.source.sha256);
 add("audit-binding",H.fingerprint(a).sha256===pub.audit.sha256);
 let old=s; for(const op of delta.operations.slice().reverse()){add("unique-inverse-"+op.before.split("\n")[0],old.split(op.after).length===2);old=old.replace(op.after,op.before);}
 add("whole-initial-draft-inverse",old===F["history/Initial_Draft.lean"]);
 for(const c of JSON.parse(F["EXACT_PRIVATE_COPIES.json"]).copies){add("complete-copy-"+c.name,c.full_source_body===c.full_target_body&&s.includes(c.full_target_body)&&F["reference/OneTenLow011High100NextPorts.lean"].includes(c.full_source_body));}
 add("two-public-theorems",(s.match(/^theorem /gm)||[]).length===2);
 add("ten-private-declarations",(s.match(/^private theorem /gm)||[]).length===10);
 add("three-state-definitions",(s.match(/^def /gm)||[]).length===3);
 add("no-forbidden-proof-terms",!/\b(?:sorry|admit|unsafe)\b|^axiom /m.test(s+a));
 add("literal-predicates-expanded",!/\b(?:NineBoundary|TripleNine|PhaseSwap)\b/.test(a));
 for(const p of pub.public){add("full-source-interface-"+p.name,s.includes(p.source+" := by"));add("full-literal-interface-"+p.name,a.includes(p.literal+" := by"));add("seventeen-generic-arguments-"+p.name,p.arguments.length===17);add("exact-audit-application-"+p.name,a.includes("P196.Research.OneTenEightSeventeenNinePhase."+p.name+"\n    "+p.arguments.join(" ")));}
 add("strict-width-at-every-step",s.includes("i+2<W ∧\n    (U (i+1)=9 →"));
 add("strict-width-first-exit",s.includes("∃ j, i≤j ∧ j+2<W ∧ U (j+1)≠9 ∧"));
 add("same-boundary-over-entire-interval",s.includes("∀ k, i≤k → k≤j → NineBoundary P U W L k"));
 add("same-triple-over-nine-interval",s.includes("∀ k, i<k → k≤j → TripleNine U L k"));
 add("exact-phase-swap-over-nine-interval",s.includes("∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))"));
 add("well-founded-width-measure",s.includes("induction fuel using Nat.strong_induction_on")&&s.includes("ih (W-(j+1)) smaller (j+1) rfl nextState"));
 const d=JSON.parse(F["reference/NEXTPORTS51_CHECKED_PUBLICATION_COMPLETE.json"]);
 add("checked-parent-six-stages",d.stage_count===6&&d.all_stages_pass===true&&d.exec_session_id===59785);
 add("exact-generic-object",d.components.OneTenLow011High100NextPorts.object.sha256==="a74b18dc068bfff714b82282e62f9c2ddc3f0b3180330595c569477c701bdcea");
 const scope=JSON.parse(F["SOURCE_SCOPE.json"]);
 add("uncompiled-current-scope",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.new_native_processes===0&&scope.accepted_supplier_reruns===0);
 add("cost-history-retained",scope.current_cost_history_seconds==="873.2538104379926");
 return {schema:1,status:checks.every(c=>c.pass)?"PASS_CURRENT_SOURCE_STRUCTURE_ONLY":"FAIL_CURRENT_SOURCE_STRUCTURE",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,native_processes:0,historical_suite_executions:0};
}
