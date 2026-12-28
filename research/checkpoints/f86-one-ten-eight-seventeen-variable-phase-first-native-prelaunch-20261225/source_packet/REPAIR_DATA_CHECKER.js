function verifyRecursorRepair(F,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const s=F["OneTenEightSeventeenNinePhase.lean"],old=F["reference/BEFORE_SOURCE.lean"],a=F["OneTenEightSeventeenNinePhaseAudit.lean"];
 const d=JSON.parse(F["RECURSOR_SOURCE_DELTA.json"]),p=JSON.parse(F["PUBLIC_INTERFACES.json"]),bp=JSON.parse(F["reference/BEFORE_PUBLIC_INTERFACES.json"]);
 add("unique-forward",old.split(d.operation.before).length===2);
 add("unique-inverse",s.split(d.operation.after).length===2);
 add("whole-forward",old.replace(d.operation.before,d.operation.after)===s);
 add("whole-inverse",s.replace(d.operation.after,d.operation.before)===old);
 add("source-binding",H.fingerprint(s).sha256===p.source.sha256);
 add("exact-audit",H.canon(H.fingerprint(a))===H.canon(bp.audit));
 add("both-complete-public-interfaces",H.canon(p.public)===H.canon(bp.public));
 add("seventeen-arguments-both",p.public.length===2&&p.public.every(x=>x.arguments.length===17));
 add("installed-strongRecOn-signature",F["reference/Installed_Init_WF.lean"].includes("(ind : ∀ n, (∀ m, m < n → motive m) → motive n) : motive n :="));
 add("known-failure-preserved",F["reference/Existing_Cap_Unknown_Recursor_Compile.log"].includes("error: unknown constant 'Nat.strong_induction_on'"));
 add("old-report-preserved-without-rerun",JSON.parse(F["reference/BEFORE_AUTHOR_DATA_REPORT.json"]).passed===33);
 add("no-native-or-historical-run",JSON.parse(F["SOURCE_SCOPE.json"]).native_processes===0&&JSON.parse(F["SOURCE_SCOPE.json"]).historical_suites_rerun===0);
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_EXACT_RECURSOR_SOURCE_REPAIR":"FAIL_EXACT_RECURSOR_SOURCE_REPAIR",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
