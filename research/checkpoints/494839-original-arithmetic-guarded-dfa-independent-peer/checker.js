function(I,H){
 const c=[];const ck=(name,p)=>c.push({name,pass:!!p});const g=I.guarded_full_source;
 ck("guarded.pin",H.textPin(g).git_blob===I.module_interfaces.find(x=>x.module.endsWith(".GuardedDFA")).source.git_blob);
 ck("four.modules",I.module_interfaces.length===4);ck("all.audit_count",I.module_interfaces.reduce((s,x)=>s+x.ordered_audits.length,0)===41);
 const all=I.module_interfaces.flatMap(x=>x.ordered_audits);ck("all.audits_unique",new Set(all).size===all.length);
 for(const m of I.module_interfaces){for(const i of m.imports)ck(m.module+".import."+i,i==="P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"||I.module_interfaces.some(x=>x.module===i));for(const a of m.ordered_audits)ck(a+".public_namespace",a.startsWith("P196.OriginalArithmeticGuard.")&&!a.includes("_private"));}
 ck("guarded.exact_import",g.startsWith("import P196.OriginalArithmeticGuard.Recognizer\n"));ck("guarded.declaration_count",I.declarations.length===9);
 for(const d of I.declarations){ck(d.name+".whole",g.includes(d.full));ck(d.name+".fulltype",d.full.startsWith(d.full_type)&&d.full_type.length>0);}
 const f=[
 ["correct.rewrite","rw [guardRecognizer_accepts, G_iff_foldedResidue33]"],
 ["correct.forward.res11","exact Or.inr (Or.inr (Or.inl h))"],["correct.forward.res22","exact Or.inr (Or.inr (Or.inr h))"],
 ["correct.back.exception0","exact Or.inr (Or.inl h)"],["correct.back.exception1","exact Or.inr (Or.inr h)"],
 ["correct.back.res11","exact Or.inl (Or.inl h)"],["correct.back.res22","exact Or.inl (Or.inr h)"],
 ["closed.original","exact G_original_closed L q ha ((guardRecognizer_correct _).mp hg)"],
 ["restrict.size","def restrict {N : Nat} (M : DFA N) : DFA (N * 264)"],
 ["restrict.exact_language","(restrict M).accepts w ↔ M.accepts w ∧ G w"],
 ["restrict.closed","intersection_closed M guardRecognizer h guardRecognizer_closed"],
 ["restrict.safe","intersection_safe M guardRecognizer h"],
 ["restrict.seed","⟨h, guardRecognizer_seed⟩"],
 ["wlog.original","(hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩)"],
 ["wlog.existential","∃ K : Nat, ∃ R : DFA K"],
 ["wlog.witness","⟨N * 264, restrict M, restrict_closed M hc, restrict_safe M hs,"],
 ["wlog.language","(∀ w : Word, R.accepts w ↔ M.accepts w ∧ G w)"]
 ];for(const[k,v]of f)ck(k,g.includes(v));
 ck("no.extra_ready",!g.includes("Ready "));ck("no.candidate",!/W20|T240|Construction/.test(g));ck("no.sorry_or_native",!/\bsorry\b|\badmit\b|\bnative_decide\b|#eval|^\s*axiom\s/m.test(g));ck("audit.guard_wlog",I.module_interfaces[3].ordered_audits.at(-1)==="P196.OriginalArithmeticGuard.original_guard_wlog");
 return {schema:"P196_ORIGINAL_GUARDED_DFA_STATIC_CHECKS_V1",comparisons:c.length,findings:c.filter(x=>!x.pass),checks:c};
}
