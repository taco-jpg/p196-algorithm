function compare(x,H,U){
 const checks=[];function ck(name,ok,evidence){if(!ok){const e=Error(name);e.partial=checks;throw e;}checks.push({name,pass:true,evidence});}
 const s=x.source,a=x.audit;
 ck("source byte identity",H.textPin(s).git_blob===x.sourcePin.git_blob,H.textPin(s));
 ck("audit byte identity",H.textPin(a).git_blob===x.auditPin.git_blob,H.textPin(a));
 ck("one canonical import",s.match(/^import .+$/gm).join("\n")==="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction");
 ck("audit imports selected module",a.match(/^import .+$/gm).join("\n")==="import "+x.module);
 ck("no proof holes or native reduction",!/\b(sorry|admit|axiom|native_decide)\b/.test(s));
 ck("unchanged strict options",s.includes("set_option autoImplicit false\nset_option Elab.async false")&&!/maxHeartbeats|maxRecDepth|set_option linter/.test(s));
 const expected=[["m_224811_predecessor_profiles",["q","N","hq","hN","h0","h1","h2","h3","h4"]],
 ["m_224811_same_predecessor",["n","t","hn","ht","p","m","P","M","hp","hm","hM","hWord"]]];
 for(const [name,names]of expected){
  const sig=U.signature(s,name);
  ck(name+" full operand order",JSON.stringify(sig.names)===JSON.stringify(names),sig.names);
  ck(name+" literal applied audit",a.includes("example "+sig.source_type+" :=\n  "+name+" "+names.join(" "))||a.includes("example\n    "+sig.source_type+" :=\n  "+name+" "+names.join(" ")),sig.source_type);
  ck(name+" axiom query",s.includes("#print axioms "+name)&&a.includes("#print axioms "+name));
 }
 for(const h of x.literalHelpers)ck("literal donor "+h.name,s.includes(h.raw)&&x.donor.includes(h.raw),H.textPin(h.raw));
 const p=U.signature(s,expected[0][0]),c=U.signature(s,expected[1][0]);
 ck("physical caller no selected phase",!p.binderText.includes("carry q N ="));
 ck("physical caller no future guard",!/Guard|Palindrome|backCarry/.test(p.binderText));
 ck("original positive seed retained",c.binderText.includes("(hn : 0 < n)"));
 ck("original age remains one",c.binderText.includes("(ht : 1 ≤ t)"));
 ck("original minimum width remains five",c.binderText.includes("(hM : 5 ≤ M)"));
 ck("same supplied predecessor",c.binderText.includes("Canonical (orbit n (t - 1)) p P"));
 ck("same supplied current row",c.binderText.includes("Canonical (orbit n t) m M"));
 ck("current five coefficients",c.binderText.includes("columnSum m M 0 = 2 ∧ columnSum m M 1 = 2")&&c.binderText.includes("columnSum m M 2 = 4 ∧ columnSum m M 3 = 8 ∧ columnSum m M 4 = 11"));
 ck("both terminal phases",p.returnType.includes("carry q N = 0")&&p.returnType.includes("carry q N = 1")&&p.returnType.includes(") ∨"));
 ck("same full next width",c.returnType.includes("nextWidth (columnSum p P) P = M"));
 ck("same bounded map",c.returnType.includes("∀ i, i < M → nextColumns (columnSum p P) P i = columnSum m M i"));
 ck("both width equations",c.returnType.includes("P = M")&&c.returnType.includes("P + 1 = M"));
 ck("nongrowing prefix exact",p.returnType.includes("q 0 = 1 ∧ q 1 = 1 ∧ q 2 = 2 ∧ q 3 = 4 ∧ q 4 = 5"));
 for(let i=1;i<=5;i++)ck("nongrowing lower"+i,p.returnType.includes("carry q "+i+" = 0"));
 for(let i=1;i<=4;i++)ck("nongrowing reflected"+i,p.returnType.includes("backCarry q N "+i+" = 0"));
 ck("nongrowing reflected5 one",p.returnType.includes("backCarry q N 5 = 1"));
 ck("growing prefix phase coefficients",p.returnType.includes("q 1 = 9 * carry q 2")&&p.returnType.includes("q 2 = 4 + 9 * carry q 3")&&p.returnType.includes("q 3 = 4 + 9 * carry q 4")&&p.returnType.includes("q 4 = 7 + 9 * carry q 5"));
 for(let i=1;i<=4;i++)ck("growing matched reflected"+i,p.returnType.includes("backCarry q N "+i+" = carry q "+(i+1)));
 ck("growing phase order retained",p.returnType.includes("carry q 2 ≤ carry q 3"));
 ck("growing inner reflected bit free",p.returnType.split(") ∨")[1].includes("backCarry q N 5 ≤ 1")&&!/backCarry q N 5 = [01]/.test(p.returnType.split(") ∨")[1]));
 ck("width derived via symmetry",U.decl(s,"output_width").includes("hq.2.2.2.1 4")&&U.decl(s,"output_width").includes("q 4 = q 3"));
 ck("source-only construction label",s.includes("SOURCE_ONLY_UNCOMPILED at construction."));
 const newScalars=["scalar_two","scalar_eleven","scalar_growing_two","scalar_growing_small_offset","scalar_phase_order","cancel_outer_eleven","cancel_zero_phase","cancel_base_four"];
 for(const n of newScalars)ck("new all-Nat scalar "+n,U.signature(s,n).binderText.includes("Nat"),U.signature(s,n).source_type);
 return {schema:"p196-387-M224811-author-source-comparison-v1",status:"PASS",checks:checks.length,findings:10,details:checks,
 qualification:"Structural/source/API author comparison. Mathematical proof validity is separately determined by actual Lean compilation/default same-object kernel checking/imported audit. No independent reviewer credit.",source:x.sourcePin,audit:x.auditPin,native_calls:0,inverse_calls:0,old_proof_replays:0};
}
