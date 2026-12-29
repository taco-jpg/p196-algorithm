function compare(x,H,U){
 const checks=[];function ck(name,ok,evidence){if(!ok){const e=Error(name);e.partial=checks;throw e;}checks.push({name,pass:true,evidence});}
 const s=x.source,a=x.audit;
 ck("source exact",H.textPin(s).git_blob===x.sourcePin.git_blob,H.textPin(s));
 ck("audit exact",H.textPin(a).git_blob===x.auditPin.git_blob,H.textPin(a));
 ck("minimal sole import",s.match(/^import .+$/gm).join("\n")==="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction");
 ck("audit exact module import",a.match(/^import .+$/gm).join("\n")==="import "+x.module);
 ck("strict options",s.includes("set_option autoImplicit false\nset_option Elab.async false")&&!/maxHeartbeats|maxRecDepth|set_option linter/.test(s));
 ck("no proof holes/custom axioms/native decision",!/\b(sorry|admit|axiom|native_decide)\b/.test(s));
 for(const h of x.literalHelpers)ck("literal reuse "+h.name,s.includes(h.raw)&&(x.donor.includes(h.raw)||x.outerDonor.includes(h.raw)),{donor:h.donor,pin:H.textPin(h.raw)});
 const ns=[["n_11245_predecessor_profiles",["q","N","hq","hN","h0","h1","h2","h3","h4"]],["n_11245_same_predecessor",["n","t","hn","ht","p","m","P","M","hp","hm","hM","hWord"]]];
 for(const [name,names]of ns){
  const t=U.signature(s,name);
  ck("full order "+name,JSON.stringify(t.names)===JSON.stringify(names),t.names);
  ck("literal full audit "+name,a.includes("example "+t.source_type+" :=\n  "+name+" "+names.join(" "))||a.includes("example\n    "+t.source_type+" :=\n  "+name+" "+names.join(" ")));
  ck("axiom queries "+name,s.includes("#print axioms "+name)&&a.includes("#print axioms "+name));
 }
 const p=U.signature(s,ns[0][0]),c=U.signature(s,ns[1][0]);
 ck("no caller growth/guard/bit assumption",!/carry|backCarry|Guard/.test(p.binderText.replace(/nextColumns/g,"nextColumns")));
 ck("positive seed literal",c.binderText.includes("(hn : 0 < n)"));
 ck("age remains one",c.binderText.includes("(ht : 1 ≤ t)"));
 ck("width remains five",c.binderText.includes("(hM : 5 ≤ M)"));
 ck("SAME predecessor t-1",c.binderText.includes("Canonical (orbit n (t - 1)) p P"));
 ck("SAME current t",c.binderText.includes("Canonical (orbit n t) m M"));
 ck("current prefix exact",c.binderText.includes("columnSum m M 0 = 1 ∧ columnSum m M 1 = 1")&&c.binderText.includes("columnSum m M 2 = 2 ∧ columnSum m M 3 = 4 ∧ columnSum m M 4 = 5"));
 ck("phase supplier accepted full4",s.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two q N hq hZero"),U.signature(x.prefix,"no_overflow_outer_ge_two").source_type);
 ck("phase supplier assumption order",JSON.stringify(U.signature(x.prefix,"no_overflow_outer_ge_two").names)===JSON.stringify(["q","L","ha","hc"]));
 ck("no phase assumption promoted",p.returnType.startsWith("carry q N = 1 ∧"));
 ck("width plus one explicit",c.returnType.includes("P + 1 = M"));
 ck("full nextWidth equality",c.returnType.includes("nextWidth (columnSum p P) P = M"));
 ck("bounded SAME map",c.returnType.includes("∀ i, i < M → nextColumns (columnSum p P) P i = columnSum m M i"));
 ck("leading10",p.returnType.includes("q 0 = 10"));
 ck("four phase coefficients",p.returnType.includes("q 1 = 9 * carry q 2")&&p.returnType.includes("q 2 = 2 + 9 * carry q 3")&&p.returnType.includes("q 3 = 2 + 9 * carry q 4")&&p.returnType.includes("q 4 = 3 + 9 * carry q 5"));
 ck("lower1 retained",p.returnType.includes("carry q 1 = 1"));
 for(let i=1;i<=4;i++)ck("reflected matching"+i,p.returnType.includes("backCarry q N "+i+" = carry q "+(i+1)));
 for(let i=2;i<=5;i++)ck("binary phase"+i,p.returnType.includes("carry q "+i+" ≤ 1"));
 ck("phase a<=b",p.returnType.includes("carry q 2 ≤ carry q 3"));
 ck("reflected5 unassigned",p.returnType.includes("backCarry q N 5 ≤ 1")&&!/backCarry q N 5 = [01]/.test(p.returnType));
 ck("only two new affine helpers",s.includes("private theorem cancel_outer_ten")&&s.includes("private theorem cancel_base_two"));
 ck("new outer cancellation exact",U.signature(s,"cancel_outer_ten").binderText.includes("1 + 10 * (c + 1) = x + 10 + 1 + b"));
 ck("new base cancellation exact",U.signature(s,"cancel_base_two").binderText.includes("(s + 2) + 10 * (c + h) = x + (2 + 9 * h) + h + b"));
 ck("master not proof input",!s.includes("4096")&&!s.includes("prefixPredecessors"));
 return {schema:"p196-387-N11245-author-source-comparison-v1",status:"PASS",checks:checks.length,findings:10,details:checks,source:x.sourcePin,audit:x.auditPin,qualification:"Author structural/source/API comparison, not independent peer or native proof acceptance.",native_calls:0,inverse_calls:0,old_proof_replays:0};
}
