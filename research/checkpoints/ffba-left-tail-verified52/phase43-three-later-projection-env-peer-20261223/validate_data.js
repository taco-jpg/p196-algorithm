function validate(F,H,prior,decl) {
 const checks=[]; const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name)};
 const expected={
 "RootEightPhaseFortyThreeThreeLater.lean":["9d27b087e87483afd21465255334641f39eb183beca2197d80b2a60665bd74ac",18667],
 "failed_source.lean.txt":["2abb2f4a654e82b743d510bf846cf51a410744c4c90b7bb982f62603a10835e0",18660],
 "failed_receipt.json":["4feb0c716cc3456086daf83c571bcbcd177827e6102b655a071146689c9aceaa",1688],
 "failed_compile.log":["13727fc8c3265f3b4431a39d6dabbb50e391abd17db144c2321ed964f06f0394",1281],
 "adopted_full_peer.json":["d9a3c8f9a2d0b99a0608cda80e91884b919fb96ad156edccdfe91ba910c7f7c6",9111],
 "repair.json":["cea278714e7ce3fc38515ffd26dfb05e459b95b0a2a7e41e07e1ac78a03abdf1",1508]};
 for(const [n,[sha,bytes]]of Object.entries(expected)){check(n+" SHA",H.sha256(F[n].text)===sha);check(n+" bytes",H.utf8(F[n].text).length===bytes);}
 const old=F["failed_source.lean.txt"].text,s=F["RootEightPhaseFortyThreeThreeLater.lean"].text,d=JSON.parse(F["repair.json"].text),r=JSON.parse(F["failed_receipt.json"].text),log=F["failed_compile.log"].text;
 check("old equals exact prior reviewed source",old===prior);
 check("one old site",old.split(d.before).length===2);check("one new site",s.split(d.after).length===2);
 check("exact forward replacement",old.replace(d.before,d.after)===s);check("exact inverse replacement",s.replace(d.after,d.before)===old);
 check("before exact",d.before==="      rcases List.cons.inj hword with ⟨rfl,hword⟩\n      rcases List.cons.inj hword with ⟨rfl,hword⟩\n      exact ⟨R,rfl,hword⟩\n");
 check("after exact",d.after==="      have hfirst := List.cons.inj hword\n      have hsecond := List.cons.inj hfirst.2\n      exact ⟨R, by rw [hfirst.1,hsecond.1], hsecond.2⟩\n");
 const names=[...old.matchAll(/^(?:private )?theorem\s+(\S+)/gm)].map(x=>x[1]);
 check("eight theorem headers",names.length===8);
 for(const n of names){check(n+" header exact",decl(old,n)===decl(s,n));if(n!=="peel_two_before_terminal")check(n+" whole declaration exact",decl(old,n,"body")===decl(s,n,"body"));}
 const defs=[...old.matchAll(/^(?:private )?(?:def|abbrev)\s+(\S+)/gm)].map(x=>x[1]);
 check("all five definitions exact",defs.length===5&&defs.every(n=>decl(old,n,"body")===decl(s,n,"body")));
 const lines=(x,re)=>x.split("\n").filter(t=>re.test(t));
 check("imports exact",JSON.stringify(lines(old,/^import /))===JSON.stringify(lines(s,/^import /)));
 check("namespace opens exact",JSON.stringify(lines(old,/^(?:namespace|open|end) /))===JSON.stringify(lines(s,/^(?:namespace|open|end) /)));
 check("options exact",JSON.stringify(lines(old,/^set_option /))===JSON.stringify(lines(s,/^set_option /)));
 check("two audits exact",lines(old,/^#print axioms /).length===2&&JSON.stringify(lines(old,/^#print axioms /))===JSON.stringify(lines(s,/^#print axioms /)));
 check("old failed receipt source pin",r.source_sha256===H.sha256(old));check("one compile step only",r.steps.length===1&&r.steps[0].name==="compile");
 check("compile exit1",r.steps[0].exit_code===1);check("failed not accepted",r.passed===false&&r.source_unchanged===true);
 check("log bound by receipt",r.steps[0].log_sha256===H.sha256(log));check("only one error",log.split(": error:").length===2);
 check("observed self substitution",log.includes("tactic 'subst' failed, 'a' occurs")&&log.includes("left✝ : a = a"));
 check("both old audit outputs sorryAx",log.split("sorryAx").length===3);
 check("no accepted object hash reported",!("olean_sha256" in r)&&!("object_sha256" in r));
 check("full prior review exact subject",JSON.parse(F["adopted_full_peer.json"].text).subject.sha256===H.sha256(old));
 check("new source has no sorry/admit",!/\b(sorry|admit)\b/.test(s));
 return {schema:"p196-source-only-data-validation/v1",status:"PASS",checks,check_count:checks.length,compiler_calls:0,checker_calls:0,object_reads:0,acceptance_calls:0};
}
