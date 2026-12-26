function checkElevenZero(I,U,G){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};},same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const ps=Object.entries(I.api.source_pins);
 ck("source pin",same(pin(I.source),ps.find(([k])=>k.endsWith("ElevenFourteenZeroIncomingObstruction.lean.txt"))[1]));
 ck("audit pin",same(pin(I.audit),ps.find(([k])=>k.endsWith("ImportedAudit.lean.txt"))[1]));
 ck("source only",!I.api.native_acceptance&&I.api.status==="SOURCE_ONLY_NATIVE_PENDING");
 ck("Foundation only",I.source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
 ck("audit import",I.audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+I.api.module);
 ck("full3",I.api.bindings.length===3&&I.api.full_type_count===3);
 I.api.bindings.forEach((b,n)=>{
  const name=b.endpoint.split(".").pop();
  ck(name+" source type",I.source.includes("theorem "+name+"\n    "+b.type_raw+" := by\n"));
  ck(name+" audit type",I.audit.includes("example\n    "+b.type_raw+" :=\n  "+b.application+"\n"));
  ck(name+" callers",b.explicit_callers.length===[7,9,13][n]&&b.application===b.endpoint+" "+b.explicit_callers.join(" "));
  ck(name+" source axioms",I.source.includes("#print axioms "+b.endpoint+"\n"));
  ck(name+" audit axioms",I.audit.includes("#print axioms "+b.endpoint+"\n"));
 });
 ck("four exact donors",I.reuse.length===4);
 for(const r of I.reuse){ck("literal "+r.name,I.source.includes(r.body+"\n")&&I.donor.content.includes(r.body+"\n"));ck("origin "+r.name,r.origin===I.donor.commit&&same(pin(r.body),r.body_pin));}
 ck("actual pair readbacks",I.source_readbacks.every(x=>x.status==="fulfilled"&&x.value.readback===true)&&I.source_readbacks.length===2);
 ck("no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source));
 ck("explicit elaboration",I.source.includes("set_option autoImplicit false")&&I.source.includes("set_option Elab.async false"));
 ck("growing quotient",I.source.includes("have hl1 : carry p 1 = p 0 / 10 := by"));
 ck("zero third contradiction",I.source.includes("ng_cell p L 2 1 0 0 ha"));
 ck("width4 reflection",I.source.includes("rw [hi,h1,h2] at hs"));
 ck("same actual output",I.source.includes("actual_predecessor k W d hk hc hW5")&&I.source.includes("((hcols 2 (by omega)).trans h2)"));
 ck("unrestricted v and h",!I.api.bindings[2].type_raw.includes("v ≤ 1")&&!I.api.bindings[2].type_raw.includes("h ≤ 1"));
 ck("new scalar evidence",I.scalar_diagnostic.assignments===228&&I.scalar_diagnostic.antecedents===2&&I.scalar_diagnostic.failures.length===0&&I.scalar_diagnostic.accepted_predicate_censuses_rerun===0);
 const bad=checks.filter(x=>!x.pass);return{schema:"p196-eleven-fourteen-zero-author-source-review-v1",status:bad.length?"BLOCKED":"STATIC_SOURCE_PASS_NATIVE_PENDING",source_pair:I.api.source_pair,checks,checks_passed:checks.length-bad.length,checks_failed:bad.length,blockers:bad,full_types:3,callers:[7,9,13],native_acceptance:false,scalar_diagnostic_reexecutions:0,original196_status:"UNDECIDED"};
}
