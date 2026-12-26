function checkElevenOne(I,U,G){
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};},same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
for(const [path,p]of Object.entries(I.api.source_pins))ck("pin "+path,same(pin(path.endsWith("/ImportedAudit.lean.txt")?I.audit:I.source),p));
ck("pending",I.api.status==="SOURCE_ONLY_NATIVE_PENDING"&&!I.api.native_acceptance);
ck("exact imports",JSON.stringify(I.source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(I.api.imports.map(x=>"import "+x)));
ck("audit import",I.audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+I.api.module);
ck("full1",I.api.bindings.length===1&&I.api.full_type_count===1&&(I.source.match(/^theorem /gm)||[]).length===1&&(I.audit.match(/^example/gm)||[]).length===1);
const b=I.api.bindings[0],name=b.endpoint.split(".").pop();
ck("source full type",I.source.includes("theorem "+name+"\n    "+b.type_raw+" := by\n"));
ck("audit full type",I.audit.includes("example\n    "+b.type_raw+" := by\n  exact "+b.application+"\n"));
ck("nine explicit callers",b.explicit_callers.length===9&&b.application===b.endpoint+" "+b.explicit_callers.join(" "));
ck("source axiom request",I.source.includes("#print axioms "+b.endpoint+"\n"));ck("audit axiom request",I.audit.includes("#print axioms "+b.endpoint+"\n"));
ck("nine exact donors",I.reuse.length===9);
for(const r of I.reuse){ck("literal donor "+r.name,I.source.includes(r.body+"\n")&&I.donor.content.includes(r.body+"\n"));ck("donor origin "+r.name,r.origin===I.donor.commit&&same(pin(r.body),r.body_pin));}
ck("paired readbacks",I.source_readbacks.length===2&&I.source_readbacks.every(x=>x.exact));
ck("no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source));
ck("strict options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>I.source.includes(x)));
ck("width4 reflection",I.source.includes("rw [hi,h1,h2] at hs"));
ck("three exact clocks",I.source.includes("actual_predecessor k W d (by omega) hc hW5")&&I.source.includes("actual_predecessor (k-1) L a (by omega) hac hL5")&&I.source.includes("actual_predecessor ((k-1)-1) M b (by omega) hbc hM5"));
ck("two width transports",I.source.includes("simpa only [nextWidth,if_pos hang] using haW")&&I.source.includes("simpa only [nextWidth,if_pos hbng] using hbL"));
ck("same Global row",I.source.includes("(((k-1)-1)-1) c N hcc hc0")&&I.source.includes("(htail.2.2.2 (by omega)).1"));
ck("retained reflected growing cut",I.source.includes("carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)")&&I.source.includes("nextColumns p L 1 ≤ y+9"));
for(const q of I.profiles)ck("profile "+q.label,I.source.includes("carry p L = 0 ∧ p 0 = "+q.pre[0]+" ∧ p 1 = "+q.pre[1]+" ∧ p 2 = "+q.pre[2]));
ck("diagnostic failure zero",I.scalar_diagnostic.failures.length===0&&I.scalar_diagnostic.tested===608&&I.scalar_diagnostic.antecedents===8);
ck("diagnostic provenance disclosure",I.scalar_diagnostic.new_cells===6&&I.scalar_diagnostic.new_assignments===456&&I.scalar_diagnostic.repeated_source_only_cells===2&&I.scalar_diagnostic.repeated_assignments===152);
const bad=checks.filter(x=>!x.pass);
return{schema:"p196-eleven-fourteen-one-author-source-review-v1",status:bad.length?"BLOCKED":"STATIC_SOURCE_PASS_NATIVE_PENDING",source_pair:I.api.source_pair,checks,checks_passed:checks.length-bad.length,checks_failed:bad.length,blockers:bad,full_types:1,explicit_callers:9,native_acceptance:false,original196_status:"UNDECIDED"};
}
