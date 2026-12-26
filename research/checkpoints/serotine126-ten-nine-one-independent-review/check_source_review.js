function review(i,parse,pin){
const out=[],add=(name,pass)=>out.push({name,pass:!!pass});
const s=i.source.content,a=i.audit.content,ds=parse(s),pub=ds.filter(d=>!d.private),api=i.api,ep=api.ordered_endpoints[0],short=ep.split(".").pop();
for(const role of ["source","audit"]){
 const r=i[role],p=pin(r.content),claim=api[role];
 for(const field of ["bytes","sha256"])add(role+" "+field,p[field]===claim[field]&&p[field]===r[field]);
 add(role+" Git blob",p.git_blob_sha1===claim.git_blob&&p.git_blob_sha1===r.git_blob_sha1);
 add(role+" paired origin",claim.commit===i.pair&&r.commit===i.pair);
 add(role+" exact path",claim.path===r.path);
}
add("single complete public endpoint",pub.length===1&&pub[0].name===short&&ds.length===17);
add("sixteen private declarations",ds.filter(d=>d.private).length===16);
add("Foundation-only import",s.match(/^import .+$/gm)?.join("\n")==="import P196.Foundations.LychrelDigitSums");
add("exact namespace",s.match(/^namespace .+$/gm)?.join("\n")==="namespace "+api.module&&s.includes("\nend "+api.module+"\n"));
add("all source options fixed",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)));
add("no proof escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(s));
add("one source FQN axiom command",(s.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+ep);
add("source print inside namespace",s.indexOf("#print axioms")<s.indexOf("end "+api.module));
add("audit selected import",a.match(/^import .+$/gm)?.join("\n")==="import "+api.module);
add("one audit FQN command",(a.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+ep);
add("one literal audit example",(a.match(/^example\b/gm)||[]).length===1);
const raw=pub[0].header.slice(("theorem "+short).length),araw=a.slice(a.indexOf("example")+7,a.indexOf(":=",a.indexOf("example"))),b=api.bindings[0];
add("full raw source/audit exact",raw===araw);
add("raw documentary source exact",raw===b.type_raw);
add("raw documentary audit exact",araw===b.expanded_type_raw);
add("trimmed full type exact",raw.trim()===b.type_trimmed&&pin(raw.trim()).bytes===1328);
add("exact nine caller binder frame",raw.startsWith("\n    (k W : Nat) (d : Nat → Nat)\n    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)"));
add("complete nine caller application",a.includes(ep+" k W d hk hcanon hW h0 h1 h2")&&b.argument_count===9&&b.argument_order.join(" ")==="k W d hk hcanon hW h0 h1 h2");
add("twelve declared donors",i.reuse.literal_private_donors.length===12);
for(const d of i.reuse.literal_private_donors){
 const orig=i.donor_sources.find(x=>x.commit===d.origin.commit&&x.path===d.origin.path);
 add("origin present "+d.name,!!orig&&orig.git_blob_sha1===d.origin.git_blob);
 const od=orig&&parse(orig.content).find(x=>x.name===d.name),cd=ds.find(x=>x.name===d.name);
 add("origin complete declaration "+d.name,!!od&&od.raw.trimEnd()===d.text);
 add("current complete declaration "+d.name,!!cd&&cd.private&&cd.raw.trimEnd()===d.text);
 const dp=pin(d.text);
 add("declared complete-body hash "+d.name,dp.bytes===d.declaration_pin.bytes&&dp.sha256===d.declaration_pin.sha256&&dp.git_blob_sha1===d.declaration_pin.git_blob);
}
for(const d of i.donor_sources){const p=pin(d.content);add("complete original text pin "+d.path,p.bytes===d.bytes&&p.sha256===d.sha256&&p.git_blob_sha1===d.git_blob_sha1);}
const f=pin(i.foundation.content);add("actual Foundation pin",f.bytes===218799&&f.git_blob_sha1===i.reuse.Foundation.git_blob&&f.sha256===i.reuse.Foundation.sha256);
for(const name of ["folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","carry_bounded","representation_next","columnSum_symmetric","decimalLength_of_canonical","value_injective"]){
 add("Foundation declaration "+name,new RegExp("(?:theorem|def) "+name+"\\b").test(i.foundation.content));
}
for(const x of i.saved_modules){
 const donor=i.donor_sources.find(d=>d.sha256===x.module.source_sha256);
 add("saved accepted source "+x.name,!!donor&&x.module.status==="STANDALONE_ACCEPTED_MODULE"&&x.module.source_bytes===donor.bytes);
 add("three saved accepted receipts "+x.name,x.module.stage_receipts.length===3&&x.module.stage_receipts.every(r=>r.status==="PASS"&&/^[a-f0-9]{64}$/.test(r.sha256)));
 add("saved donor receipt scope "+x.name,x.receipt_checks_failed===0&&["TRANSCRIPT_VALID_FULL_NATIVE_RESULT","TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"].includes(x.saved_receipt_status));
}
add("ElevenOne partial cohort preserved",i.saved_modules.find(x=>x.name==="ElevenOne").saved_receipt_status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT");
add("source-only status preserved",api.native_acceptance===false&&i.reuse.native_acceptance===false&&i.checkpoint.native_acceptance===false);
add("no preceding-chain dependency",i.reuse.preceding_chain_dependency===false&&i.reuse.donor_module_imports.length===0&&!s.includes("SixteenNine"));
return {checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out,raw_public_type:raw,raw_audit_type:araw,trimmed_type:raw.trim()};
}
