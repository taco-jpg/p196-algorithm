function check(ctx,H){
 const checks=[];const C=(name,ok)=>checks.push({name,pass:!!ok});
 const E=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 C("old source raw hash",P(H.textPin(ctx.old_source),ctx.old_pin));
 C("new source raw hash",P(H.textPin(ctx.subject.source_text),ctx.subject.source));
 C("new source identity is fresh",ctx.old_pin.git_blob!==ctx.subject.source.git_blob);
 C("original stdout raw hash",P(H.textPin(ctx.original_stdout.raw),ctx.original_stdout.pin));
 const orig=ctx.original_batch.data.results.find(r=>r.module===ctx.subject.module);
 C("original batch exactly rejected",orig.status==="REJECTED"&&orig.original.exit_code===1&&orig.original.original_invocations===1&&!orig.original.adoptable_object);
 C("original source pin matches batch",P(orig.source,ctx.old_pin));
 C("original stdout matches batch",orig.original.stdout.bytes===ctx.original_stdout.pin.bytes&&orig.original.stdout.sha256===ctx.original_stdout.pin.sha256);
 C("original stderr empty",orig.original.stderr.bytes===0);
 const lines=[...ctx.original_stdout.raw.matchAll(/^.*Recognizer\.lean:(\d+):\d+: error:/gm)].map(x=>Number(x[1]));
 C("eleven measured error locations",E(lines,[65,65,66,68,69,69,70,73,77,81,87]));
 const lineAt=p=>ctx.old_source.slice(0,p).split("\n").length;
 for(const d of ctx.measured_sites){const r=ctx.old_declarations.find(x=>x.name===d.declaration);C(d.declaration+" diagnostic lines inside exact body",d.lines.every(l=>l>=lineAt(r.source_start_utf16)&&l<=lineAt(r.source_end_utf16)));C(d.declaration+" measured error count",lines.filter(l=>d.lines.includes(l)).length===d.errors);}
 let f=ctx.old_source;
 for(const [i,e]of ctx.inverse.operations.entries()){C("inverse forward offset"+i,f.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);C("inverse forward unique"+i,f.split(e.before).length===2);f=f.replace(e.before,e.after);}
 C("whole forward inverse",f===ctx.subject.source_text);
 let b=ctx.subject.source_text;
 for(const [i,e]of [...ctx.inverse.operations].reverse().entries()){C("inverse reverse offset"+i,b.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);b=b.slice(0,e.offset_utf16)+e.before+b.slice(e.offset_utf16+e.after.length);}
 C("whole reverse inverse",b===ctx.old_source);
 C("24 declarations retained",ctx.current_declarations.length===24&&ctx.old_declarations.length===24);
 const changed=[];
 for(let i=0;i<ctx.current_declarations.length;i++){
  const n=ctx.current_declarations[i],o=ctx.old_declarations[i];
  C(n.name+" exact mathematical header",n.full_header===o.full_header);
  C(n.name+" current whole declaration bytes",ctx.subject.source_text.slice(n.source_start_utf16,n.source_end_utf16)===n.full_declaration);
  C(n.name+" current full header hash",P(H.textPin(n.full_header),n.header_identity));
  C(n.name+" current full body hash",P(H.textPin(n.full_declaration),n.declaration_identity));
  if(n.full_declaration!==o.full_declaration)changed.push(n.name);else C(n.name+" unchanged body",true);
 }
 C("only three measured bodies differ",E(changed,["bounded_lift","bounded_initial","bounded_transition"]));
 const commands=t=>[...t.matchAll(/^#print axioms .+$/gm)].map(x=>x[0]);
 C("ten ordered source audit commands exact",commands(ctx.old_source).length===10&&E(commands(ctx.old_source),commands(ctx.subject.source_text)));
 C("source imports exact",E([...ctx.old_source.matchAll(/^import .+$/gm)].map(x=>x[0]),[...ctx.subject.source_text.matchAll(/^import .+$/gm)].map(x=>x[0])));
 C("source options exact",E([...ctx.old_source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),ctx.subject.options));
 C("unchanged type driver raw hash",P(H.textPin(ctx.type_driver.raw),ctx.subject.type_audit_driver.source));
 C("unchanged complete24-type driver",ctx.subject.type_audit_driver.public_type_count===24&&(ctx.type_driver.raw.match(/^example\b/gm)||[]).length===24);
 C("unchanged ten driver audit commands",commands(ctx.type_driver.raw).length===10);
 C("no proof admission or new axiom",!/\b(sorry|admit|native_decide|axiom)\b/.test(ctx.subject.source_text));
 C("11 exact current provider sources",ctx.whole_provider_sources.length===11);
 for(const p of ctx.whole_provider_sources){
  C(p.module+" full source bytes",P(H.textPin(p.source_text),p.source));
  C(p.module+" literal import list",E([...p.source_text.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),p.imports));
  C(p.module+" current source evidence",P(p.source,p.exact_current_evidence.source));
  C(p.module+" current object evidence",P(p.object,p.exact_current_evidence.object));
 }
 const nq=ctx.original_cache.data.quarantined_object_qualification;
 C("NFA same original object preserved",nq.object.git_blob==="f61e716a7151fae22bf64666023254f5606672d4"&&nq.source.git_blob==="17176b4bdfd78391adb319c1f1188b84f23479ec");
 C("NFA corrected imported audit actually passed",nq.status==="PASS"&&nq.ready&&nq.corrected_imported_type_audit.exit_code===0&&nq.corrected_imported_type_audit.public_type_count===27);
 C("NFA original rejection retained",nq.original_qualified_receipt.status==="IMPORT_TYPE_AUDIT_REJECTED"&&nq.historical_qualification_overwritten===false);
 C("NFA no proof replay",nq.original_proof_recompilations===0&&nq.proof_source_compiler_invocations===0);
 const ns=new Set(ctx.graph.nodes.map(n=>n.module));C("unique12-node cone",ns.size===12);
 for(const e of ctx.graph.edges)C(e.from+" -> "+e.to,ns.has(e.to)||e.to==="Std");
 const seen=new Set(),active=new Set();let cycle=false;function visit(n){if(active.has(n)){cycle=true;return;}if(seen.has(n))return;active.add(n);for(const e of ctx.graph.edges.filter(x=>x.from===n&&x.kind==="project"))visit(e.to);active.delete(n);seen.add(n);}for(const n of ns)visit(n);C("acyclic source closure",!cycle);
 C("literal record normalization added",ctx.subject.source_text.includes("change o ≤ 1 ∧ l ≤ 1 ∧ h ≤ 1 ∧"));
 C("explicit initial zero bound",ctx.subject.source_text.includes("refine ⟨hb, Nat.zero_le 1, hb, ?_⟩"));
 C("explicit initial integer equality",ctx.subject.source_text.includes("using (rfl : (1 : Int) = Int.ofNat 1)"));
 C("explicit overflow projection normalization",ctx.subject.source_text.includes("simpa only [nextState] using congrArg State.overflow he.2.2.2.2"));
 return{schema:"P196_GUARD7_FORWARD_RECOGNIZER_REPAIR_CHECKS_V1",checks,count:checks.length,failures:checks.filter(x=>!x.pass),source_execution:0,provider_execution:0};
}