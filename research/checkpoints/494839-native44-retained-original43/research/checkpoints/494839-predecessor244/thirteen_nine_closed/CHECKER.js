function checkD13Closed(A,H){
 const C=(function checkSourceApi(A,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("own-count",A.own.length===A.counts.own);ck("called-count",A.called.length===A.counts.called);ck("whole-count",A.whole_sources.length===A.counts.whole_sources);ck("print-count",A.prints.length===A.counts.prints);
 ck("own-names-unique",new Set(A.own.map(r=>r.qualified_name)).size===A.own.length);
 for(const s of A.whole_sources){ck("source:"+s.module,eq(H.pin(s.source_text),s.pin));}
 for(const r of [...A.own,...A.called]){
  const s=A.whole_sources.find(s=>s.pin.git_blob===r.source.git_blob),a=r.span.byte_start??r.span.start_byte,b=r.span.byte_end??r.span.end_byte;
  ck("source-found:"+r.qualified_name,!!s);if(!s)continue;
  ck("full-span:"+r.qualified_name,H.sha256Bytes(H.utf8(s.source_text).slice(a,b))===r.full_pin.sha256);
  ck("full-identity:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
  ck("type-identity:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
  ck("body-identity:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
  ck("whole-decomposition:"+r.qualified_name,r.type+r.separator+r.body===r.full);
 }
 for(const p of A.prints){ck("print-own:"+p.name,A.own.some(r=>r.qualified_name===p.name&&r.module===p.module));ck("print-exact:"+p.name,A.whole_sources.find(s=>s.module===p.module).source_text.includes(p.command+"\n"));}
 for(const mod of new Set(A.own.map(r=>r.module))){
  const s=A.whole_sources.find(s=>s.module===mod);
  ck("no-holes:"+mod,!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s.source_text));
  ck("autoImplicit:"+mod,s.source_text.includes("set_option autoImplicit false"));
  ck("async:"+mod,s.source_text.includes("set_option Elab.async false"));
 }
 return{schema:"p196-terminal73-incoming-trap-source-api-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
})(A,H),ck=(id,pass)=>C.checks.push({id,pass:!!pass});
 ck("three-own",A.counts.own===3);ck("seventeen-called",A.counts.called===17);ck("fourteen-whole",A.counts.whole_sources===14);ck("two-audits",A.counts.prints===2);
 for(const r of A.own.filter(r=>r.name.startsWith("caps_"))){
  ck("same-caps:"+r.name,r.type.includes("(width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)"));
  ck("same-base:"+r.name,r.type.includes("(base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)"));
  ck("width-seven:"+r.name,r.type.includes("(hw : 7≤width)"));
  ck("original-entry-only:"+r.name,r.type.includes("(hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,13,9])"));
 }
 const n=A.own.find(r=>r.name==="caps_phase76_1204139_next_base_six"),e=A.own.find(r=>r.name==="caps_phase76_1204139_excluded");
 ck("next-base-modulo",n.type.includes("((base+80)%240)"));
 ck("exact-shared-zero-arm",n.body.includes("width rows hc base hb (by omega) 0 (by decide) q77 selected.2.2"));
 ck("exact-seven-conjunct-zero-arm",n.body.includes("zero.2.2.2.2.2.2"));
 ck("exclude-only-proven-nine",e.body.includes("9 (Or.inr rfl) returning"));
 ck("no-new-late-gate",A.own.every(r=>!r.name.includes("step79")));
 ck("held-status-retained",A.qualification.native_cone.includes("genuine held73"));
 ck("no-author-native",A.qualification.new_native_invocations===0);
 return{schema:"p196-d1204139-closed-static-comparison-v1",count:C.checks.length,passed:C.checks.filter(c=>c.pass).length,failed:C.checks.filter(c=>!c.pass),checks:C.checks};
}
