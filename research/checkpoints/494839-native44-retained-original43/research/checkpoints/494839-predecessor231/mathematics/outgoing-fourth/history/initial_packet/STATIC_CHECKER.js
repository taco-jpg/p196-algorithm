function checkOutgoingFourth(p,H) {
 const checks=[], ck=(id,pass)=>checks.push({id,pass:!!pass}), eq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const a=p.api, by=new Map(p.texts.map(s=>[s.pin.git_blob,s]));
 for(const s of p.texts) ck("whole:"+s.module,eq(H.pin(s.text),s.pin));
 for(const [kind,rs] of [["own",a.own],["called",a.called]]) for(const r of rs) {
  const s=by.get(r.source.git_blob),n=kind+":"+r.qualified_name;
  ck(n+":source",!!s&&eq(s.pin,r.source)); ck(n+":reassembly",r.type+r.separator+r.body===r.full);
  ck(n+":full-pin",eq(H.pin(r.full),r.full_pin)); ck(n+":type-pin",eq(H.pin(r.type),r.type_pin)); ck(n+":body-pin",eq(H.pin(r.body),r.body_pin));
  ck(n+":span",!!s&&s.text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck(n+":byte-start",!!s&&H.utf8(s.text.slice(0,r.span.char_start)).length===r.span.byte_start);
  ck(n+":byte-end",!!s&&H.utf8(s.text.slice(0,r.span.char_end)).length===r.span.byte_end);
 }
 const own=Object.fromEntries(a.own.map(r=>[r.name,r])),subject=p.source_index.subjects[0],src=by.get(subject.pin.git_blob).text;
 ck("own-count",a.own.length===8);ck("called-count",a.called.length===19);ck("whole-count",a.whole_sources.length===10);
 const ns=[...src.matchAll(/^(?:private )?theorem ([A-Za-z_][A-Za-z_0-9]*)/gm)].map(m=>m[1]);
 ck("own-order",JSON.stringify(ns)===JSON.stringify(a.own.map(r=>r.name)));
 const prints=[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 ck("prints",prints.length===7&&JSON.stringify(prints)===JSON.stringify(a.prints));
 ck("public-prints",JSON.stringify(prints)===JSON.stringify(a.own.filter(r=>r.visibility==="public").map(r=>r.name)));
 const imports=[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("imports",JSON.stringify(imports)===JSON.stringify(subject.imports));
 for(const m of imports)ck("bound-import:"+m,a.whole_sources.some(s=>s.module===m));
 ck("no-holes",!/(^|\s)(sorry|admit)(\s|$)/m.test(src));ck("no-new-axiom",!/^axiom\s/m.test(src));
 ck("no-native-eval",!/native_decide|run_tac|#eval/.test(src));ck("limits",src.includes("maxHeartbeats 8000000")&&src.includes("maxRecDepth 10000"));
 for(const n of ["caps_eighteen_high_inlet","caps_seventeen_low_inlet","caps_seventeen_low_inlet_sum","caps_large_third_inlet_implications"]) {
  ck(n+":caps",own[n].type.includes("(hc : capsB width rows = true)"));ck(n+":base",own[n].type.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)"));
  ck(n+":width",own[n].type.includes("(hw : 5 ≤ width)"));ck(n+":inlet",own[n].type.includes("highCarryAt (rows.getD (b+73) []) (scalarCarry (b+73)) 3"));
 }
 for(const i of [0,1,2,3])ck("column:"+i,own.run_large_third_equations.full.includes("columns "+i+" (by omega)"));
 const ri=a.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal73WholeSuffix.Run").body.split("∧").map(s=>s.trim());
 ck("run-bounded-selector",ri[9].startsWith("(∀ i, i ≤ width → Bounded (trace i))"));ck("run-column-selector",ri[10].startsWith("∀ i, i < width →"));
 const bi=a.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal73WholeSuffix.Bounded").body.split("∧").map(s=>s.trim());
 for(const [i,v]of[[1,"s.hiA ≤ 1"],[2,"s.loB ≤ 1"],[3,"s.hiB ≤ 1"],[4,"s.loC ≤ 1"],[5,"s.hiC ≤ 1"]])ck("bound-selector:"+i,bi[i]===v);
 ck("actual-run",own.caps_eighteen_high_inlet.body.includes("(caps_run width rows hc b hb (by omega))"));
 ck("incoming18",own.caps_eighteen_high_inlet.body.includes("Terminal73IncomingColumns.caps_third73_eighteen_next_le_nine"));
 ck("incoming17",own.caps_seventeen_low_inlet.body.includes("Terminal73IncomingColumns.caps_third73_seventeen_next_ge_eight"));
 ck("no-empty-claim",!src.includes("EmptyCertificate")&&!src.includes("EmptyAbove"));
 ck("zero-invocations",p.physical_evaluations===0&&p.native_invocations===0);
 ck("consumed-status",p.synchronized_attempt==="INVOKED_OUTCOME_UNAVAILABLE_NO_RETRY");
 return {schema:"p196-terminal73-outgoing-fourth-static-comparison-v1",status:checks.every(x=>x.pass)?"STATIC_SOURCE_API_PASS_NATIVE_NOT_INVOKED":"STATIC_SOURCE_API_FINDINGS",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
