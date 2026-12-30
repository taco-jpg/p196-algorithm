function checkFifthThirteenNine(A,P,S,H){
 const b=(function checkSourceApi(A,H){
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
})(A,H),checks=b.checks.slice(),ck=(id,pass)=>checks.push({id,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("exact-counts",eq(A.counts,{own:10,called:14,whole_sources:11,prints:8}));
 for(const s of S.sources){
  const w=A.whole_sources.find(x=>x.module===s.module);
  ck("subject-pin:"+s.module,eq(s.source,w.pin));
  ck("subject-imports:"+s.module,eq(s.imports.map(x=>x.module),[...w.source_text.matchAll(/^import (\S+)$/gm)].map(m=>m[1])));
  for(const i of s.imports)ck("import-pin:"+s.module+":"+i.module,eq(i.source,A.whole_sources.find(x=>x.module===i.module)?.pin));
  ck("bounded-options:"+s.module,w.source_text.includes("set_option maxHeartbeats 8000000")&&w.source_text.includes("set_option maxRecDepth 10000"));
 }
 const tr=A.own.find(x=>x.name==="caps_phase76_1204139_next_of_carries"),act=A.own.find(x=>x.name==="caps_phase76_1204139_next");
 ck("transport-width7",tr.type.includes("(hw : 7≤width)"));
 ck("transport-genuine-source-cut6",tr.type.includes("(hsource : highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6=1)"));
 ck("transport-genuine-target-cut5",tr.type.includes("(htarget : highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1)"));
 ck("transport-full-prefix7",tr.body.includes(".take 7=[1,2,0,4,13,9,v]"));
 ck("transport-source-coefficient-bound",tr.body.includes("List.all_eq_true.mp bound76 v member"));
 ck("transport-distinct-next-carries",tr.body.includes("let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 7")&&tr.body.includes("let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 6"));
 ck("typed-sixth-getD",tr.body.includes("have sixth : ((rows.getD (base+77) []).take 6).getD 5 0="));
 ck("actual-width7",act.type.includes("(hw : 7≤width)"));
 ck("actual-no-extra-carry-premise",!act.type.includes("(hsource")&&!act.type.includes("(htarget"));
 ck("actual-exact-prefix",act.type.includes(".take 6=[1,2,0,4,13,9]"));
 ck("actual-same-entry",act.body.includes("(by omega) 9 (Or.inl rfl) hentry"));
 ck("actual-both-cuts",act.body.includes("hw hentry old.2.1 old.2.2"));
 ck("native-counts",eq(P.counts,{new_sources:2,accepted_import_modules:27,total_modules:29,prints:7}));
 ck("native-unique-order",P.dependency_order.length===29&&new Set(P.dependency_order).size===29);
 ck("actual-not-selected",!P.dependency_order.includes(A.whole_sources[2].module));
 ck("unused-boundary-not-selected",!P.dependency_order.includes("P196.W20ScalarT240.LatePrefixBoundary"));
 const accepted=new Set(P.selected_old_rows.map(x=>x.module));accepted.add(P.column_hydration.module);accepted.add(P.late_original.subject.module);
 ck("accepted-inventory-count",accepted.size===27);
 for(const m of P.dependency_order)if(!P.subjects.some(s=>s.module===m))ck("accepted-inventory:"+m,accepted.has(m));
 for(const m of P.dependency_order)for(const i of P.complete_import_map[m]||[])ck("import-order:"+m+":"+i,i==="Std"||(P.dependency_order.indexOf(i)>=0&&P.dependency_order.indexOf(i)<P.dependency_order.indexOf(m)));
 ck("no-native-action",P.new_native_invocations===0&&P.accepted_source_recompilation===0);
 return{schema:"p196-terminal76-fifth-thirteen-nine-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
