function checkFifthThirteen(A,P,S,H){
 const base=(function checkSourceApi(A,H){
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
})(A,H);
 const checks=base.checks.slice(), ck=(id,pass)=>checks.push({id,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("counts-exact",eq(A.counts,{own:11,called:18,whole_sources:17,prints:9}));
 for(const s of S.sources){
  const whole=A.whole_sources.find(x=>x.module===s.module);
  ck("subject-pin:"+s.module,eq(s.source,whole.pin));
  const imports=[...whole.source_text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  ck("subject-import-list:"+s.module,eq(imports,s.imports.map(x=>x.module)));
  for(const i of s.imports)ck("subject-import-pin:"+s.module+":"+i.module,
   eq(i.source,A.whole_sources.find(x=>x.module===i.module)?.pin));
  ck("unchanged-heartbeats:"+s.module,whole.source_text.includes("set_option maxHeartbeats 8000000"));
  ck("unchanged-rec-depth:"+s.module,whole.source_text.includes("set_option maxRecDepth 10000"));
 }
 const alg=A.whole_sources[0],tr=A.whole_sources[1],act=A.whole_sources[2];
 ck("pure-algebra-single-import",(alg.source_text.match(/^import /gm)||[]).length===1);
 ck("transport-direct-late-import",tr.source_text.includes("import P196.W20ScalarT240.LatePrefixTransport\n"));
 ck("transport-explicit-zero-cuts",A.own.find(x=>x.name==="caps_phase76_120413_candidate_profile_of_cuts").type.includes("(hcut77 :")&&A.own.find(x=>x.name==="caps_phase76_120413_candidate_profile_of_cuts").type.includes("(hcut79 :"));
 const endpoint=A.own.find(x=>x.name==="caps_phase76_120413_candidate_profile");
 ck("actual-no-added-zero-cut-premises",!endpoint.type.includes("(hcut"));
 ck("actual-exact-width",endpoint.type.includes("(hw : 6≤width)"));
 ck("actual-exact-candidate-set",endpoint.type.includes("w=9 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18"));
 ck("actual-exact-entry",endpoint.type.includes(".take 6=[1,2,0,4,13,w]"));
 ck("actual-low-profile-projection",endpoint.body.includes("unfold LowFourthProfile at profile"));
 ck("actual-return-cut-supplier",endpoint.body.includes("caps_phase77_four_eight_inlet_zero"));
 ck("actual-required-cuts-supplied",endpoint.body.includes("hentry zero77 zero79"));
 ck("native-counts",eq(P.counts,{new_sources:2,accepted_import_modules:28,total_modules:30,prints:8}));
 ck("native-subjects",eq(P.subjects.map(x=>x.module),S.sources.slice(0,2).map(x=>x.module)));
 ck("actual-excluded",P.excluded_subjects[0].module===act.module&&!P.dependency_order.includes(act.module));
 ck("native-order-unique",new Set(P.dependency_order).size===30);
 for(const m of P.dependency_order)for(const i of P.complete_import_map[m]||[])
  ck("native-import-order:"+m+":"+i,i==="Std"||(P.dependency_order.indexOf(i)>=0&&P.dependency_order.indexOf(i)<P.dependency_order.indexOf(m)));
 ck("first-leaf",P.first_leaf.count===7&&P.first_leaf.new_sources===1&&P.first_leaf.accepted_import_modules===6&&P.first_leaf.prints===7);
 ck("late-hydration-exact-record",P.current_late_hydration.record.status==="EXACT_OFFICIAL_RAW_VERIFIED_AND_INSTALLED_READ_ONLY");
 ck("no-agent-native-action",P.new_native_invocations===0&&P.accepted_source_recompilation===0);
 return{schema:"p196-terminal76-fifth-thirteen-source-api-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
