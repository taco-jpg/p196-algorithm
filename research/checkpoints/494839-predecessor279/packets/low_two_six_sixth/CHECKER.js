function checkPacket(api,inverse,H){
 const checks=[]; const add=(id,ok)=>checks.push({id,pass:!!ok});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const source=new Map(api.whole_sources.map(s=>[s.module,s]));
 for(const s of api.whole_sources){
  add("whole-pin:"+s.module,same(H.pin(s.source_text),s.pin));
  add("whole-status:"+s.module,["NOT_INVOKED","ACCEPTED_REUSE_ONLY"].includes(s.status));
 }
 for(const d of [...api.own,...api.called]){
  const s=source.get(d.module);
  add("source-pin:"+d.qualified_name,!!s&&same(s.pin,d.source));
  add("source-path:"+d.qualified_name,!!s&&s.path===d.source_file);
  add("span-text:"+d.qualified_name,!!s&&s.source_text.slice(d.span.char_start,d.span.char_end)===d.full);
  add("span-byte:"+d.qualified_name,!!s&&H.utf8(s.source_text.slice(0,d.span.char_start)).length===d.span.byte_start&&H.utf8(s.source_text.slice(0,d.span.char_end)).length===d.span.byte_end);
  add("full-pin:"+d.qualified_name,same(H.pin(d.full),d.full_pin));
  add("type-pin:"+d.qualified_name,same(H.pin(d.type),d.type_pin));
  add("body-pin:"+d.qualified_name,same(H.pin(d.body),d.body_pin));
  add("declaration-assembly:"+d.qualified_name,d.type+d.separator+d.body===d.full);
 }
 for(const x of api.instances){
  const s=api.whole_sources.find(s=>s.path===x.source_file);
  add("instance-pin:"+x.name,same(H.pin(x.full),x.full_pin));
  add("instance-span:"+x.name,!!s&&s.source_text.slice(x.span.char_start,x.span.char_end)===x.full);
 }
 const ownTexts=api.whole_sources.filter(s=>s.status==="NOT_INVOKED");
 for(const s of ownTexts){
  add("no-hole:"+s.module,!/\b(sorry|admit|axiom|unsafe)\b/.test(s.source_text));
  add("no-native-oracle:"+s.module,!/native_decide|extern|run_tac|#eval/.test(s.source_text));
  add("bounded-options:"+s.module,s.source_text.includes("set_option maxHeartbeats 8000000")&&s.source_text.includes("set_option maxRecDepth 100000"));
  const prints=[...s.source_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  add("audit-list:"+s.module,same(prints,api.prints.filter(p=>p.module===s.module).map(p=>p.selector)));
  for(const p of prints)add("audit-owned:"+s.module+":"+p,api.own.some(d=>d.module===s.module&&d.name===p&&d.visibility==="public"));
 }
 const pure=ownTexts.find(s=>s.module.endsWith("Algebra")), actual=ownTexts.find(s=>s.module.endsWith("Actual"));
 add("pure-import-boundary",pure.source_text.startsWith("import P196.W20ScalarT240.Terminal76BoundaryAlgebra\nimport P196.W20ScalarT240.MovingColumnDeadEnds\n"));
 add("actual-current-fourth3",actual.source_text.startsWith("import P196.W20ScalarT240.Terminal13LowTwoSixSixthAlgebra\nimport P196.W20ScalarT240.Terminal13LowFourthThreeExcluded\n"));
 add("current-fourth3-pin",source.get("P196.W20ScalarT240.Terminal13LowFourthThreeExcluded").pin.git_blob==="6b73aad7546032b056df17c06ba7d6441c9f079f");
 add("generic-dead-end-pin",source.get("P196.W20ScalarT240.MovingColumnDeadEnds").pin.git_blob==="1916a7f10d400c18816cf4be71c6e6ab73ffc8b4");
 add("generic-column-pin",source.get("P196.W20ScalarT240.Terminal73WholeIncomingDefs").pin.git_blob==="11a350ce563d08f8fbbf0bb869311969849cb8ad");
 for(const suffix of ["13","15","17"])add("literal-cut-normalization:"+suffix,actual.source_text.includes(" at rec"+suffix));
 for(const call of ["row14 j X a","row15 j X a b","row16 j X a b c","row17 j X a b c d"])add("same-row-transport:"+call,actual.source_text.includes(call));
 const exclusion=api.own.find(d=>d.name==="caps_low11_low13_six_nine_excluded");
 add("exclusion-original-caps",exclusion.type.includes("(hc : capsB width rows=true)"));
 add("exclusion-original-low11",exclusion.type.includes("[1,7,5*k11.val]"));
 add("exclusion-source-fifth",exclusion.type.includes("(base+13) []).getD 4 0=6"));
 add("exclusion-source-sixth",exclusion.type.includes("(base+13) []).getD 5 0=9"));
 add("exclusion-no-fourth-premise",!exclusion.type.includes("base+17"));
 add("exclusion-no-width-premise",!exclusion.type.includes("≤width"));
 add("width-boundary-branch",actual.source_text.includes("by_cases hw6 : width=6"));
 add("width-boundary-actual-exits",actual.source_text.includes("rw [hw6] at loExit hiExit"));
 add("generic-column-reuse",pure.source_text.includes("MovingColumnDeadEnds.column_no_high_dead_end s r x y z column"));
 add("no-enumeration-source",!actual.source_text.includes("decide +kernel"));
 for(const pair of [["old_algebra","old_algebra_text"],["current_algebra","current_algebra_text"],["old_actual","old_actual_text"],["current_actual","current_actual_text"]])
  add("preseal-full-pin:"+pair[0],same(H.pin(inverse[pair[1]]),inverse[pair[0]]));
 add("preseal-current-pure",inverse.current_algebra_text===pure.source_text);
 add("preseal-current-actual",inverse.current_actual_text===actual.source_text);
 return {schema:"frontier.static-source-comparison.v1",scope:"Source, complete type/body/span pins, exact supplier binding, source history, and original-row contract checks only. No Lean, finite predicate, physical calculation, or graph execution.",checks,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length};
}
