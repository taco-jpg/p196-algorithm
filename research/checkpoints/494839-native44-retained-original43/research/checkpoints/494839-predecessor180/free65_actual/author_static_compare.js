function free65ActualStaticComparison(input,H){
 const checks=[];const ck=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);};
 const bytes=s=>{const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const {sourceMap,api,finiteApi}=input;const src=sourceMap["source/P196/W20ScalarT240/Terminal22Selected16Free65Actual.lean.txt"].text;
 for(const[path,r]of Object.entries(sourceMap)){ck("source.pin."+path,eq(H.pin(r.text),r.pin));ck("source.imports."+path,[...r.text.matchAll(/^import (\S+)$/gm)].every(x=>/^[A-Za-z_][A-Za-z0-9_.]*$/.test(x[1])));}
 const records=[...api.own,...api.called];
 for(const r of records){
  const key=r.module+"."+r.name;
  ck("api.full."+key,eq(H.pin(r.full),r.full_pin));
  ck("api.type."+key,eq(H.pin(r.type),r.type_pin));
  ck("api.body."+key,eq(H.pin(r.body),r.body_pin));
  ck("api.reconstruct."+key,r.type+r.separator+r.body===r.full);
  ck("api.interval.size."+key,r.end_byte-r.start_byte===r.full_pin.bytes);
  if(sourceMap[r.source_file]){
   const row=sourceMap[r.source_file],buf=bytes(row.text),piece=bytes(r.full);
   ck("api.whole_source."+key,eq(row.pin,r.source));
   ck("api.source_interval."+key,eq(buf.slice(r.start_byte,r.end_byte),piece));
  }else{
   const original=finiteApi.records.filter(q=>q.name===r.qualified_name);
   ck("api.retained_unique."+key,original.length===1);
   const q=original[0];
   ck("api.retained_full."+key,q.full===r.full&&eq(q.full_pin,r.full_pin));
   ck("api.retained_source."+key,eq(q.source_pin,r.source)&&q.source_module===r.module);
   ck("api.retained_offsets."+key,q.byte_start===r.start_byte&&q.byte_end===r.end_byte);
   ck("api.retained_split."+key,q.signature===r.type&&q.separator===r.separator&&q.body+"\n"===r.body);
  }
 }
 const imports=[...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 ck("own.imports",eq(imports,["P196.W20ScalarT240.Terminal22Selected16Free65Finite","P196.W20ScalarT240.Terminal22Selected16ShorterProvidersConsumer","P196.W20ScalarT240.Terminal53Stronger79ForestConsumer"]));
 ck("own.namespace",src.includes("namespace W20ScalarT240.Terminal22Selected16Free65\n"));
 ck("own.count",api.own.length===9);
 ck("own.theorem_count",api.own.filter(r=>r.kind==="theorem").length===7);
 const prints=[...src.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 ck("own.prints",eq(prints,api.own.filter(r=>r.kind==="theorem").map(r=>r.name)));
 ck("own.no_escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src.replace(/^#print axioms .+$/gm,"")));
 ck("own.resource_limits",src.includes("set_option maxHeartbeats 4000000\n")&&src.includes("set_option maxRecDepth 10000\n"));
 const get=n=>api.own.find(r=>r.name===n);
 ck("early.scope52",get("caps_free65_early_forward").type.includes("(hs52 : s≤52)"));
 ck("early.scope25",get("caps_free65_early_forward").type.includes("(hs25 : 25≤s)"));
 ck("early.same_actual_inputs",src.includes("width rows hc b hb s hs52 (thirdDepth s) (by omega) (by omega)"));
 ck("early.true_gate",src.includes("(fun _ _ => true) (oneGuard (s+1)) hsrc rfl target_guard (steps s hs25 hs52)"));
 ck("early.one_stop",src.includes("stops.one (s+1) (by omega) (by omega) hOne"));
 ck("early.two_stop",src.includes("stops.two (s+1) (by omega) (by omega) hTwo"));
 ck("early.three_stop",src.includes("stops.three (s+1) (by omega) (by omega) hStop"));
 ck("early.join_split",src.includes("List.mem_append.mp hThree"));
 ck("early.depth_schedule",src.includes("have depth_next := thirdDepth_next s (by omega) hs52"));
 ck("early.exact_guard",src.includes("have actual_guard := caps_shorter_guards width rows hc b hb hw15 h27 h36"));
 ck("sequence.induction",get("caps_free65_reaches53").body.includes("induction n with"));
 ck("sequence.bound53",get("caps_free65_reaches53").body.includes("have reach : ∀ n : Nat, s+n≤53"));
 ck("sequence.same_row",get("caps_free65_reaches53").body.includes("stops (s+n) (by omega) (by omega) previous"));
 ck("sequence.depth7",get("caps_free65_reaches53").type.includes("(rows.getD (b+53) []).take 7∈at 53"));
 ck("late.reuse",get("caps_free65_late_excluded").body.includes("Terminal53Stronger79.caps_late_negative_forest_excluded\n    width rows hc b hb hw15 forests lateSteps empty65"));
 ck("late.no_early_call",!get("caps_free65_late_excluded").body.includes("caps_guarded_triple"));
 ck("provider.explicit",get("caps_free65_phase25_excluded_of_provider").type.includes("(C : ProviderCertificate) (subsets : ShorterStopSubsets C)"));
 ck("entry.explicit_stops",get("caps_free65_phase25_excluded").type.includes("(stops : ShorterStopsExcluded rows b)"));
 ck("entry.excludes_no_asserted_member",get("caps_free65_phase25_excluded").type.includes(".take 14∉at 25"));
 for(const r of api.own.filter(r=>r.kind==="theorem")){
  ck("actual_caps."+r.name,r.type.includes("(hc : capsB width rows=true)"));
  ck("actual_base."+r.name,r.type.includes("(hb : b=0 ∨ b=80 ∨ b=160)"));
  ck("actual_width."+r.name,r.type.includes("(hw15 : 15≤width)"));
 }
 const late=api.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal53Stronger79.caps_late_negative_forest_excluded");
 ck("late.called_range",late.type.includes("53≤s → s≤64")&&late.type.includes("terminalGuard (s+1)"));
 ck("late.called_endpoint",late.type.includes("hempty65")&&late.type.includes(".take 7"));
 const term=api.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal53Stronger79.terminalGuard");
 ck("late.live65",term.body.includes("if s=65")&&term.body.includes("Terminal65FourPrefixThrough79.live65"));
 const guard=api.called.find(r=>r.module.endsWith(".Terminal22Selected16Free65Guards")&&r.name==="oneGuard");
 const inherited=api.called.find(r=>r.module.endsWith(".Terminal22Preimage171EarlierGuards")&&r.name==="oneGuard");
 ck("guard.same_extended",guard.body.trim()===inherited.body.trim());
 return {schema:"p196-selected16-free65-actual-author-comparison-v1",status:"ALL_STATIC_CHECKS_PASS_SOURCE_ONLY_NOT_INVOKED",checks,counts:{checks:checks.length,own:api.own.length,called:api.called.length,whole_source_files:Object.keys(sourceMap).length,axiom_commands:prints.length},complete_api_records:records,whole_source_identities:Object.entries(sourceMap).map(([path,r])=>({path,module:r.module,...r.pin})),qualification:"Text identities, source contracts and explicit obligations only; no Lean, fixture, query, extraction, recurrence or feasibility evaluation."};
}
