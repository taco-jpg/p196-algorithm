function check(api,H){
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const sources=new Map(api.whole_sources.map(x=>[x.path,x]));
 for(const s of sources.values())ck("whole:"+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
 for(const r of [...api.own,...api.called]){
  const s=sources.get(r.source_file);ck("present:"+r.qualified_name,!!s);if(!s)continue;
  ck("source:"+r.qualified_name,s.pin.git_blob===r.source.git_blob);
  ck("full_span:"+r.qualified_name,s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck("byte_span:"+r.qualified_name,H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  ck("reassembly:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck(k+"_pin:"+r.qualified_name,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));
 }
 const fresh=api.whole_sources.filter(x=>x.status==="NEW_NOT_INVOKED"),text=fresh.map(x=>x.source_text).join("\n");
 ck("two_subjects",fresh.length===2);ck("14_own",api.own.length===14);ck("19_called",api.called.length===19);
 ck("five_audits",JSON.stringify(fresh.flatMap(x=>x.source_text.match(/^#print axioms .+$/gm)||[]))===JSON.stringify(api.prints)&&api.prints.length===5);
 ck("no_unsound_shortcuts",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(text));
 ck("two_finite_kernel_proofs",(text.match(/decide \+kernel/g)||[]).length===2);
 const actual=fresh.find(x=>x.module.endsWith("Actual")).source_text;
 ck("same_caps",api.own.filter(x=>x.visibility==="public"&&x.module.endsWith("Actual")).every(x=>x.type.includes("(hc : capsB width rows=true)")&&x.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)")));
 ck("width4_later",api.own.find(x=>x.name==="caps_phase21_fifteen_eleven_twelve_excluded").type.includes("(hw : 4≤width)"));
 ck("width5_entry",api.own.filter(x=>x.name.startsWith("caps_phase17_")).every(x=>x.type.includes("(hw : 5≤width)")));
 ck("retains_actual_17_cut",actual.includes("have a1 : a.val=1 := acut.trans hcut"));
 ck("actual_21_gate_internal",actual.includes("Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb"));
 ck("actual_24_recurrence",actual.includes("highCarryAt_eq (rows.getD (base+24) [])")&&actual.includes("rw [cut24] at rec24"));
 ck("keeps_actual_phase19_selector",actual.includes("c (q21.trans (seventeen_return b c d))"));
 ck("typed_getD_projection",actual.includes("have value24 : (rows.getD (base+24) []).getD 3 0=(later24 j a b c).getD 3 0"));
 return {schema:"phase17-nine-eight-high-static-comparison-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,author_invocations:{compiler:0,diagnostic:0,physical_predicate:0,graph_replay:0}};
}
