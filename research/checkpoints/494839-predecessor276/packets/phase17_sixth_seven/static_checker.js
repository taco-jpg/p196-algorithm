function check(api,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),sources=new Map(api.whole_sources.map(s=>[s.path,s]));
 for(const s of sources.values())ck("whole:"+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
 for(const r of [...api.own,...api.called]){
  const s=sources.get(r.source_file);ck("present:"+r.qualified_name,!!s);if(!s)continue;
  ck("source:"+r.qualified_name,r.source.git_blob===s.pin.git_blob);
  ck("full_span:"+r.qualified_name,s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck("byte_span:"+r.qualified_name,H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  ck("reassembly:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck(k+"_pin:"+r.qualified_name,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));
 }
 const fresh=api.whole_sources.filter(s=>s.status==="NEW_NOT_INVOKED");
 ck("one_new_subject",fresh.length===1);const t=fresh[0].source_text;
 ck("eight_owned",api.own.length===8);
 ck("twenty_two_called",api.called.length===22);
 ck("thirteen_whole",api.whole_sources.length===13);
 ck("two_audits",JSON.stringify(t.match(/^#print axioms .+$/gm))===JSON.stringify(api.prints)&&api.prints.length===2);
 ck("no_unsound_shortcuts",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(t));
 ck("one_sixteen_assignment_certificate",(t.match(/decide \+kernel/g)||[]).length===1&&t.includes("theorem seventeen_trace : ∀ a b c d : Fin 2"));
 ck("full18",t.includes("row18 a=[1,15,12,18,16,14+a.val]"));
 ck("full19",t.includes("row19 a b=[6,7,9,12,16,12+a.val]"));
 ck("full20",t.includes("row20 a b c=[12,15,9,5,14,5+2*a.val+c.val]"));
 ck("full21",t.includes("row21 a b c d=[9,5,15,10,10+2*a.val+c.val]"));
 for(const p of [17,18,19,20])ck("actual_transport_"+p,t.includes("    "+p+" (by decide) 6 (by decide) hw "+(p===20?5:6)+" (by decide)"));
 const th=api.own.find(x=>x.name==="caps_phase17_1076987_excluded");
 ck("same_caps_base",th.type.includes("(hc : capsB width rows=true)")&&th.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)"));
 ck("width_six",th.type.includes("(hw : 6≤width)"));
 ck("literal_full_entry",th.type.includes("(hentry : (rows.getD (base+17) []).take 6=[10,7,6,9,8,7]) : False"));
 ck("no_extra_carry_premise",!th.type.includes("hcut")&&!th.type.includes("highCarryAt"));
 ck("actual_fourth_projection",t.includes("have fourth : (rows.getD (base+21) []).getD 3 0=10"));
 ck("actual_fifth_projection",t.includes("have fifth : (rows.getD (base+21) []).getD 4 0=10+2*a.val+c.val"));
 ck("accepted_fourth_cover",t.includes("Terminal21FifteenFourth.caps_phase21_fifteen_fourth_cover")&&t.includes("rw [fourth] at cover"));
 ck("actual_suffix_recurrence",t.includes("highCarryAt_eq (rows.getD (base+21) [])\n    (scalarCarry (base+21)) 4"));
 ck("final_same_row_rewrite",t.includes("rw [cut21,fifth] at rec21"));
 ck("source_owned_only",api.whole_sources.filter(s=>s.status==="ROOT_FIRST_NATIVE_ACCEPTED_REUSE_ONLY").length===2);
 ck("exact_import",t.startsWith("import P196.W20ScalarT240.Terminal21FifteenFourthActual\n"));
 return {schema:"phase17-nine-eight-seven-static-comparison-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,compiler_calls:0,diagnostic_calls:0,physical_predicate_calls:0,graph_replays:0};
}
