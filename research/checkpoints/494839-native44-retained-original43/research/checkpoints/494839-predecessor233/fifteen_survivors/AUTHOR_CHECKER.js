function checkFifteenSurvivorsPacket(H,api,sourceMap,subjects,inherited){
 const checks=[];
 function check(name,ok,detail={}){checks.push({name,pass:!!ok,...detail});}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 const all={...sourceMap};for(const s of subjects)all[s.module]=s;
 for(const s of Object.values(all))check("whole_source_pin:"+s.module,eq(H.pin(s.text),s.pin));
 const records=[...api.own,...api.called];
 for(const [i,r]of records.entries()){
  const s=all[r.module],k=String(i)+":"+r.module+":"+r.name;
  check("source_present:"+k,!!s);if(!s)continue;
  check("source_pin:"+k,eq(s.pin,r.source));
  check("physical_path:"+k,s.path===r.source_file,{path:r.source_file});
  const raw=r.span,range={start_byte:raw.start_byte??raw.byte_start,end_byte:raw.end_byte??raw.byte_end},bytes=H.utf8(s.text);
  check("span_bounds:"+k,Number.isInteger(range.start_byte)&&Number.isInteger(range.end_byte)&&range.start_byte>=0&&range.end_byte<=bytes.length&&range.start_byte<range.end_byte);
  check("full_span:"+k,eq(Array.from(bytes.slice(range.start_byte,range.end_byte)),Array.from(H.utf8(r.full))));
  check("declaration_reconstruction:"+k,r.type+r.separator+r.body===r.full);
  check("full_pin:"+k,eq(H.pin(r.full),r.full_pin));
  check("type_pin:"+k,eq(H.pin(r.type),r.type_pin));
  check("body_pin:"+k,eq(H.pin(r.body),r.body_pin));
 }
 const oldRecords=[...inherited.called,...inherited.own];
 check("exact_called_count",api.called.length===190&&oldRecords.length===190);
 for(const [i,r]of oldRecords.entries()){
  const n=api.called[i];
  check("inherited_whole_type_body:"+i,n.full===r.full&&n.type===r.type&&n.separator===r.separator&&n.body===r.body&&eq(n.source,r.source)&&eq(n.span,r.span));
 }
 check("exact_own_count",api.own.length===14);
 check("exact_whole_count",Object.keys(all).length===34);
 check("exact_print_count",api.prints.length===11);
 for(const p of api.prints)check("print_resolves:"+p.name,api.own.some(r=>r.module===p.module&&r.name===p.name));
 for(const s of subjects){
  check("no_unproved_or_unsafe:"+s.module,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.text.replace(/^#print axioms .*$/gm,"")));
  for(const m of s.text.matchAll(/^import (\S+)$/gm))check("direct_import_available:"+s.module+":"+m[1],!!all[m[1]]);
  check("same_namespace:"+s.module,s.text.includes("namespace W20ScalarT240.Terminal73FifteenSurvivors"));
 }
 const byName=Object.fromEntries(api.own.map(r=>[r.name,r]));
 for(const n of ["outgoing_run_fifteen_small","caps_fifteen_twelve_phase76","caps_fifteen_twelve_excluded","caps_third15_fourth13","caps_third15_phase76_profile","caps_phase76_1201_excluded","caps_third15_final_profile"])check("endpoint_present:"+n,!!byName[n]);
 for(const n of ["caps_fifteen_twelve_phase76","caps_fifteen_twelve_excluded","caps_third15_fourth13","caps_third15_phase76_profile","caps_third15_final_profile"]){
  const t=byName[n].type;
  check("same_caps:"+n,t.includes("(hc : capsB width rows = true)"));
  check("same_base:"+n,t.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)"));
  check("width5:"+n,t.includes("(hw : 5 ≤ width)"));
  check("same_third15:"+n,t.includes("(hz : (rows.getD (b+73) []).getD 2 0 = 15)"));
 }
 check("uses_canonical_actual_run",subjects[0].text.includes("Terminal73WholeSuffix.actualState b")&&subjects[0].text.includes("Terminal73WholeSuffix.caps_run width rows hc b hb"));
 check("existing_1200_exclusion_reused",byName.caps_fifteen_twelve_excluded.body.includes("Terminal73FifteenSeventeen.caps_phase76_1200_excluded"));
 check("existing_12_or13_cover_reused",byName.caps_third15_fourth13.body.includes("Terminal73FifteenSeventeen.caps_third15_fourth_pair"));
 check("unique_fourth13",byName.caps_third15_fourth13.type.endsWith("(rows.getD (b+73) []).getD 3 0 = 13 "));
 check("both_actual_cuts_retained",byName.caps_third15_phase76_profile.type.includes("(scalarCarry (b+73)) 4")&&byName.caps_third15_phase76_profile.type.includes("(scalarCarry (b+75)) 4"));
 check("phase76_affine_profile",byName.caps_third15_phase76_profile.type.includes("[1,2,0,1+2*h+v]"));
 check("twelve_forces_1200",byName.caps_fifteen_twelve_phase76.type.includes("[1,2,0,0]"));
 const closure=byName.caps_phase76_1201_excluded.full;
 for(const s of [76,77,78])check("late_phase_bound:"+s,closure.includes(s+" (by decide) (by decide)"));
 check("genuine_boundary_used",closure.includes("LatePrefixBoundary.caps_phase79_partial_edge"));
 check("actual_modulo_target",closure.includes("((b+80)%240)"));
 check("same_phase0_supplier",closure.includes("caps_next_base_second width rows hc b hb"));
 const expected=[
  ["one_step76","step 76 [1,2,0,1] c = [3,2,1]"],
  ["one_step77","step 77 [3,2,1] c = [7,4,2+c]"],
  ["one_step78","step 78 [7,4,2+x] c = [8,11,6+x]"],
  ["one_step79","(step 79 [8,11,6+x] c).take 2 = [17,2]"]];
 for(const [n,t]of expected){
  check("symbolic_statement:"+n,byName[n].type.includes(t));
  check("symbolic_bit_bound:"+n,byName[n].type.includes("(hc : c ≤ 1)"));
  check("symbolic_reflexivity:"+n,byName[n].body.includes("<;> rfl"));
 }
 for(const [h,v,d]of [[0,1,2],[1,0,3],[1,1,4]]){
  check("remaining_profile:"+h+":"+v,byName.caps_third15_final_profile.type.includes("h="+h+" ∧ v="+v)&&byName.caps_third15_final_profile.type.includes("[1,2,0,"+d+"]"));
 }
 check("no00_is_excluded_by_actual_theorem",byName.caps_third15_final_profile.body.includes("caps_phase76_1201_excluded width rows hc b hb"));
 check("no_query_or_native_claim",Object.values(api.invocations).every(v=>v===0));
 return {schema:"p196-terminal73-fifteen-survivors-author-static-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,scope:"Complete source/API identity and exact actual-context bindings; source-only algebraic proof review. No physical predicate, graph, query, or Lean evaluation."};
}