function checkFourteenPacket(H,api,sourceMap,subjects){
 const checks=[];
 function check(name,ok,detail={}){checks.push({name,pass:!!ok,...detail});}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 const all={...sourceMap};for(const s of subjects)all[s.module]=s;
 for(const s of Object.values(all)){
  check("whole_source_pin:"+s.module,eq(H.pin(s.text),s.pin));
 }
 const records=[...api.own,...api.called];
 for(const [i,r]of records.entries()){
  const s=all[r.module],k=String(i)+":"+r.module+":"+r.name;
  check("source_present:"+k,!!s);if(!s)continue;
  check("source_pin:"+k,eq(s.pin,r.source));
  check("physical_path:"+k,s.path===r.source_file,{path:r.source_file});
  const rawSpan=r.span,range={start_byte:rawSpan.start_byte??rawSpan.byte_start,end_byte:rawSpan.end_byte??rawSpan.byte_end},bytes=H.utf8(s.text);
  check("span_bounds:"+k,Number.isInteger(range.start_byte)&&Number.isInteger(range.end_byte)&&range.start_byte>=0&&range.end_byte<=bytes.length&&range.start_byte<range.end_byte);
  check("full_span:"+k,eq(Array.from(bytes.slice(range.start_byte,range.end_byte)),Array.from(H.utf8(r.full))));
  check("declaration_reconstruction:"+k,r.type+r.separator+r.body===r.full);
  check("full_pin:"+k,eq(H.pin(r.full),r.full_pin));
  check("type_pin:"+k,eq(H.pin(r.type),r.type_pin));
  check("body_pin:"+k,eq(H.pin(r.body),r.body_pin));
 }
 check("exact_own_count",api.own.length===13);
 check("exact_called_count",api.called.length===191);
 check("exact_whole_count",Object.keys(all).length===34);
 check("exact_print_count",api.prints.length===7);
 for(const p of api.prints)check("print_resolves:"+p.name,api.own.some(r=>r.module===p.module&&r.name===p.name));
 for(const s of subjects){
  check("no_unproved_or_unsafe:"+s.module,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.text.replace(/^#print axioms .*$/gm,"")));
  for(const m of s.text.matchAll(/^import (\S+)$/gm))check("direct_import_available:"+s.module+":"+m[1],!!all[m[1]]);
  check("same_namespace:"+s.module,s.text.includes("namespace W20ScalarT240.Terminal73FourteenNine"));
 }
 const own=Object.fromEntries(api.own.map(r=>[r.name,r]));
 check("bad76_exact",own.bad76.body.trim()==="[[1,2,12,17],[1,2,12,18],[1,2,13,9],[1,2,14,0]]");
 check("bad77_exact",own.bad77.body.trim()==="[[3,5,11],[3,5,12],[3,6,3],[3,6,4],[3,7,5]]");
 check("bad78_exact",own.bad78.body.trim()==="[[7,11],[7,12],[7,14]]");
 for(const n of ["caps_fourteen_nine_phase76","caps_fourteen_nine_excluded","caps_third14_fourth_sharp"]){
  const t=own[n].type;
  check("actual_caps:"+n,t.includes("(hc : capsB width rows = true)"));
  check("same_base:"+n,t.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)"));
  check("width5:"+n,t.includes("(hw : 5 ≤ width)"));
  check("same_third14:"+n,t.includes("(hz : (rows.getD (b+73) []).getD 2 0 = 14)"));
 }
 check("same_fourth9_exclusion",own.caps_fourteen_nine_excluded.type.includes("(hy : (rows.getD (b+73) []).getD 3 0 = 9)"));
 check("whole_actual_outgoing",own.caps_fourteen_nine_phase76.body.includes("Terminal73WholeSuffix.caps_run width rows hc b hb"));
 check("old_exact_inlet_reused",own.caps_fourteen_nine_phase76.body.includes("Terminal73MiddleThird.caps_third14_fourth"));
 check("canonical_cut4",own.outgoing_run_fourteen_nine.type.includes("(hin : (s 4).hiA = 0)"));
 check("uniform_actual_called",own.caps_bad76_excluded.body.includes("Terminal76Boundary.caps_return_cover"));
 check("uniform_third_conjunct",own.caps_bad76_excluded.body.includes("width rows hc b hb (by omega)).2.2.1"));
 check("late76_same_four_cell_source",own.caps_bad76_excluded.body.includes("76 (by decide) (by decide) 4 (by decide) hw"));
 check("late77_same_three_cell_source",own.caps_bad76_excluded.body.includes("77 (by decide) (by decide) 3 (by decide)"));
 check("project_after_actual77",own.caps_bad76_excluded.body.includes("congrArg (fun q : List Nat => q.take 2) forward77.2"));
 check("finite76_all_input_memberships",own.fourteen_step76.type.includes("(hq : q ∈ bad76)")&&own.fourteen_step76.type.includes("(hc : c ≤ 1)"));
 check("finite77_all_input_memberships",own.fourteen_step77.type.includes("(hq : q ∈ bad77)")&&own.fourteen_step77.type.includes("(hc : c ≤ 1)"));
 check("symbolic76_reflexivity",own.fourteen_step76.body.includes("rcases hq with rfl")&&own.fourteen_step76.body.includes("exact Or.inl rfl"));
 check("symbolic77_reflexivity",own.fourteen_step77.body.includes("rcases hq with rfl")&&own.fourteen_step77.body.includes("exact Or.inl rfl"));
 check("width4_bad76",own.caps_bad76_excluded.type.includes("(hw : 4 ≤ width)"));
 check("actual_false_endpoint",own.caps_fourteen_nine_excluded.type.includes(": False"));
 check("new_upper8",own.caps_third14_fourth_sharp.type.includes("getD 3 0 ≤ 8"));
 check("old_lower5_retained",own.caps_third14_fourth_sharp.type.includes("5 ≤"));
 check("no_query_or_native",Object.values(api.invocations).every(v=>v===0));
 const chain=api.called.find(r=>r.name==="Chain"&&r.module.endsWith(".Terminal76BoundaryRange"));
 check("Chain_signature_split",chain.type==="def Chain (x c d e f : Nat) : Prop ");
 check("Chain_body_retains_lets",chain.body.includes("let y :=")&&chain.body.includes("let w :="));
 return {schema:"p196-terminal73-fourteen-nine-author-static-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,scope:"Whole source/API byte identity and exact same-row supplier architecture; no physical, query, guard or native evaluation."};
}
