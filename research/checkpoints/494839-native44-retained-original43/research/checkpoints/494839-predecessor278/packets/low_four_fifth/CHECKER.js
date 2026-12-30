function check(api,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const map=new Map(api.whole_sources.map(s=>[s.path,s]));
 for(const s of map.values())ck("whole:"+s.module,eq(H.pin(s.source_text),s.pin));
 for(const r of [...api.own,...api.called]){
  const s=map.get(r.source_file);ck("source:"+r.qualified_name,!!s&&eq(r.source,s.pin));
  ck("span:"+r.qualified_name,!!s&&s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck("bytes:"+r.qualified_name,!!s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  ck("reassembly:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck(k+"_pin:"+r.qualified_name,eq(H.pin(r[k]),r[k+"_pin"]));
 }
 ck("own18",api.own.length===18);ck("called30",api.called.length===30);ck("whole13",api.whole_sources.length===13);ck("audits6",api.prints.length===6);
 const alg=api.whole_sources.find(s=>s.module.endsWith(".Terminal17LowFourFifthAlgebra")).source_text;
 const act=api.whole_sources.find(s=>s.module.endsWith(".Terminal17LowFourFifthActual")).source_text;
 ck("pure_pin",H.pin(alg).git_blob==="316cce56ab04a557ccc2201951eb3094a8904122");
 ck("actual_pin",H.pin(act).git_blob==="430c7367e940bc06846d69b30de3a951c3510e99");
 ck("three_finite_certificates",(alg.match(/decide \+kernel/g)||[]).length===3);
 ck("no_shortcuts",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(alg+act));
 ck("current_6b73_import",api.whole_sources.find(s=>s.module.endsWith(".Terminal13LowFourthThreeExcluded")).pin.git_blob==="6b73aad7546032b056df17c06ba7d6441c9f079f");
 ck("no_new_native_claim",api.status==="SOURCE_ONLY_NOT_INVOKED");
 for(const phase of [17,18,19,20])ck("late_phase:"+phase,act.includes("    "+phase+" (by decide) 5 (by decide) hw "+(phase===20?4:5)+" (by decide)"));
 ck("moving16_crop",act.includes("    16 (by decide) 6 (by decide) hw 5 (by decide)"));
 ck("same_actual16_cut6",act.includes("a.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6"));
 ck("actual17_cut5",act.includes("a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5"));
 ck("actual21_cut4",act.includes("(scalarCarry (base+21)) 4)/10 at recurrence"));
 ck("actual17_cut5_literal",act.includes("(scalarCarry (base+17)) 5)/10 at recurrence"));
 ck("moving_target_modulo",act.includes("show (base+16+1)%240=base+17 by omega"));
 ck("moving_cut6",act.includes("    6 (by decide) hw low16 high16"));
 ck("dual_existing",act.includes("MovingColumnDualTrap.moving_no_dual_trap"));
 ck("phase21_existing",act.includes("Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded"));
 ck("boundary_width_existing",act.includes("Terminal11LowWidthBoundary.caps_low11_width_six"));
 const p=api.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal13LowFifth.Profile");
 const lines=p.body.split("\n").filter(l=>/^  \(k=/.test(l));
 ck("retained16",lines.length===16);
 const fourths=[3,4,8,9,3,4,3,4,8,9,3,4,11,12,11,12];
 for(let i=0;i<lines.length;i++){
  const row=lines[i].match(/q17=\[([0-9,]+)\]/);
  ck("fourth:"+i,!!row&&Number(row[1].split(",")[3])===fourths[i]);
  if(fourths[i]===4){
   ck("fourth4_entry:"+i,lines[i].includes("q17=[10,7,6,4]")&&lines[i].includes("e=0"));
   ck("fourth4_predecessor:"+i,lines[i].includes("q16=[17,2,14,1,3]")||lines[i].includes("q16=[17,2,14,1,12]"));
  }
 }
 const finalNames=["caps_low11_phase17_fourth_four_fifth_two_excluded","caps_low11_phase17_fourth_four_fifth_range"];
 for(const n of finalNames){const r=api.own.find(r=>r.name===n);ck("width_free:"+n,!r.type.includes("≤width"));ck("original_caps:"+n,r.type.includes("(hc : capsB width rows=true)"));ck("same_base:"+n,r.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)"));}
 for(const literal of ["row21 2 1 b c d=[9,5,13,10+c.val]","j.val=1 ∧ v.val=9 ∧ a.val=0","2≤(moving17 j v a).getD 4 0"])ck("algebra_literal:"+literal,alg.includes(literal));
 return {schema:"low17-fourth4-new-source-static-comparison-v1",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,qualification:"Byte/source/API/import/call and retained-case projection only. No new finite proposition, physical predicate, query, graph, or compiler evaluated."};
}