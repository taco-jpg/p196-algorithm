function check(api,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const map=new Map(api.whole_sources.map(s=>[s.path,s]));
 for(const s of map.values())ck("whole:"+s.module,eq(H.pin(s.source_text),s.pin));
 for(const r of [...api.own,...api.called]){
  const s=map.get(r.source_file);ck("present:"+r.qualified_name,!!s);if(!s)continue;
  ck("source:"+r.qualified_name,eq(r.source,s.pin));
  ck("full_span:"+r.qualified_name,s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck("byte_span:"+r.qualified_name,H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  ck("reassembly:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck(k+"_pin:"+r.qualified_name,eq(H.pin(r[k]),r[k+"_pin"]));
 }
 ck("own20",api.own.length===20);ck("called34",api.called.length===34);
 ck("whole13",api.whole_sources.length===13);ck("audits6",api.prints.length===6);
 const fresh=api.whole_sources.filter(s=>s.status==="NEW_NOT_INVOKED");
 ck("two_subjects",fresh.length===2);
 const p=fresh.find(s=>s.module.endsWith("Algebra")),a=fresh.find(s=>s.module.endsWith("Excluded"));
 ck("pure_pin",p.pin.git_blob==="7987959bd503006e883c7b2742e7e407bf662ffc");
 ck("actual_pin",a.pin.git_blob==="65edcc3c8b7c291c04c6c672a97730d8e691c046");
 for(const s of fresh){
  ck("no_unsound:"+s.module,!/(^|\\s)(sorry|admit|axiom|native_decide|unsafe)(\\s|$)/m.test(s.source_text));
  ck("options:"+s.module,s.source_text.includes("set_option maxHeartbeats 8000000")&&s.source_text.includes("set_option maxRecDepth 100000"));
  const ps=(s.source_text.match(/^#print axioms .+$/gm)||[]);
  ck("prints:"+s.module,JSON.stringify(ps)===JSON.stringify(api.prints.filter(x=>x.module===s.module).map(x=>x.line)));
 }
 ck("three_kernel_certificates",(p.source_text.match(/decide \\+kernel/g)||[]).length===3);
 for(const text of ["(step 14 [17,12,12,16,3,z.val] a.val).take 6","(step 15 (middle15 z a) b.val).take 6","(step 16 (middle16 z a b) c.val).take 5","((middle15 z a).getD 5 0+b.val)/10=1","((middle17 z a b c).getD 4 0+d.val)/10=1","z.val=9 ∧ a.val=1","row21 b c d=[9,5,11,5+2*b.val+c.val]"])ck("pure_literal:"+text,p.source_text.includes(text));
 for(const text of ["middle15 9 1=[8,11,6,10,10,13]","middle16 9 1 0=[17,2,14,1,2,7]","middle17 9 1 0 c=[10,7,6,3,9]","row18=[1,15,12,7,9]","row19 b=[6,7,9,10,16+b.val]","row20 b c=[12,15,9,1,13+2*b.val+c.val]"])ck("full_row:"+text,p.source_text.includes(text));
 for(const phase of [14,15,16])ck("transport6:"+phase,a.source_text.includes("    "+phase+" (by decide) 6 (by decide) hw "+(phase===16?5:6)+" (by decide)"));
 for(const phase of [17,18,19,20])ck("transport5:"+phase,a.source_text.includes("    "+phase+" (by decide) 5 (by decide) hw "+(phase===20?4:5)+" (by decide)"));
 for(const text of ["let d0 := highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5","ShiftedColumnTrap.shifted_no_trap width (base+14)","6 (by decide) hw low14 high14","(by simpa only [mod14] using high15) digit14","Terminal21ElevenFourth.caps_phase21_eleven_fourth_cover","(by rw [ports15.1]; omega)","(by rw [ports17.1]; omega)","have bzero : b.val=0","have q17five : (rows.getD (base+17) []).take 5=[10,7,6,3,9]"])ck("actual_binding:"+text,a.source_text.includes(text));
 const end=api.own.find(r=>r.name==="caps_phase13_low_one_excluded");
 ck("final_width6",end.type.includes("(hw : 6≤width)"));
 ck("final_same_caps",end.type.includes("(hc : capsB width rows=true)"));
 ck("final_low11",end.type.includes("[1,7,5*k11.val]"));
 ck("final_fifth1",end.type.includes("(hone : (rows.getD (base+13) []).getD 4 0=1)"));
 ck("no_final_carry_premise",!end.type.includes("highCarryAt"));
 ck("profile_only_first_arm",a.source_text.includes("⟨_k,_v,_a,hc,he,q14,_q15,_q16,_q17⟩"));
 ck("no_reserved_binder",!a.source_text.includes("have cases :"));
 return {schema:"low13-one-static-comparison-v1",qualification:"Static source/type/body/byte and exact-interface checks only; no Lean evaluation, query, graph, or compiler invocation.",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
