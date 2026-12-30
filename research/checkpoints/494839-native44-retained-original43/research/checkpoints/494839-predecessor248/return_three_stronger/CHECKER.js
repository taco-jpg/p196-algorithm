function checkReturnThreeStrong(input,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(id,pass)=>checks.push({id,pass:!!pass});
 const api=input.api, by=new Map(api.whole_sources.map(s=>[s.module,s]));
 for(const s of api.whole_sources)ck("whole:"+s.module,eq(H.pin(s.source_text),s.pin));
 for(const g of ["own","called"])for(const r of api[g]){
  const s=by.get(r.module),p=r.span,id=g+":"+r.module+":"+r.name;
  ck(id+":source",!!s&&eq(r.source,s.pin));
  if(!s)continue;
  ck(id+":path",r.source_file===s.path);
  ck(id+":full",s.source_text.slice(p.char_start,p.char_end)===r.full);
  ck(id+":start",H.utf8(s.source_text.slice(0,p.char_start)).length===p.byte_start);
  ck(id+":end",H.utf8(s.source_text.slice(0,p.char_end)).length===p.byte_end);
  ck(id+":join",r.type+r.separator+r.body===r.full);
  ck(id+":full_pin",eq(H.pin(r.full),r.full_pin));
  ck(id+":type_pin",eq(H.pin(r.type),r.type_pin));
  ck(id+":body_pin",eq(H.pin(r.body),r.body_pin));
 }
 for(const s of input.subjects){
  ck(s.module+":pin",eq(H.pin(s.text),s.pin));
  ck(s.module+":clean",!/^\s*(axiom|opaque)\s|\bsorry\b|\badmit\b|native_decide|by_contra/m.test(s.text));
  ck(s.module+":rejected_module_absent",!s.text.includes("Terminal5TenSevenExcluded"));
 }
 const a=input.subjects[1];
 ck("actual:no_broad_omega",!a.text.slice(a.text.indexOf("\ntheorem ")).includes("omega"));
 ck("actual:same_zero_port",a.text.includes("have cut1 : (j+c1.val)/10=0 := rec1.symm.trans zero"));
 ck("actual:same_next_y",a.text.includes("have x3 : x=3 := valueX.symm.trans hthree")&&a.text.includes("simpa only [valueY] using coarse.1"));
 ck("actual:shared_ten_bound",a.text.includes("caps_phase5_ten_third_upper")&&a.text.includes("caps_phase5_7102_excluded"));
 ck("actual:actual_port5",a.text.includes("exact cut15.trans (strong.2.1 hy13)"));
 ck("actual:modulo240",a.text.includes("((base+80)%240)")&&a.text.includes("nextBase_allowed base hb"));
 ck("actual:width6",api.own.some(r=>r.name==="caps_base_1736103_sixth_strong"&&r.type.includes("(hw : 6≤width)")));
 ck("actual:width7",api.own.some(r=>r.name==="caps_phase76_12043_next_three_strong"&&r.type.includes("(hw : 7≤width)")));
 ck("actual:source_z_six_values",a.text.includes("(z=1 ∨ z=5 ∨ z=6 ∨ z=10 ∨ z=14 ∨ z=15)"));
 ck("actual:phase5_7103",a.text.includes("(rows.getD (nextBase base+5) []).take 3=[7,10,3]"));
 const inv=input.inverse;let forward=inv.old_full_source;
 for(const [i,e] of inv.edits.entries()){
  ck("inverse:"+i+":before",eq(H.pin(forward),e.before_source));
  ck("inverse:"+i+":target",forward.slice(e.start,e.start+e.before.length)===e.before);
  forward=forward.slice(0,e.start)+e.after+forward.slice(e.start+e.before.length);
  ck("inverse:"+i+":after",eq(H.pin(forward),e.after_source));
 }
 ck("inverse:forward",forward===inv.current_full_source);
 let reverse=inv.current_full_source;
 for(const e of [...inv.edits].reverse())reverse=reverse.slice(0,e.start)+e.before+reverse.slice(e.start+e.after.length);
 ck("inverse:reverse",reverse===inv.old_full_source);
 for(const p of api.prints)ck("print:"+p.selector,api.own.some(r=>r.module===p.module&&r.qualified_name===p.selector&&r.visibility!=="private"));
 ck("counts",api.counts.own===api.own.length&&api.counts.called===api.called.length&&api.counts.whole_sources===api.whole_sources.length&&api.counts.prints===api.prints.length);
 const bad=checks.filter(c=>!c.pass);
 return {schema:"P196_RETURN_THREE_STRONG_STATIC_COMPARISON_V1",status:bad.length?"FAIL":"PASS",checks:checks.length,passed:checks.length-bad.length,failed:bad.length,failed_checks:bad,records:checks,qualification:"Static source/API/byte checks only; no numerical predicate, physical graph or native invocation."};
}
