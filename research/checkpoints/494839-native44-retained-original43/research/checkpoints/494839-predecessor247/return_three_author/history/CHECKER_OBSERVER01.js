function checkReturnThreeJoin(input,H){
 const checks=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(id,ok,detail=null){checks.push({id,pass:!!ok,...(detail===null?{}:{detail})});}
 const api=input.api;
 const byModule=new Map(api.whole_sources.map(s=>[s.module,s]));
 for(const s of api.whole_sources){
  ck("whole:"+s.module,eq(H.pin(s.source_text),s.pin));
 }
 for(const group of ["own","called"]){
  for(const r of api[group]){
   const id=group+":"+r.module+":"+r.name,s=byModule.get(r.module),p=r.span;
   ck(id+":source_present",!!s);
   if(!s)continue;
   ck(id+":source_pin",eq(r.source,s.pin));
   ck(id+":source_path",r.source_file===s.path);
   ck(id+":full",s.source_text.slice(p.char_start,p.char_end)===r.full);
   ck(id+":byte_start",H.utf8(s.source_text.slice(0,p.char_start)).length===p.byte_start);
   ck(id+":byte_end",H.utf8(s.source_text.slice(0,p.char_end)).length===p.byte_end);
   ck(id+":join",r.type+r.separator+r.body===r.full);
   ck(id+":full_pin",eq(H.pin(r.full),r.full_pin));
   ck(id+":type_pin",eq(H.pin(r.type),r.type_pin));
   ck(id+":body_pin",eq(H.pin(r.body),r.body_pin));
  }
 }
 for(const s of input.subjects){
  ck(s.module+":source_pin",eq(H.pin(s.text),s.pin));
  ck(s.module+":no_sorry_or_axiom",!/^\\s*(axiom|opaque)\\s|\\bsorry\\b|\\badmit\\b|native_decide|by_contra/m.test(s.text));
 }
 const inv=input.prepublication_inverse;
 let f=inv.old_full_source;
 for(let i=0;i<inv.edits.length;i++){
  const e=inv.edits[i];ck("inverse:"+i+":input",eq(H.pin(f),e.before_source));
  ck("inverse:"+i+":target",f.slice(e.start,e.start+e.before.length)===e.before);
  f=f.slice(0,e.start)+e.after+f.slice(e.start+e.before.length);
  ck("inverse:"+i+":output",eq(H.pin(f),e.after_source));
 }
 ck("inverse:forward",f===inv.current_full_source);
 let r=inv.current_full_source;
 for(const e of [...inv.edits].reverse())r=r.slice(0,e.start)+e.before+r.slice(e.start+e.after.length);
 ck("inverse:reverse",r===inv.old_full_source);
 for(const p of input.old_algebra_records){
  const n=api.own.find(x=>x.module===p.module&&x.name===p.name);
  ck("prepublication:"+p.name+":type",!!n&&p.type+p.separator===n.type+n.separator);
 }
 const actual=input.subjects.find(s=>s.module.endsWith("Actual"));
 ck("actual:no_broad_omega",!actual.text.slice(actual.text.indexOf("\ntheorem ")).includes("omega"));
 ck("actual:base_width5",actual.text.includes("(hw : 5≤width)")&&actual.text.includes("caps_base_1736103_inlet_zero"));
 ck("actual:joined_width7",actual.text.includes("(hw : 7≤width)")&&actual.text.includes("caps_phase76_12043_next_three_refined"));
 ck("actual:same_returned_y","valueYJ.symm.trans valueY"&&actual.text.includes("have hyj : yj=y := valueYJ.symm.trans valueY"));
 ck("actual:same_returned_x",actual.text.includes("valueX.symm.trans hthree")&&actual.text.includes("valueXJ.symm.trans hthree"));
 ck("actual:actual_early_cut",actual.text.includes("have port : (j+h)/10=0 := earlyCut.symm.trans zero"));
 ck("actual:modulo240",actual.text.includes("((base+80)%240)"));
 ck("actual:phase5_contradiction",actual.text.includes("caps_phase5_nine_third_lower")&&actual.text.includes("three_output_bound"));
 for(const p of api.prints)ck("print:"+p.selector,api.own.some(r=>r.module===p.module&&r.qualified_name===p.selector&&r.visibility!=="private"));
 ck("api:counts",api.counts.own===api.own.length&&api.counts.called===api.called.length&&api.counts.whole_sources===api.whole_sources.length&&api.counts.prints===api.prints.length);
 const failures=checks.filter(x=>!x.pass);
 return {schema:"P196_RETURN_THREE_JOIN_STATIC_COMPARISON_V1",status:failures.length?"FAIL":"PASS",checks:checks.length,passed:checks.length-failures.length,failed:failures.length,failed_checks:failures,records:checks,qualification:"Static full source/interface checks only. No native, finite predicate or numerical query has been invoked."};
}
