function checkPhase5TenPortRepair(input,H){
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
 ck("actual:port_actual",a.text.includes("c5_actual.symm.trans (ten_port_gate"));
 ck("actual:upper_actual_recurrence",a.text.includes("rec.symm.trans cut2")&&a.text.includes("highCarryAt_eq"));
 ck("actual:third2_true_first_output",a.text.includes("take 3=[15,0,5+c5.val]"));
 ck("actual:four_later_edges",["6","7","8","9"].every(n=>a.text.includes(n+" (by decide)")));
 ck("actual:head10",a.text.includes("headDomain (base+10)=[11]")&&a.text.includes("out10.symm.trans head10"));
 ck("width:port2",api.own.some(r=>r.name==="caps_phase5_ten_cut2_zero"&&r.type.includes("(hw : 2≤width)")));
 ck("width:excluded3",api.own.some(r=>r.name==="caps_phase5_7102_excluded"&&r.type.includes("(hw : 3≤width)")));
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
 for(const old of input.old_algebra_records){
  const now=api.own.find(r=>r.module===old.module&&r.name===old.name);
  ck("preserved_type:"+old.name,!!now&&old.type+old.separator===now.type+now.separator);
  if(old.name!=="step5_710")ck("preserved_full:"+old.name,!!now&&old.full===now.full);
 }
 for(const [name,artifact]of Object.entries(input.originals))ck("original:"+name,eq(H.pin(artifact.text),artifact.pin));
 ck("diagnostic:normalization",input.originals["STDOUT.txt"].text.includes("10 % 10 + a")&&input.originals["STDOUT.txt"].text.includes("type mismatch"));
 ck("repair:explicit_reduced_type",input.subjects[0].text.includes("change step 5 [7,10] a=[15,0+a] at h"));
 const bad=checks.filter(c=>!c.pass);
 return {schema:"P196_PHASE5_TEN_PORT_REPAIR_STATIC_COMPARISON_V1",status:bad.length?"FAIL":"PASS",checks:checks.length,passed:checks.length-bad.length,failed:bad.length,failed_checks:bad,records:checks,qualification:"Static source/API/byte checks only; no numerical predicate, physical graph or native invocation."};
}
