function checkA0IndependentPinAdaptation(I,U){
 const checks=[],req=(v,m)=>{if(!v)throw Error(m);checks.push(m);},same=(a,b,m)=>req(JSON.stringify(a)===JSON.stringify(b),m);
 req(I.schema==="p196-a0-independent-review-array-correction-adaptation-v1","Exact pin-adaptation source input");
 req(I.pairs.length===4,"Four complete source pairs");
 for(const p of I.pairs){for(const side of ["before","after"]){const w=p[side];U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record,p.role+" "+side);checks.push(p.role+" "+side+" complete bytes");}}
 const by=Object.fromEntries(I.pairs.map(p=>[p.role,p]));
 for(const role of ["part1","checker"]){
  const p=by[role];let body=p.before.body;
  req(p.positioned_stages.length===2,role+" only two exact record pins");
  for(const e of p.positioned_stages){req(body.slice(e.offset,e.offset+e.before.length)===e.before,role+" original positioned span");body=body.slice(0,e.offset)+e.after+body.slice(e.offset+e.before.length);}
  req(body===p.after.body,role+" complete forward recovery");
  for(const e of [...p.positioned_stages].reverse()){req(body.slice(e.offset,e.offset+e.after.length)===e.after,role+" inverse positioned span");body=body.slice(0,e.offset)+e.before+body.slice(e.offset+e.after.length);}
  req(body===p.before.body,role+" complete inverse recovery");
 }
 req(by.checker.after.body===by.part1.after.body+"\n"+I.unchanged_part2.body+"\nfunction reviewA0Consumer25IndependentActual(input,U){return inspectA0IndependentOriginals(prepareA0IndependentReview(input,U));}\n","All independent actual algorithms remain literal");
 U.assertIdentity(U.rawIdentity(U.utf8Encode(I.unchanged_part2.body)),I.unchanged_part2.record,"Unchanged original inspection function");checks.push("Unchanged original inspection function identity");
 const bt=JSON.parse(by.input_template.before.body),at=JSON.parse(by.input_template.after.body);
 same(Object.keys(bt),Object.keys(at),"No independent input field added");
 for(const k of Object.keys(bt))if(!["fixed_sources","source_checker","qualification"].includes(k))same(bt[k],at[k],"Input unchanged "+k);
 for(const k of Object.keys(bt.fixed_sources))if(!["native_reader","native_template"].includes(k))same(bt.fixed_sources[k],at.fixed_sources[k],"Unchanged fixed source "+k);
 same(at.fixed_sources.native_reader,I.corrected_native.reader,"Exact peer-closed corrected native reader");
 same(at.fixed_sources.native_template,I.corrected_native.template,"Exact peer-closed corrected native template");
 same(at.source_checker,by.checker.after.record,"New template selects new checker identity");
 req(at.qualification.startsWith(bt.qualification),"Old qualification retained with explicit correction history");
 req(at.expected_execution===null&&Object.values(at.actual).every(x=>x===null)&&Object.values(at.expected_records).every(x=>x===null),"All current actual originals/results/records remain NULL");
 const bc=JSON.parse(by.contract.before.body),ac=JSON.parse(by.contract.after.body);
 for(const k of Object.keys(bc))if(!["checker","fixed_source_records"].includes(k))same(bc[k],ac[k],"Contract unchanged "+k);
 same(ac.checker,by.checker.after.record,"Contract selects adapted checker");
 for(const k of Object.keys(bc.fixed_source_records))same(ac.fixed_source_records[k],at.fixed_sources[k].record,"Contract exact fixed source "+k);
 req(ac.historical_rejections.outer_failure.computed_git_blob==="ffb80918e604038a0e4c15d8519b5a97bf35c5e1"&&ac.historical_rejections.native_failure.computed_git_blob==="4721c4adc43a5b4d1dfbfc645528b035758671dd","Both original failed attempts remain separate history");
 req(typeof Function(by.checker.after.body+";return reviewA0Consumer25IndependentActual;")()==="function","Adapted syntax constructs without actual invocation");
 req(I.current_actual_invocations===0&&I.native_invocations===0&&I.old_gate_replays===0,"No current actual/native/old-gate invocation");
 return {schema:"p196-a0-independent-review-pin-adaptation-source-checks-v1",status:"PASS_EXACT_PINS_AND_HISTORY_ONLY",checks,check_count:checks.length,actual_checker_invocations:0,native_calls:0,decoder_invocations:0,root_reader_reinvocations:0,old_gate_replays:0};
}
