function build232(B,C,H){
 const need=(v,m)=>{if(!v)throw Error(m);};
 const apply=(text,ops,id,before,after,count=1)=>{need(before!==after,"empty "+id);need(text.split(before).length-1===count,"occurrences "+id);ops.push({id,before,after,count});return text.split(before).join(after);};
 const inverse=(text,ops)=>ops.slice().reverse().reduce((s,o)=>{need(s.split(o.after).length-1===o.count,"inverse "+o.id);return s.split(o.after).join(o.before);},text);
 const py=v=>v===null?"None":typeof v==="boolean"?(v?"True":"False"):typeof v==="string"||typeof v==="number"?JSON.stringify(v):Array.isArray(v)?"["+v.map(py).join(", ")+"]":"{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+": "+py(x)).join(", ")+"}";
 const ro=[],wo=[];let r=B.runner;
 r=apply(r,ro,"01_scope_docstring",'"""Sole generic231 finite-high-exit core with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""','"""Sole generic232 seven-to-lower-four core with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""');
 r=apply(r,ro,"02_packet","PACKET = "+JSON.stringify(B.root),"PACKET = "+JSON.stringify(C.root));
 r=apply(r,ro,"03_target_and_full_queries",B.targetSpan,"TARGETS = "+py([C.target]));
 r=apply(r,ro,"04_native_result_schema","p196-small-four-finite-high-exit-native231-result-v1","p196-small-seven-lower-four-native232-result-v1");
 r=apply(r,ro,"05_success_label","PASS_SMALL_FOUR_FINITE_HIGH_EXIT_CORE","PASS_SMALL_SEVEN_LOWER_FOUR_CORE");
 r=apply(r,ro,"06_activation_label","ROOT_APPROVED_SMALL_FOUR_FINITE_HIGH_EXIT_CORE_ACCEPTED_OBJECTS_ONLY","ROOT_APPROVED_SMALL_SEVEN_LOWER_FOUR_CORE_ACCEPTED_OBJECTS_ONLY");
 let w=B.workflow;
 w=apply(w,wo,"01_workflow_title","P196 sole small four finite high exit with admitted228 reuse","P196 sole small seven lower four with admitted228 reuse");
 w=apply(w,wo,"02_packet_paths",B.root,C.root,2);
 w=apply(w,wo,"03_scope_slug","p196-small-four-finite-high-exit-core","p196-small-seven-lower-four-core",5);
 w=apply(w,wo,"04_step_title","Verify the exact activated runner and the sole small four finite high exit core","Verify the exact activated runner and the sole small seven lower four core");
 w=apply(w,wo,"05_runner_pin",H.fingerprint(B.runner).sha256,H.fingerprint(r).sha256,2);
 need(inverse(r,ro)===B.runner,"whole narrow runner inverse");need(inverse(w,wo)===B.workflow,"whole narrow workflow inverse");
 need(inverse(inverse(r,ro),B.actualDelta.runner_operations)===B.actualRunner,"whole chained actual runner inverse");
 need(inverse(inverse(w,wo),B.actualDelta.workflow_operations)===B.actualWorkflow,"whole chained actual workflow inverse");
 return {runner:r,workflow:w,runner_operations:ro,workflow_operations:wo,whole_narrow_inverse:true,whole_chained_actual_inverse:true};
}
return {build232};