function build234(B,C,H){
 const need=(x,m)=>{if(!x)throw Error(m);};
 const apply=(s,ops,id,before,after,count=1)=>{need(s.split(before).length-1===count,"forward occurrences: "+id);ops.push({id,before,after,count});return s.split(before).join(after);};
 const inverse=(s,ops)=>[...ops].reverse().reduce((t,o)=>{need(t.split(o.after).length-1===o.count,"inverse occurrences: "+o.id);return t.split(o.after).join(o.before);},s);
 const py=x=>x===null?"None":typeof x==="boolean"?(x?"True":"False"):typeof x==="string"||typeof x==="number"?JSON.stringify(x):Array.isArray(x)?"["+x.map(py).join(", ")+"]":"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+": "+py(v)).join(", ")+"}";
 const ro=[],wo=[];let r=B.runner,w=B.workflow;
 r=apply(r,ro,"01_scope_docstring",'"""Sole generic232 seven-to-lower-four core with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""','"""Sole generic234 five/thirteen-nine successor with36 original accepted providers; no provider replay, repository build, ref write, or credential use."""');
 r=apply(r,ro,"02_packet","PACKET = "+JSON.stringify(C.baseline_root),"PACKET = "+JSON.stringify(C.root));
 r=apply(r,ro,"03_exact_target_and_full_queries",C.baseline_target_span,"TARGETS = "+py([C.target]));
 r=apply(r,ro,"04_result_schema","p196-small-seven-lower-four-native232-result-v1","p196-small-five-thirteen-nine-successor-native234-result-v1");
 r=apply(r,ro,"05_success_label","PASS_SMALL_SEVEN_LOWER_FOUR_CORE","PASS_SMALL_FIVE_THIRTEEN_NINE_SUCCESSOR_CORE");
 r=apply(r,ro,"06_activation_label","ROOT_APPROVED_SMALL_SEVEN_LOWER_FOUR_CORE_ACCEPTED_OBJECTS_ONLY","ROOT_APPROVED_SMALL_FIVE_THIRTEEN_NINE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY");
 w=apply(w,wo,"01_workflow_title","P196 sole small seven lower four with admitted228 reuse","P196 sole small five thirteen nine successor with admitted228 reuse");
 w=apply(w,wo,"02_packet_paths",C.baseline_root,C.root,2);
 w=apply(w,wo,"03_scope_slug","p196-small-seven-lower-four-core","p196-small-five-thirteen-nine-successor-core",5);
 w=apply(w,wo,"04_step_title","Verify the exact activated runner and the sole small seven lower four core","Verify the exact activated runner and the sole small five thirteen nine successor core");
 w=apply(w,wo,"05_runner_pin",H.fingerprint(B.runner).sha256,H.fingerprint(r).sha256,2);
 need(inverse(r,ro)===B.runner,"whole executed232 runner inverse");
 need(inverse(w,wo)===B.workflow,"whole executed232 workflow inverse");
 return {runner:r,workflow:w,runner_operations:ro,workflow_operations:wo,whole_executed232_inverse:true};
}
return {build234};