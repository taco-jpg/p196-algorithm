function checkForwardTemplateInverses(p){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x),same=(a,b)=>stable(a)===stable(b),pin=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const inv=p.inputs_inverse.value,cfg=p.inputs.value,base=p.base_inputs.value;let obj=JSON.parse(p.base_inputs.text);ck("29_config_operations",inv.operations.length===29);
 for(const o of inv.operations){ck("config_before_"+o.field,Object.hasOwn(obj,o.field)===o.before_present&&(!o.before_present||same(obj[o.field],o.before)));if(o.after_present)obj[o.field]=o.after;else delete obj[o.field];}
 ck("config_forward_whole_value",same(obj,cfg));ck("config_forward_whole_bytes",JSON.stringify(obj,null,2)+"\n"===p.inputs.text);
 for(const o of [...inv.operations].reverse()){ck("config_after_"+o.field,Object.hasOwn(obj,o.field)===o.after_present&&(!o.after_present||same(obj[o.field],o.after)));if(o.before_present)obj[o.field]=o.before;else delete obj[o.field];}
 ck("config_inverse_whole_value",same(obj,base));ck("config_inverse_whole_bytes",JSON.stringify(obj,null,2)+"\n"===p.base_inputs.text);
 const changed=new Set(inv.operations.map(x=>x.field));for(const k of Object.keys(base).filter(k=>!changed.has(k)))ck("unchanged_field_"+k,same(cfg[k],base[k]));
 ck("config_old_pin",pin(p.base_inputs.pin,inv.baseline));ck("config_new_pin",pin(p.inputs.pin,inv.current));
 const wi=p.workflow_inverse.value;let w=p.base_workflow.text;ck("10_workflow_operations",wi.operations.length===10);
 for(const o of wi.operations){ck("workflow_before_"+o.name,w.split(o.before).length-1===o.count);w=o.all?w.split(o.before).join(o.after):w.replace(o.before,o.after);}
 ck("workflow_forward_whole",w===p.workflow.text);
 for(const o of [...wi.operations].reverse()){ck("workflow_after_"+o.name,w.split(o.after).length-1===o.count);w=o.all?w.split(o.after).join(o.before):w.replace(o.after,o.before);}
 ck("workflow_inverse_whole",w===p.base_workflow.text);ck("workflow_old_pin",pin(p.base_workflow.pin,wi.baseline));ck("workflow_new_pin",pin(p.workflow.pin,wi.current));
 const pi=p.parser_inverse.value;ck("parser_old_pin",pin(p.parser_baseline.pin,pi.baseline));ck("parser_new_pin",pin(p.parser.pin,pi.current));ck("one_parser_before",p.parser_baseline.text.split(pi.before).length===2);ck("one_parser_after",p.parser.text.split(pi.after).length===2);ck("parser_forward_whole",p.parser_baseline.text.replace(pi.before,pi.after)===p.parser.text);ck("parser_inverse_whole",p.parser.text.replace(pi.after,pi.before)===p.parser_baseline.text);
 return{schema:"p196-forward-template-parser-whole-inverse-peer-v1",checks,summary:{checks:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},invocations:0};
}
