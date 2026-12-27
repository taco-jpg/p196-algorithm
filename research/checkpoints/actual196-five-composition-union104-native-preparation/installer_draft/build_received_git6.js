function buildReceivedGit6(I,H) {
 const json=x=>JSON.stringify(x);
 const baseline=I.baseline,cut=baseline.indexOf("def restore(");
 if(cut<0)throw Error("Complete baseline helper section");
 let header=baseline.slice(0,cut),frames=[];
 function one(before,after,label){if(before===after||header.split(before).length!==2)throw Error("Unique received6 header "+label);const prior=header;header=header.replace(before,after);if(header.replace(after,before)!==prior)throw Error("Exact header inverse");frames.push({label,before,after});}
 one(header.slice(header.indexOf('"""'),header.indexOf('"""',header.indexOf('"""')+3)+3),'"""Restore exactly six received accepted providers after the exact98 pipeline.\nThe original member validator is copied literally from the receiver source.\nNo original endpoint, subprocess, proof replay, trace, ledger or ref operation.\n"""',"current program purpose");
 one(header.match(/^MODULES = .+$/m)[0],"MODULES = ("+I.plan.module_order.map(json).join(", ")+",)","six fixed modules");
 one("MAX_TOTAL_BYTES = 8388608","MAX_TOTAL_BYTES = 16777216","six-provider bounded aggregate cap");
 one(header.match(/^PLAN_PIN = .+$/m)[0],"PLAN_PIN = "+json(H(I.plan_text)),"actual ready six plan");
 one(header.match(/^BASE_UNION_PIN = .+$/m)[0],"BASE_UNION_PIN = "+json(H(I.base_union_text))+"\nCOMPLETE_UNION_PIN = "+json(H(I.complete_union_text)),"base98 and complete104 pins");
 const caseLine=header.match(/^CASE_PIN = .+$/m)[0];
 const groups=I.plan.groups,caseOrder=groups.map(g=>g.case_id);
 one(caseLine,"CASE_ORDER = ("+caseOrder.map(json).join(", ")+",)\n"+
   "CASE_PINS = "+json(Object.fromEntries(groups.map(g=>[g.case_id,g.case_pin])))+"\n"+
   "CASE_MODULES = "+json(Object.fromEntries(groups.map(g=>[g.case_id,g.module_order])))+"\n"+
   "CASE_PURPOSES = "+json(Object.fromEntries(groups.map(g=>[g.case_id,JSON.parse(I.case_texts[g.case_file]).purpose])))+"\n"+
   "CASE_CONTEXT_COUNTS = "+json(Object.fromEntries(groups.map(g=>[g.case_id,g.historical_context_provider_count]))),"three exact original cases");
 const source=header+I.restore_body;
 const helpers=text=>text.slice(text.indexOf("def require("),text.indexOf("def restore("));
 if(helpers(source)!==helpers(baseline))throw Error("Literal received helper preservation");
 if(!source.includes("CASE_CONTEXT_COUNTS = {")||groups.length!==3||I.plan.module_order.length!==6)throw Error("Fixed group count");
 frames.push({label:"restore six exact providers from three v2 groups",before:baseline.slice(cut),after:I.restore_body});
 return {source,frames,source_pin:H(source),baseline_pin:H(baseline),literal_helpers_preserved:true};
}
