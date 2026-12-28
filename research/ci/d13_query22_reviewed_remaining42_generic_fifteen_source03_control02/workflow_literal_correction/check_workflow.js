function checkWorkflowLiteralCorrection(I,hash){
 const checks=[];const add=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail?{detail}: {})});
 const d=I.single_delta;let f=I.old_workflow;for(const r of d.regions){add("forward before "+r.index,f.slice(r.index,r.index+r.before.length)===r.before);f=f.slice(0,r.index)+r.after+f.slice(r.index+r.before.length);}
 let inv=f;for(const r of d.regions.slice().reverse())inv=inv.slice(0,r.index)+r.before+inv.slice(r.index+r.after.length);
 add("one exact region",d.regions.length===1);add("whole forward",f===I.new_workflow);add("whole inverse",inv===I.old_workflow);
 const pin=I.gate_delta_pin;add("replacement actual gate delta SHA",d.regions[0].after===pin.sha256);add("gate delta bytes hash",JSON.stringify(hash(I.gate_delta_text))===JSON.stringify({sha256:pin.sha256,bytes:pin.bytes}));
 add("stale literal absent",!I.new_workflow.includes(d.regions[0].before));
 const literals=[...I.new_workflow.matchAll(/assert digest\(root\/"([^"]+)"\)=="([0-9a-f]{64})"/g)];
 add("all three literal preflight hashes found",literals.length===3);
 for(const m of literals)add("literal preflight "+m[1],I.literal_pins[m[1]]?.sha256===m[2]);
 add("external envelope environment SHA",I.new_workflow.includes("CALLER_ENVELOPE_SHA256: '"+I.envelope.sha256+"'"));
 add("sparse manifest environment SHA",I.new_workflow.includes("CHECKOUT_PATHS_SHA256: '"+I.manifest.sha256+"'"));
 add("matrix caller SHA",I.new_workflow.includes(I.caller.sha256));
 add("standalone checkout SHA",I.new_workflow.includes(I.checkout.sha256));
 add("new workflow path unchanged",I.old_workflow_pin.path===I.new_workflow_pin.path);
 add("new workflow length unchanged",I.old_workflow_pin.bytes===I.new_workflow_pin.bytes);
 add("current workflow identity",JSON.stringify(hash(I.new_workflow))===JSON.stringify({sha256:I.new_workflow_pin.sha256,bytes:I.new_workflow_pin.bytes}));
 add("caller is not coupled to workflow identity",I.caller_has_old_workflow_pin===false);
 add("same exact source records",I.source_records_current===I.source_records_baseline);
 add("same exact caller and recipe",JSON.stringify(I.caller)===JSON.stringify(I.unchanged_caller)&&JSON.stringify(I.recipe)===JSON.stringify(I.unchanged_recipe));
 add("guard never consumed and no activation",I.actions.guard===0&&I.actions.ref===0&&I.actions.native===0&&I.actions.original===0);
 return{schema:"p196.workflow-literal-correction-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",effective_checks:checks.length,checks,executed_program_bodies:false};
}
