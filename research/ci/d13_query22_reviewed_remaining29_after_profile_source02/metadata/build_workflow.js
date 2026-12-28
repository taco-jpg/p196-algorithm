function buildRemaining29Workflow(){
 const cfg=load("remaining29:CONFIG"),basePlan=load("remaining29:BASE_PLAN"),programs=load("remaining29:PROGRAMS"),indent=s=>s.replace(/\n$/,"").split("\n").map(x=>"          "+x).join("\n")+"\n",base=load("remaining29:BASE_WORKFLOW"),edits=[];let current=base;
 function replace(label,oldValue,newValue,expected){const n=current.split(oldValue).length-1;if(expected!==undefined&&n!==expected)throw Error("Workflow selector "+label+" "+n);if(!n)throw Error("Missing workflow selector "+label);for(let i=0;i<n;i++){const index=current.indexOf(oldValue);edits.push({index,old:oldValue,new:newValue,label});current=current.slice(0,index)+newValue+current.slice(index+oldValue.length);}}
 replace("whole_checkout_program",indent(load("remaining29:BASE_CHECKOUT")),indent(load("remaining29:CHECKOUT")),1);
 replace("whole_publication_preflight",indent(programs.publication_preflight.baseline.text),indent(programs.publication_preflight.current.text),1);
 replace("exact_package",basePlan.package,cfg.package);
 replace("exact_output_branch_workflow",basePlan.output_prefix,cfg.output_prefix);
 replace("caller_matrix_sha",load("profile_pilot:CALLER_CORRECTED_pin").sha256,load("remaining29:CALLER_pin").sha256,1);
 replace("external_envelope_sha",load("remaining29:BASE_ENVELOPE_pin").sha256,load("remaining29:ENVELOPE_pin").sha256,1);
 replace("external_sparse_manifest_sha",load("remaining29:BASE_MANIFEST_pin").sha256,load("remaining29:MANIFEST_pin").sha256,1);
 replace("checkout_program_sha",load("remaining29:BASE_CHECKOUT_pin").sha256,load("remaining29:CHECKOUT_pin").sha256,1);
 replace("reporter_program_sha",programs.report.baseline.pin.sha256,programs.report.current.pin.sha256,1);
 replace("publisher_program_sha",programs.publisher.baseline.pin.sha256,programs.publisher.current.pin.sha256,1);
 replace("actual_gate_delta_sha",load("remaining29:BASE_PLAN").controller_delta.sha256,programs.gate.delta.pin.sha256,1);
 replace("verify_step_description","Verify one repaired profile with qualified accepted dependencies","Verify29 literal unstarted targets with qualified accepted dependencies",1);
 let inv=current;for(const e of [...edits].reverse()){if(inv.slice(e.index,e.index+e.new.length)!==e.new)throw Error("Workflow inverse region");inv=inv.slice(0,e.index)+e.old+inv.slice(e.index+e.new.length);}if(inv!==base)throw Error("Workflow whole inverse");
 const hash=eval("("+load("p196_hash_utf8_function")+")"),git=eval("("+load("n34:GIT_BLOB_SHA1_SOURCE")+")");
 return{text:current,pin:{blob:git(current),...hash(current),path:cfg.workflow_path},delta:{schema:"p196.exact-text-delta.v1",name:"WORKFLOW",baseline:load("remaining29:BASE_WORKFLOW_pin"),current:{blob:git(current),...hash(current),path:cfg.workflow_path},index_unit:"JavaScript UTF-16 code units in sequential forward state",edits,forward_exact:true,inverse_exact:true},embedded_checkout_literal:current.includes(indent(load("remaining29:CHECKOUT"))),embedded_preflight_literal:current.includes(indent(programs.publication_preflight.current.text))};
}
