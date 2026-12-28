async function buildNext28Workflow(){
 const R=load("r29z:RUNTIME"),cfg=load("r28:CONFIG"),P=load("r28:INPUT_PROGRAMS"),base=load("r28:BASE_WORKFLOW_text");let current=base;const regions=[];
 const indent=s=>s.replace(/\n$/,"").split("\n").map(x=>"          "+x).join("\n")+"\n";
 function swap(before,after,label,expected){if(before===after)return;let count=0,start=0;while(true){const i=current.indexOf(before,start);if(i<0)break;regions.push({index:i,before,after,label});current=current.slice(0,i)+after+current.slice(i+before.length);start=i+after.length;count++;}if(!count||(expected!==undefined&&count!==expected))throw Error("Workflow substitution "+label+" count "+count);}
 swap(indent(load("r28:BASE_CHECKOUT_text")),indent(load("r28:CHECKOUT_text")),"whole reviewed depth36 checkout",1);
 swap(indent(P.publication_preflight.baseline.text),indent(P.publication_preflight.current.text),"whole reviewed current28 preflight",1);
 swap(R.package,cfg.package,"current package");
 swap(R.output_prefix,cfg.output_prefix,"current branch workflow report artifact identities");
 swap(R.caller.sha256,load("r28:CALLER_pin").sha256,"matrix exact caller",1);
 swap(R.caller_envelope.sha256,load("r28:CALLER_ENVELOPE_pin").sha256,"external envelope",1);
 swap(R.checkout.manifest.sha256,load("r28:CHECKOUT_PATHS_pin").sha256,"sparse manifest",1);
 swap(R.checkout.program.sha256,load("r28:CHECKOUT_pin").sha256,"standalone checkout",1);
 swap(P.report.baseline.pin.sha256,P.report.current.pin.sha256,"actual reporter hash",1);
 swap(P.publisher.baseline.pin.sha256,P.publisher.current.pin.sha256,"actual publisher hash",1);
 swap(R.deltas.gate.sha256,P.gate.delta.pin.sha256,"actual gate delta hash",1);
 swap("Verify29 targets with reviewed first-source repair","Verify28 targets with reviewed first-source repair","display target count",1);
 let reversed=current;for(const r of regions.slice().reverse()){if(reversed.slice(r.index,r.index+r.after.length)!==r.after)throw Error("Workflow inverse region");reversed=reversed.slice(0,r.index)+r.before+reversed.slice(r.index+r.after.length);}if(reversed!==base)throw Error("Workflow inverse whole");
 let forward=base;for(const r of regions){if(forward.slice(r.index,r.index+r.before.length)!==r.before)throw Error("Workflow forward region");forward=forward.slice(0,r.index)+r.after+forward.slice(r.index+r.before.length);}if(forward!==current)throw Error("Workflow forward whole");
 if(!current.includes(indent(load("r28:CHECKOUT_text")))||!current.includes(indent(P.publication_preflight.current.text)))throw Error("Embedded literal program");
 const put=eval("("+load("packet:put_saved_source")+")"),doc=eval("("+load("remaining29:PUBLISH_DOCUMENT_SOURCE")+")");
 const pin=await put("r28:WORKFLOW",current,cfg.workflow_path);
 const delta={schema:"p196.complete-exact-text-forward-inverse.v1",name:"Remaining28 exact workflow identity and embedded-control derivative",baseline:load("r28:BASE_WORKFLOW_identity"),current:pin,regions,forward_exact:true,inverse_exact:true,unchanged_native_limits:true,whole_checkout_literal:true,whole_preflight_literal:true};
 await doc("r28:WORKFLOW_DELTA",delta,cfg.package+"/deltas/WORKFLOW.json");
 return{workflow:pin,delta:load("r28:WORKFLOW_DELTA_pin"),regions:regions.length};
}