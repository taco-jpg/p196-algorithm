function buildHalfCycleSource03Workflow(){
 const I=load("hc3:PROGRAM_INPUT"),cfg=I.config,old=load("hc1:RUNTIME"),H=eval("("+load("packet:LOW_MEMORY_SHA256_SOURCE")+")"),G=eval("("+load("packet:LOW_MEMORY_GIT_SHA1_SOURCE")+")");
 let raw=load("hc3:BASE_WORKFLOW_text");const regions=[];
 const indent=s=>s.replace(/\n$/,"").split("\n").map(x=>"          "+x).join("\n");
 function one(a,b,label){const index=raw.indexOf(a);if(index<0||raw.indexOf(a,index+a.length)>=0)throw Error("Nonunique workflow region "+label);regions.push({index,old:a,new:b,label});raw=raw.slice(0,index)+b+raw.slice(index+a.length);}
 function all(a,b,label){let start=0,count=0;for(;;){const index=raw.indexOf(a,start);if(index<0)break;regions.push({index,old:a,new:b,label});raw=raw.slice(0,index)+b+raw.slice(index+a.length);start=index+b.length;count++;}if(!count)throw Error("Missing workflow region "+label);}
 one(indent(load("hc3:BASE_CHECKOUT_text")),indent(load("hc3:CHECKOUT_text")),"complete embedded checkout");
 one(indent(I.programs.publication_preflight.baseline_text),indent(I.programs.publication_preflight.text),"complete embedded publication preflight");
 all(old.package,cfg.package,"current package");
 all(old.output_prefix,cfg.output_prefix,"current workflow branch output and report identities");
 all(old.caller.sha256,load("hc3:CALLER_pin").sha256,"exact current caller SHA256");
 all(old.caller_envelope.sha256,load("hc3:ENVELOPE_pin").sha256,"exact current envelope SHA256");
 all(old.checkout.manifest.sha256,load("hc3:MANIFEST_pin").sha256,"exact current sparse manifest SHA256");
 all(load("hc3:BASE_CHECKOUT_pin").sha256,load("hc3:CHECKOUT_pin").sha256,"exact current checkout SHA256");
 all(old.controls.report.sha256,I.program_pins.report.sha256,"exact current report helper SHA256");
 all(old.controls.publisher.sha256,I.program_pins.publisher.sha256,"exact current publication script SHA256");
 all(old.deltas.gate.sha256,I.delta_pins.gate.sha256,"exact current gate delta SHA256");
 let inverse=raw;for(const r of regions.slice().reverse()){if(inverse.slice(r.index,r.index+r.new.length)!==r.new)throw Error("Workflow inverse operand");inverse=inverse.slice(0,r.index)+r.old+inverse.slice(r.index+r.new.length);}
 if(inverse!==load("hc3:BASE_WORKFLOW_text"))throw Error("Whole workflow inverse");
 const pin={blob:G(raw),...H(raw),path:cfg.workflow};
 return {raw,pin,delta:{schema:"p196.exact-control-source-delta.v1",role:"workflow",index_unit:"UTF16_CODE_UNIT_SEQUENTIAL_FORWARD",baseline:load("hc3:BASE_WORKFLOW_pin"),current:pin,regions,region_count:regions.length,whole_forward_exact:true,whole_inverse_exact:true,body_execution:false},embedded_checkout_exact:raw.includes(indent(load("hc3:CHECKOUT_text"))),embedded_preflight_exact:raw.includes(indent(I.programs.publication_preflight.text))};
}
