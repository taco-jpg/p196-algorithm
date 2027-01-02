function deriveNative44Routes(input,H){
 const replaceOne=(s,b,a,label)=>{if(s.split(b).length!==2)throw Error("Nonunique route region "+label);return s.replace(b,a);};
 const routing=s=>s.replace(/Native43(?![0-9])/g,"Native44").replace(/native43(?![0-9])/g,"native44").replace(/NATIVE43(?![0-9])/g,"NATIVE44");
 let workflow=routing(input.prior_workflow.raw);
 workflow=replaceOne(workflow,JSON.stringify(input.prior_controller.pin),JSON.stringify(input.controller.pin),"native bootstrap controller");
 workflow=replaceOne(workflow,"Copy214 exact existing objects","Copy221 exact existing objects","native step authority count");
 const requiredEncodedBound=4*Math.ceil(input.controller.pin.bytes/3)+2*Math.ceil(input.controller.pin.bytes/57)+4096;
 const encodedBound=Math.max(2097152,Math.ceil(requiredEncodedBound/1048576)*1048576);
 if(encodedBound!==2097152){
   workflow=replaceOne(workflow,"data=response.read(2097153)","data=response.read("+(encodedBound+1)+")","bounded bootstrap encoded read");
   workflow=replaceOne(workflow,"assert len(data)<=2097152","assert len(data)<="+encodedBound,"bounded bootstrap encoded identity envelope");
 }
 const publisher=routing(input.prior_publisher.raw);
 let gateWorkflow=routing(input.prior_gate_workflow.raw);
 gateWorkflow=gateWorkflow.replaceAll("native44-data-validation-complete","native44-data-validation");
 gateWorkflow=replaceOne(gateWorkflow,JSON.stringify(input.prior_gate_input.pin),JSON.stringify(input.gate_input.pin),"fresh whole-data input");
 const oldCount=JSON.parse(input.prior_gate_input.raw).document_count,newGate=JSON.parse(input.gate_input.raw);
 gateWorkflow=replaceOne(gateWorkflow,'spec["document_count"] <= '+oldCount,'spec["document_count"] <= '+newGate.document_count,"complete pinned document bound");
 gateWorkflow=replaceOne(gateWorkflow,'spec["document_bytes"] <= 80 * 1024**2','spec["document_bytes"] <= '+newGate.document_bytes,"exact whole pinned byte bound");
 const rows=[["workflow",input.prior_workflow,workflow],["publisher",input.prior_publisher,publisher],["data_workflow",input.prior_gate_workflow,gateWorkflow]];
 return {workflow,publisher,gate_workflow:gateWorkflow,inverse:{schema:"P196_NATIVE44_EXACT_ROUTING_INVERSE_V1",status:"UNENTERED_EXACT_ROUTING_AND_PIN_DERIVATIVES",rows:rows.map(([name,before,after])=>({name,before:before.pin,after:H.textPin(after),full_before_utf8:before.raw,full_after_utf8:after})),native_bootstrap:{prior_encoded_bound:2097152,current_encoded_bound:encodedBound,minimum_complete_encoded_envelope_bound:requiredEncodedBound,whole_controller_ast_parse:true,whole_controller_compile_without_execution:true,decoded_identity_pin:input.controller.pin},data_gate:{harness:input.data_harness.pin,harness_bytes_unchanged:true,input:input.gate_input.pin,document_count:newGate.document_count,document_bytes:newGate.document_bytes,whole_controller_ast_parse:true,selected_function_ast_compile:true,whole_module_execution:false},source_or_type_or_native_invocations:0,ref_mutations:0}};
}
