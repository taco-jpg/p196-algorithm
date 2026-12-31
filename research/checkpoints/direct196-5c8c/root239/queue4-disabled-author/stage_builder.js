return function build(M,B,T,H){
const artifact=o=>{const body=JSON.stringify(o,null,2)+"\n";return{body,pin:H.pin(body)}};
const stage=JSON.parse(T.stage.body),activation=JSON.parse(T.activation.body),contract=JSON.parse(T.review_contract.body),plan=JSON.parse(B.plan.body);
const pins=new Map(M.objects.input_map.files.map(r=>[stage.packet_path+"/files/"+r.path,r.pin]));
for(const[name,pin]of [["CONTROLLER.py",B.controller.pin],["PLAN.json",B.plan.pin],["PREFLIGHT_QUEUE.py",plan.preflight.queue_pin],["PREFLIGHT_STAGED_TRANSPORT.py",plan.preflight.transport_pin]])pins.set(stage.packet_path+"/"+name,pin);
pins.set(stage.workflow_path,B.workflow.pin);
for(const row of stage.files)if(pins.has(row.path))row.pin=pins.get(row.path);
stage.pending_files=M.objects.input_map.pending_files;
Object.assign(activation,{controller:B.controller.pin,plan:B.plan.pin,workflow:B.workflow.pin});
for(const k of contract.acyclic_adapter_report.required_pin_fields)contract.acyclic_adapter_report.selected_disabled_pins[k]=plan.fresh[k];
return{stage:artifact(stage),activation:artifact(activation),review_contract:artifact(contract)};
};