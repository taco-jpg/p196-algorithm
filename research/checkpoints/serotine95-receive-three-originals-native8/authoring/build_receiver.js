function buildNative8ThreeReceiver(I,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n";
 const files={},frames=[];
 function exact(file,text,before,after,label,count=1){
  const found=text.split(before).length-1;if(found!==count)throw Error(label+": expected "+count+", got "+found);
  frames.push({file,label,before,after,count});return text.split(before).join(after);
 }
 let receiver=I.baseline.receiver.text,workflow=I.baseline.workflow.text;
 for(const[b,a,label,n]of I.source_frames)receiver=exact("receive_originals.py",receiver,b,a,label,n);
 for(const[b,a,label,n]of I.workflow_frames)workflow=exact("workflow_candidate.yml.txt",workflow,b,a,"workflow:"+label,n);
 files["receive_originals.py"]=receiver;files["validate_originals.py"]=I.baseline.validator.text;
 files["workflow_candidate.yml.txt"]=workflow;
 for(const[p,b]of Object.entries(I.input_files))files[p]=b;
 const c=JSON.parse(files["cases/run-52170111601/CASE.json"]),casePath="cases/"+c.case_id+"/CASE.json";
 if(c.output_prefix!==I.output_prefix+"/"+c.case_id)throw Error("Root CASE output prefix differs");
 const inputPins=Object.fromEntries(Object.entries(I.input_files).map(([p,b])=>[p,H(b)]));
 const plan=clone(JSON.parse(I.baseline.plan.text));
 Object.assign(plan,{
  schema:"p196-one-bundle-three-native8-receiver-plan-v1",status:"PREPARED_NOT_AUTHORIZED_TO_RUN",
  activation_base:null,reviewed_source_commit:null,root_review:null,independent_review:null,prepared_plan_sha256:null,
  input_pins:inputPins,cases:[{case_id:c.case_id,path:casePath,pin:H(files[casePath])}],
  module_order:c.providers.map(p=>p.module),group_count:1,selected_module_count:3,full_endpoint_count:4,
  selected_member_count:24,original_download_limit:1,output_prefix:I.output_prefix,workflow_path:I.workflow_path,
  workflow_pin:H(workflow),batch_schema:"p196-verified-one-original-native8-bundle-batch-v1",
  last_known_inactive_parent:null,prepared_input_parent:I.input_commit,
  parent_qualification:"The author core has this exact input parent. Only Root may bind the actual inactive activation base.",
  source_author:"R134 /root/verification_access",
  forbidden_active_workflows:[...new Set([...plan.forbidden_active_workflows,...I.additional_forbidden_workflows])],
  purpose:"Portable custody of only the three accepted modules and four full endpoints from native8 run52170111601; the complete historical114 context and selected topological dependencies remain exact."
 });
 files["RECEIVE_PLAN.json"]=j(plan);
 const contract=clone(JSON.parse(I.baseline.contract.text));
 Object.assign(contract,{
  schema:"p196-one-bundle-three-native8-receiver-review-contract-v1",status:"AUTHOR_SOURCE_COMPLETE_CURRENT_CONTROLS_PENDING",
  reviewed_source_commit:null,author:"R134 /root/verification_access",
  baseline_receiver_author:"Incoming / incoming_repair_gate; R134 reviewed the earlier two-bundle receiver. Current adaptation is authored by R134 and requires two other current reviewers.",
  report_schema:"p196-one-bundle-three-native8-receiver-control-review-v1",report_directory:I.prefix+"/control-reviews/",
  receiver_pin:H(receiver),validator_pin:H(files["validate_originals.py"]),workflow_pin:H(workflow),
  prepared_plan_pin:H(files["RECEIVE_PLAN.json"]),forbidden_active_workflows:plan.forbidden_active_workflows,
  required_findings:[
   "One exact original identity with a Root-owned UNREQUESTED0 archive latch",
   "Three accepted providers/four full endpoints/24 original members/nine original PASS stages",
   "Literal corrected Root CASE and all eleven supplied ordinary input files; saved stages omit marker-only name and match all nine accepted receipt hashes",
   "Exact ZIP/raw-tar/source/object/audit/stage/context pins and measured6170680-byte maximum object",
   "Literal accepted validator and complete same-object compile/replay/full-audit receipt checks",
   "Persisted one-shot request latch, preserved partial bytes and no automatic retry",
   "Complete original114 context and selected topological imports retained without native execution",
   "Literal group-v2 descriptor with actual Git member origins only after successful receiving",
   "Only six activation fields mutable; two distinct current controls excluding source author R134",
   "Exact workflow/source prefixes, forbidden consumed workflows and unchanged resource limits"
  ]
 });
 files["REVIEW_CONTRACT.json"]=j(contract);
 files["READINESS.json"]=j({
  schema:"p196-native8-three-receiver-readiness-v1",status:"PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING",
  source_commit:null,activation_base:null,root_review:null,independent_review:null,
  original_requests:0,native_processes:0,ref_mutations:0,group_count:1,selected_modules:3,
  full_endpoints:4,selected_members:24,original_context_count:114,
  authority:"Root95 alone may freeze and activate after two current nonauthor controls. This author lane performs no original acquisition."
 });
 const blocks=text=>{
  const ms=[...text.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[^\n]*\n/gm)];
  return Object.fromEntries(ms.map((m,i)=>[m[1],text.slice(m.index,i+1<ms.length?ms[i+1].index:text.length)]));
 };
 const before=blocks(I.baseline.receiver.text),after=blocks(receiver);
 const bindings=Object.keys(before).map(name=>({
  name,status:before[name]===after[name]?"UNCHANGED":"CHANGED",
  before_pin:H(before[name]),after_pin:H(after[name]),before:before[name],after:after[name]
 }));
 files["CONTROL_DELTA.json"]=j({
  schema:"p196-native8-three-receiver-exact-delta-v1",baseline_origin:I.baseline.receiver.origin,
  baseline_pin:I.baseline.receiver.pin,frames,case_frames:[],all_root_input_bytes_literal:true,
  validator_literal:true,receiver_before:H(I.baseline.receiver.text),receiver_after:H(receiver),
  workflow_before:H(I.baseline.workflow.text),workflow_after:H(workflow)
 });
 files["FUNCTION_BINDINGS.json"]=j({
  schema:"p196-native8-three-receiver-function-bindings-v1",receiver:bindings,
  validator:{literal:true,before_pin:I.baseline.validator.pin,after_pin:H(files["validate_originals.py"])},
  qualification:"Only the saved exact identity/count/schema/prefix/author-exclusion frames change. All other complete callables are byte-identical."
 });
 const oldProtocol=JSON.parse(I.baseline.protocol.text);
 files["DESCRIPTOR_PROTOCOL.json"]=j({
  schema:"p196-native8-three-receiver-descriptor-protocol-v1",group_schema:plan.descriptor_schema,batch_schema:plan.batch_schema,
  output_prefix:I.output_prefix,groups:[{
   case_id:c.case_id,expected_module_order:plan.module_order,full_endpoints:4,original_context_provider_count:114,
   original_members:24,expected_descriptor_path:c.output_prefix+"/VERIFIED_ORIGINALS.json",
   actual_descriptor_origin:null,actual_carrier_commit:null,member_key_rule:oldProtocol.groups[0].member_key_rule
  }],
  total_original_members:24,total_descriptor_plus_member_addresses:25,expected_output_additions:32,
  descriptor_frame_literal_from_baseline:true,group_fields:oldProtocol.group_fields,
  markers:["R95_RECEIVE3_NATIVE8_GROUP_DATA","R95_RECEIVE3_NATIVE8_GROUP_RESULT","R95_RECEIVE3_NATIVE8_RESULT","R95_RECEIVE3_NATIVE8_FAILED"],
  qualification:"Actual descriptor/carrier identities remain null until Root-owned verified receiving. No future native closure or acceptance is inferred."
 });
 return{files,plan,contract,cases:[c],frames,bindings};
}

