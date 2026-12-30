function finalizeHead13(load,store,H){
const copy=x=>JSON.parse(JSON.stringify(x)), ser=x=>JSON.stringify(x,null,2)+"\n", put=(k,raw)=>{if(load(k))throw Error("existing "+k);store(k,{raw,pin:H.pin(raw),status:"PREPARED"});return H.pin(raw)};
if(load("head13/fixture_review_closed")!==true||load("head13/compat_review_closed")!==true)throw Error("peer pending");
const baseline=load("head13/inputs_template"), wf=load("head13/workflow_template"), cfg=copy(load("head13/final_inputs_draft").value), peer=load("head13/root_fixture_review");
if(peer.value.counts.failed!==0||peer.value.counts.passed!==807)throw Error("fixture peer");
cfg.source_packet.fixture_independent_review=peer.pin;
cfg.source_packet.fixture_independent_comparison=peer.pin;
cfg.author_validation.fixture_peer=peer.pin;
cfg.author_validation.status="CURRENT_SOURCE_CONTROL_METADATA_AND_FIXED37_PEERS_CLOSED_HOSTED_GATES_PENDING";
cfg.author_validation.pending=["exact_immutable_candidate_release","hosted_AST_and_all37_cases","selected2_Native33_raw_identity_gate","selected1_official_Forward_raw_identity_gate"];
const raw=ser(cfg), before=JSON.parse(baseline.raw);
if(ser(before)!==baseline.raw)throw Error("baseline formatting");
if(cfg.ready!==false||cfg.controller.git_blob!=="6e091b12784950245b831740e560468ed63b67cc"||cfg.tests.git_blob!=="b337e5a1349b2253cb017dc39658c46d3508f64b")throw Error("current literal");
if(cfg.source_stage_commit!=="ed9f6380b03781d8a8a484642428633f079d3d34"||cfg.source_stage_tree!=="855082f5d9b3b9e7b63d26e51890f9ccc1c1eb65")throw Error("stage");
const ops=[];
for(const key of Object.keys(cfg))if(JSON.stringify(before[key])!==JSON.stringify(cfg[key]))ops.push({key,had_before:Object.hasOwn(before,key),before:before[key]??null,after:cfg[key]});
const f=copy(before);for(const x of ops)f[x.key]=copy(x.after);
const b=copy(cfg);for(const x of [...ops].reverse()){if(x.had_before)b[x.key]=copy(x.before);else delete b[x.key]}
if(ser(f)!==raw||ser(b)!==baseline.raw)throw Error("whole input inverse");
const inputPin=H.pin(raw);
if(wf.raw.split(baseline.pin.sha256).length!==2)throw Error("workflow unique digest");
const wraw=wf.raw.replace(baseline.pin.sha256,inputPin.sha256);
if((raw.match(/"ready": false/g)||[]).length!==1)throw Error("unique ready");
const ready=raw.replace('"ready": false','"ready": true'),readyPin=H.pin(ready);
const rw=wraw.replace(inputPin.sha256,readyPin.sha256);
put("head13/final_inputs",raw);put("head13/final_workflow",wraw);
put("head13/ready_inputs",ready);put("head13/ready_workflow",rw);
put("head13/final_inputs_inverse",ser({schema:"p196-head13-final-inputs-whole-inverse-v1",before:baseline.pin,after:inputPin,operations:ops,forward_equal:true,reverse_equal:true}));
put("head13/final_workflow_inverse",ser({schema:"p196-head13-final-workflow-whole-inverse-v1",before:wf.pin,after:H.pin(wraw),operations:[{before:baseline.pin.sha256,after:inputPin.sha256,count:1}],forward_equal:true,reverse_equal:wraw.replace(inputPin.sha256,baseline.pin.sha256)===wf.raw}));
put("head13/ready_projection",ser({schema:"p196-head13-exact-ready-projection-v1",inert_inputs:inputPin,inert_workflow:H.pin(wraw),ready_inputs:readyPin,ready_workflow:H.pin(rw),input_operation:{before:'"ready": false',after:'"ready": true',count:1},workflow_operation:{before:inputPin.sha256,after:readyPin.sha256,count:1},scope:cfg.scope,required_synthetic_tests:cfg.required_synthetic_tests,status:"SOURCE_ONLY_NOT_ACTIVATED_FINAL_ROOT_BOUNDARY_PENDING"}));
return {inputPin,workflowPin:H.pin(wraw),readyPin,readyWorkflowPin:H.pin(rw),input_operations:ops.length,keys:ops.map(x=>x.key)};
}