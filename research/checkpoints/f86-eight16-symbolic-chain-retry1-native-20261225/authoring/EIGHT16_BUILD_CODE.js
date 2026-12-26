
const H=new Function("s",load("first38_success:hash_js")+"return pins(s);");
const b=load("eight16gate:baseline_bodies"),s=load("eight16gate:source_bodies"),review=load("eight16gate:source_review");
const mod=review.module,endpoint=review.endpoint,root=load("eight16gate:root"),branch=load("eight16gate:branch"),workflowPath=load("eight16gate:workflow_path");
const authority={file:"source_reviews/OuterElevenTenEightFourNineSixteen.json",bytes:37627,sha256:"3494ec4d4a3b0508527cb21973c21f131ce7283f6ef20d9c27824589dcb81e45",review_commit:"6ccb26a20b552a1a83f6b612d95543e7625fffe9",candidate_commit:"54a57cea712ce712974982d01094af3a2ae992a7"};
const authmap={[mod]:authority},controllerGroups=[],workflowGroups=[];
let controller=b["run_gate.py"].content,workflow=b["WORKFLOW.yml"].content;
function replace(which,label,before,after,count=1){let current=which==="controller"?controller:workflow;const actual=current.split(before).length-1;if(count<1||actual!==count||before===after)throw Error(label+": exact occurrence mismatch "+actual);current=current.split(before).join(after);(which==="controller"?controllerGroups:workflowGroups).push({label,before,after,occurrences:count});if(which==="controller")controller=current;else workflow=current;}
replace("controller","descriptive_module_scope",'"""One same-history Eight18 consumer; forty-three accepted inputs are restored without execution."""','"""One same-history Eight16 incoming/tenth consumer; forty-three accepted inputs are restored without execution."""');
replace("controller","schema",'SCHEMA = "p196-r64-eight18-native-v1"','SCHEMA = "p196-r64-eight16-native-v1"');
for(const [name,value] of [
 ["EXACT_TARGETS","(("+JSON.stringify(mod)+", "+JSON.stringify(review.source.sha256)+", "+JSON.stringify(review.audit.sha256)+"),)"],
 ["EXACT_ENDPOINTS",JSON.stringify({[mod]:endpoint})],
 ["EXACT_SOURCE_AUTHORITIES",JSON.stringify(authmap)],
 ["TASK",JSON.stringify(load("eight16gate:claim").task.taskId)],
 ["BRANCH",JSON.stringify(branch)]
]){const line=controller.split("\n").find(x=>x.startsWith(name+" = "));replace("controller",name,line,name+" = "+value);}
replace("controller","current_source_admission_candidate",'resolution["source_candidate_commit"] == "f5f690dde616a2e0e3c5c79eab2193ff7b2961ac"','resolution["source_candidate_commit"] == "54a57cea712ce712974982d01094af3a2ae992a7"');
replace("controller","current_source_admission_review",'resolution["source_review_commit"] == "f88f264c48c263729040577126fa49077c311ed5"','resolution["source_review_commit"] == "6ccb26a20b552a1a83f6b612d95543e7625fffe9"');
replace("controller","independent_control_status",'"PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE"','"PASS_EIGHT16_43_SOURCE_CONTROL_REVIEW_INACTIVE"');
const requiredAddition=[
 "current_source/SOURCE_MANIFEST.json","current_source/ENDPOINTS.json","current_source/PUBLIC_TYPES.json",
 "current_source/EXACT_SOURCE_CLOSURE.json","current_source/authority/ACCEPTED_INPUTS43.json",
 "current_source_review/INDEPENDENT_SOURCE_REVIEW.json","current_source_review/INDEPENDENT_BINDINGS.json",
 "transport/proposal/CACHE_SOURCE_TRANSPORT_CONTRACT.json","transport/proposal/PROPOSED_PRESEED.py.txt",
 "transport/review/INDEPENDENT_SOURCE_CACHE_REVIEW.json","transport/CACHE_PRESEED.py.txt","transport/CACHE_PRESEED_ADAPTATION.json"
];
replace("controller","new_current_required_authorities",'    prior_pins_path = packet / "original42/gate_pins.json"\n',"    required.update("+JSON.stringify(requiredAddition)+")\n"+'    prior_pins_path = packet / "original42/gate_pins.json"\n');
const start=controller.indexOf('    need(pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES,\n');
const stop=controller.indexOf('    handoff, manifest, modules, graph = validate_original_authority(packet, pins, helper, restore)\n',start);
if(start<0||stop<start)throw Error("source-review replacement anchor absent");
const reviewBlock=load("eight16gate:new_review_block");
if(typeof reviewBlock!=="string")throw Error("new review block missing");
replace("controller","exact_current_source_review_type_and_cache_unit_contract",controller.slice(start,stop),reviewBlock);
replace("controller","current_acceptance_description",'"Only one full-type same-history Eight18 tail consumer; forty-three accepted inputs unchanged, no canonical ledger/key or main publication."','"Only one full-type same-history Eight16 incoming/tenth consumer; forty-three accepted inputs unchanged, no canonical ledger/key or main publication."');
const oldRoute="f86-eight18-explicit-carry-native-20261225",newRoute="f86-eight16-actual-incoming-tenth-native-20261225";
replace("workflow","fresh_route_and_packet",oldRoute,newRoute,workflow.split(oldRoute).length-1);
replace("workflow","work_evidence_cache_basenames","r64-eight18","r64-eight16",workflow.split("r64-eight18").length-1);
replace("workflow","selected_module_name","OuterElevenTenEightFourNineEighteen","OuterElevenTenEightFourNineSixteen",workflow.split("OuterElevenTenEightFourNineEighteen").length-1);
replace("workflow","selected_source_sha256","20aab6b2f3c064eb0cd3c6c5a3cc799b6caa8c8131d64ea4b735d834820ae0df",review.source.sha256,workflow.split("20aab6b2f3c064eb0cd3c6c5a3cc799b6caa8c8131d64ea4b735d834820ae0df").length-1);
replace("workflow","selected_audit_sha256","96e05ca88e33941d585dcb5b0e4cfe64a48e2b8a0bf62c9920621a21043e61cf",review.audit.sha256,workflow.split("96e05ca88e33941d585dcb5b0e4cfe64a48e2b8a0bf62c9920621a21043e61cf").length-1);
replace("workflow","selected_source_bytes",'"bytes":30052','"bytes":40779',workflow.split('"bytes":30052').length-1);
replace("workflow","selected_audit_bytes",'"bytes":3070','"bytes":3341',workflow.split('"bytes":3070').length-1);
replace("workflow","descriptive_target_name","Eight18","Eight16",workflow.split("Eight18").length-1);
replace("workflow","descriptive_workflow_name","f86-eight18-explicit-carry-native\n","f86-eight16-actual-incoming-tenth-native\n",2);
replace("workflow","artifact_name","          name: f86-eight18-","          name: f86-eight16-",1);
replace("workflow","selected_operation_description","Eight16 tail","Eight16 incoming/tenth",workflow.split("Eight16 tail").length-1);
const originalPreseed=load("eight16gate:transport_body:preseed");
const preseed=originalPreseed.replace("'r64-eight18-tenth-native-cache'","'r64-eight16-native-cache'");
if(preseed===originalPreseed||preseed.replace("'r64-eight16-native-cache'","'r64-eight18-tenth-native-cache'")!==originalPreseed)throw Error("preseed adaptation inverse");
const preseedBlock="          python3 - <<'P196_EIGHT49_CACHE_PRESEED'\n"+preseed.split("\n").filter((_,i,a)=>i<a.length-1).map(x=>"          "+x+"\n").join("")+"          P196_EIGHT49_CACHE_PRESEED\n";
replace("workflow","authenticated_accepted_source_cache_preseed",'          mkdir "$RUNNER_TEMP/r64-eight16-native-cache"\n','          mkdir "$RUNNER_TEMP/r64-eight16-native-cache"\n'+preseedBlock);
function verifyInverse(current,groups,original){for(const d of [...groups].reverse()){if(current.split(d.after).length-1!==d.occurrences)throw Error("inverse occurrences "+d.label);current=current.split(d.after).join(d.before);}if(current!==original)throw Error("whole inverse differs");}
verifyInverse(controller,controllerGroups,b["run_gate.py"].content);verifyInverse(workflow,workflowGroups,b["WORKFLOW.yml"].content);
store("eight16gate:controller",controller);store("eight16gate:workflow",workflow);store("eight16gate:controller_groups",controllerGroups);store("eight16gate:workflow_groups",workflowGroups);store("eight16gate:source_authorities",authmap);store("eight16gate:adapted_preseed",preseed);store("eight16gate:preseed_block",preseedBlock);
return {controller:H(controller),workflow:H(workflow),controller_groups:controllerGroups.length,workflow_groups:workflowGroups.length,preseed:H(preseed)};
