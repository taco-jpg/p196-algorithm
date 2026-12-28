(function deriveThirteenLateCarryPreparation(I,H,G,utilFactory){
const u=utilFactory(H,G), n=I.names, ns=(v)=>JSON.parse(u.groups(JSON.stringify(v),I.namespace_groups).s), pins=I.pins;
if(!pins.source_adoption)throw Error("Final independent source-author adoption is required");
const target=u.clone(I.target), descriptor=ns(I.baseline.descriptor);
descriptor.targets=[target];descriptor.target_order=[n.module];
Object.assign(descriptor,{source_packet:pins.source_packet,source_api:pins.source_api,
source_dependencies:pins.source_dependencies,current_source_review:pins.peer,
current_source_checks:pins.source_checks,source_author_custody:pins.source_custody,
complete105:pins.complete105,source_author_manifest:pins.source_manifest,
source_author_handoff:pins.source_handoff,source_root_adoption:pins.source_adoption,
source_review_qualification:"The independent 544-check mathematical/interface report and final root source-author adoption are separate exact documents. The earlier report pending-author flag is historical and is resolved only by the final adoption."});
delete descriptor.source_peer_final_custody_locator;
delete descriptor.source_peer_final_custody_qualification;
delete descriptor.source_peer_manifest;
const descriptorText=JSON.stringify(descriptor,null,2)+"\n",descriptorPin=G.textPin(descriptorText);
const outer=ns(I.baseline.outer), stage=outer.staging;
const bind=(key,path,pin)=>stage[key]={path,...pin};
bind("source_packet","history/THIRTEEN_LATE_CARRY_SOURCE_PACKET.json",pins.source_packet);
bind("source_api","history/THIRTEEN_LATE_CARRY_SOURCE_API.json",pins.source_api);
bind("source_dependencies","history/THIRTEEN_LATE_CARRY_SOURCE_DEPENDENCIES.json",pins.source_dependencies);
bind("source_review","reviews/THIRTEEN_LATE_CARRY_SOURCE_PEER.json",pins.peer);
bind("source_checks","reviews/THIRTEEN_LATE_CARRY_SOURCE_CHECKS.json",pins.source_checks);
bind("source_author_custody","reviews/THIRTEEN_LATE_CARRY_AUTHOR_CUSTODY.json",pins.source_custody);
bind("complete105_binding","dependencies/COMPLETE_ACCEPTED105.json",pins.complete105);
bind("input_bindings","component/CURRENT_INPUT_BINDINGS.json",pins.input_bindings);
bind("closed_source_descriptor","specification/THIRTEEN_LATE_CARRY_TARGET_DESCRIPTOR.json",descriptorPin);
stage.required_project_dependency_names=I.required_names;
stage.target_order=stage.source_modules=[n.module];
stage.per_source_project_dependency_counts={[n.module]:105};
const evidenceByPath=new Map(Object.values(stage).filter(x=>x&&typeof x==="object"&&!Array.isArray(x)&&x.git_blob&&x.path).map(x=>[x.path,x]));
stage.evidence_copies=stage.evidence_copies.map(x=>{const p=evidenceByPath.get(x.bundle_path);if(!p)throw Error("Missing evidence binding "+x.bundle_path);return{...x,sha256:p.sha256,bytes:p.bytes};});
const plan=ns(I.baseline.plan);
const oldModule=Object.values(plan.modules)[0],targetBinding={};
for(const k of Object.keys(oldModule)){if(!(k in target))throw Error("Target field "+k);targetBinding[k]=target[k];}
plan.target_order=[n.module];plan.modules={[n.module]:targetBinding};
const oldEvidence=I.baseline.plan.evidence.slice(0,465);
plan.evidence=oldEvidence.concat(stage.evidence_copies.concat(stage.actual_metadata).map(({path,sha256,bytes})=>({path,sha256,bytes})));
plan.support_files=I.baseline.plan.support_files.slice(0,21).concat(stage.source_control_bindings.map(({path,sha256,bytes})=>({path,sha256,bytes})));
const stageKey=n.stage_key,planStage=plan[stageKey];
planStage.current_source_review=stage.source_review;planStage.current_source_checks=stage.source_checks;
planStage.accepted_dependency_names=stage.required_project_dependency_names;
planStage.actual_metadata=stage.actual_metadata;planStage.source_control_installations=stage.source_control_bindings;
plan.scope.per_source_dependency_counts={[n.module]:105};
const planText=JSON.stringify(plan,null,2)+"\n",planPin=G.textPin(planText);
stage.proof_plan={path:n.checkpoint+"/bundle/proof_plan.json",sha256:planPin.sha256,bytes:planPin.bytes};
const st=ns(I.baseline.static), targetBundle="bundle/source/"+n.module.replaceAll(".","/")+".lean";
const bundlePins={};bundlePins[targetBundle]=pins.source;bundlePins["bundle/proof_plan.json"]=planPin;
for(const p of evidenceByPath.values())bundlePins["bundle/"+p.path]={git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes};
st.bundle_files=st.bundle_files.map(x=>{const p=bundlePins[x.path];if(!p)throw Error("Missing bundle "+x.path);return{path:x.path,sha256:p.sha256,bytes:p.bytes};});
st.bundle_bytes=st.bundle_files.reduce((s,x)=>s+x.bytes,0);
const staticText=JSON.stringify(st,null,2)+"\n",staticPin=G.textPin(staticText);
stage.static_inputs={path:n.controls+"/STATIC_FILES.json",sha256:staticPin.sha256,bytes:staticPin.bytes};
const namespaceDriver=u.groups(I.baseline.driver,I.namespace_groups);
const baselineGuardAfterNamespace=u.groups(I.baseline.guard,I.namespace_groups).s;
let driver=namespaceDriver.s;const guardChange=u.literal(driver,baselineGuardAfterNamespace,I.current_guard,"complete current source-schema adapter");driver=guardChange.s;
const gs=u.globals(driver),changes={};
for(const [k,v]of Object.entries({BRANCH:n.branch,WORKFLOW:n.workflow,SCHEMA:outer.schema,
HELPERS:outer.helpers,C11:n.controls,STATIC_INPUTS:stage.static_inputs,INPUT_CHECKPOINT:n.checkpoint,STAGING:stage,
BUNDLE_BINDINGS:st.bundle_files,NEW_PLAN:n.new_plan,SOURCE_PREFIX:n.source_prefix,EVIDENCE_PREFIX:n.evidence,
LOCAL_BRANCH:n.local_branch,COHORT_ID:n.cohort,TARGET_ORDER:[n.module],TARGET_BINDINGS:plan.modules,
EXPECTED_COUNTS:plan.target_counts,EXPECTED_SCOPE:plan.scope,NATIVE_RESULT_INTAKE:stage.native_result_intake,
SOURCE_CONTROL_BINDINGS:stage.source_control_bindings})){
if(!u.same(gs[k].value,v))changes[k]=v;}
const globalChanges=u.setGlobals(driver,changes);driver=globalChanges.s;
const driverPin=G.textPin(driver);outer.runner={...outer.runner,path:n.controls+"/hosted_primitive_two_prepare.py",sha256:driverPin.sha256,bytes:driverPin.bytes};
const outerText=JSON.stringify(outer,null,2)+"\n",outerPin=G.textPin(outerText);
const workflowNamespace=u.groups(I.baseline.workflow,I.namespace_groups);
const workflowPlan=u.literal(workflowNamespace.s,G.textPin(JSON.stringify(I.baseline.outer,null,2)+"\n").sha256,outerPin.sha256,"current outer-plan digest");
const workflow=workflowPlan.s,workflowPin=G.textPin(workflow);
const functionsBefore=u.declarations(I.baseline.driver),functionsAfter=u.declarations(driver);
if(functionsBefore.length!==42||functionsAfter.length!==42)throw Error("Function count");
const functionDeltas=functionsBefore.map((x,i)=>{const y=functionsAfter[i];if(x.name!==y.name||x.header!==y.header)throw Error("Function header changed");return{name:x.name,header:x.header,before:x,after:y,whole_body_unchanged:x.text===y.text};});
const artifacts={descriptor:{text:descriptorText,pin:descriptorPin,value:descriptor},proof_plan:{text:planText,pin:planPin,value:plan},
static:{text:staticText,pin:staticPin,value:st},driver:{text:driver,pin:driverPin},outer:{text:outerText,pin:outerPin,value:outer},
workflow:{text:workflow,pin:workflowPin},guard:{text:I.current_guard,pin:G.textPin(I.current_guard)}};
const inverse={schema:"p196.e8-thirteen-late-carry-source01-preparation-exact-inverses.v1",baseline:I.baseline_pins,current:Object.fromEntries(Object.entries(artifacts).map(([k,v])=>[k,v.pin])),
driver:{namespace_groups:namespaceDriver.groups,source_guard_group:guardChange.group,global_regions:globalChanges.rows},
workflow:{namespace_groups:workflowNamespace.groups,plan_digest_group:workflowPlan.group},
json:Object.fromEntries([["descriptor",I.baseline.descriptor,descriptor],["proof_plan",I.baseline.plan,plan],["static",I.baseline.static,st],["outer",I.baseline.outer,outer]].map(([k,a,b])=>[k,{before:G.textPin(JSON.stringify(a,null,2)+"\n"),after:artifacts[k].pin,groups:u.rootDeltas(a,b)}])),
all42headers_unchanged:true,unchanged_complete_functions:functionDeltas.filter(x=>x.whole_body_unchanged).map(x=>x.name),
changed_complete_functions:functionDeltas.filter(x=>!x.whole_body_unchanged).map(x=>x.name)};
return{artifacts,inverse,functionDeltas,bundlePins,namespaceDriver,workflowNamespace,descriptor,plan,outer,static:st,targetBinding};
})
