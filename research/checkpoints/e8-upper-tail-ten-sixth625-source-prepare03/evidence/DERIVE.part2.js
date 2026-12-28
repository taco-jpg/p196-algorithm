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
const inverse={schema:"p196.e8-upper-tail-ten-source03-preparation-exact-inverses.v1",baseline:I.baseline_pins,current:Object.fromEntries(Object.entries(artifacts).map(([k,v])=>[k,v.pin])),
driver:{namespace_groups:namespaceDriver.groups,source_guard_group:guardChange.group,global_regions:globalChanges.rows},
workflow:{namespace_groups:workflowNamespace.groups,plan_digest_group:workflowPlan.group},
json:Object.fromEntries([["descriptor",I.baseline.descriptor,descriptor],["proof_plan",I.baseline.plan,plan],["static",I.baseline.static,st],["outer",I.baseline.outer,outer]].map(([k,a,b])=>[k,{before:G.textPin(JSON.stringify(a,null,2)+"\n"),after:artifacts[k].pin,groups:u.rootDeltas(a,b)}])),
all42headers_unchanged:true,unchanged_complete_functions:functionDeltas.filter(x=>x.whole_body_unchanged).map(x=>x.name),
changed_complete_functions:functionDeltas.filter(x=>!x.whole_body_unchanged).map(x=>x.name)};
return{artifacts,inverse,functionDeltas,bundlePins,namespaceDriver,workflowNamespace,descriptor,plan,outer,static:st,targetBinding};
})
