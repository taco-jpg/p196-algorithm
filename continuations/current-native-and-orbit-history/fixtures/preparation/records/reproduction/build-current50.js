return function buildFixture50(H, input) {
"use strict";
const need=(v,m)=>{if(!v)throw Error(m);};
const canonical=v=>JSON.stringify(v && typeof v==="object"?sort(v):v)+"\n";
function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object"){const r={};for(const k of Object.keys(v).sort())r[k]=sort(v[k]);return r;}return v;}
const pretty=v=>JSON.stringify(v,null,2)+"\n";
const clone=v=>JSON.parse(JSON.stringify(v));
const exactKeys=["before","files","integration_source","integration_Root_review","integration_independent_review","fixture_interface","fixture_interface_utf8","consumer_component","final11_component","current_native_producer_selection","prior31_source","prior31_review","prior31_actual_adoption"].sort();
need(JSON.stringify(Object.keys(input).sort())===JSON.stringify(exactKeys),"Exact source-only assembler input keys");
const fixedPins={
integration_source:"5f850144fefd43b608ad41904165b713d1d3d4d4",
fixture_interface:"447e578d8d103e1e060abae007f61279aef65f68",
consumer_component:"8bdb8d42631ba8f2d0802174ea782e78feb94f1e",
final11_component:"b26582e14f6e6aa5e16da4f5c389733672a0182e",
current_native_producer_selection:"063ec0faa9325d5e25aa6b840efc3bcc43d3116f",
prior31_source:"96dc3d03b869a48aead9da7b5334cec3060163da",
prior31_review:"e92f2733adb5fa96e8ed927321e12b649ac09c9e",
prior31_actual_adoption:"92aed8b2abfb2f80527bca430471e6fe2e58e92b"};
for(const [key,sha]of Object.entries(fixedPins))need(input[key]&&input[key].git_blob===sha&&Number.isSafeInteger(input[key].bytes)&&input[key].bytes>=0&&/^[0-9a-f]{64}$/.test(input[key].sha256),"Fixed accepted input selector: "+key);
need(canonical(H.pin(input.fixture_interface_utf8))===canonical(input.fixture_interface),"Complete current fixture interface");
const iface=JSON.parse(input.fixture_interface_utf8);
need(iface.method_scope.total===50&&iface.actual_fixture_results===null&&iface.actual_authority===null&&iface.actual_controller===null&&iface.actual_execution===null,"Exact inert50 source interface");
const aliases=[...iface.fixture_aliases.consumer19,...iface.fixture_aliases.Final11];
need(canonical(input.files.map(r=>({destination:r.path,identity:r.identity})))===canonical(aliases.map(r=>({destination:r.destination,identity:r.identity}))),"No caller substitution of the exact22 current source aliases");
need((input.integration_Root_review===null)===(input.integration_independent_review===null),"Current approvals bound together or remain pending");
for(const key of ["integration_Root_review","integration_independent_review"])if(input[key]!==null)need(Object.keys(input[key]).sort().join(",")==="bytes,git_blob,sha256"&&Number.isSafeInteger(input[key].bytes)&&input[key].bytes>0&&/^[0-9a-f]{40}$/.test(input[key].git_blob)&&/^[0-9a-f]{64}$/.test(input[key].sha256),"Typed current review identity "+key);
const before=input.before, files=input.files;
const expected={
"controller/run.py":"cd046f3b8f106369a649fa9f0e22668af9cee7fa",
"controller/publish.py":"08514bad208bc54733d38418b9c57d4929d69cbc",
"controller/subjects.json":"eef400553785eac7bf65c707c17aae395b91d491",
"controller/manifest.json":"b83aac05dd595bc54794dce55afe4254a3827f39",
"workflow/infrastructure-probe.yml":"57155bdfbdf8c58b869a242fa6f6f63108d0fd74",
"templates/Root-controls.json":"e5a89bd9eccb891fb5234fecf2a517edad43a93d",
"contracts/runtime-contract.json":"12719eb6824a73b985ace6e321c2a0e3885c62c5",
"reproduction/recipe.json":"3bd9a26e59b7e9803f2396f2c5d1359e2b1bc8e8"};
for(const [path,sha]of Object.entries(expected))need(H.pin(before[path]).git_blob===sha,"Exact prior31: "+path);
need(files.length===22&&new Set(files.map(r=>r.path)).size===22,"Exact22 aliases");
need(new Set(files.map(r=>r.identity.git_blob)).size===17,"Exact17 unique subjects");
for(const r of files)need(canonical(H.pin(r.complete_utf8))===canonical(r.identity)&&r.mode==="100644"&&r.identity.bytes<=1048576,"Complete exact subject: "+r.path);
const paths=files.map(r=>r.path),byPath=Object.fromEntries(files.map(r=>[r.path,r]));
const edits={};
function trans(path){let raw=before[path],spans=[];return {
replace(a,b,label){const at=raw.indexOf(a);need(at>=0&&raw.indexOf(a,at+a.length)<0,"Single region "+path+" "+label);spans.push({offset_utf16:at,before_utf8:a,after_utf8:b,label});raw=raw.slice(0,at)+b+raw.slice(at+a.length);return this;},
all(a,b,label){let from=0,n=0;while(true){const at=raw.indexOf(a,from);if(at<0)break;spans.push({offset_utf16:at,before_utf8:a,after_utf8:b,label});raw=raw.slice(0,at)+b+raw.slice(at+a.length);from=at+b.length;n++;}need(n>0,"Present token "+path+" "+label);return this;},
done(){edits[path]=spans;return raw;}
};}
const oldPrefix="p196.final11-source-fixtures",newPrefix="p196.chained-progress-source-fixtures";
const oldRoot="p196-final11-source-fixtures-",newRoot="p196-chained-progress-source-fixtures-";
const oldBranch="maintenance/subject-migration-final11-fixtures301",branch="maintenance/subject-migration-chained-progress-fixtures301";
const oldKeys='"final11_current_source","final11_current_review","final11_bound_source","final11_bound_review","discovery_data","discovery_adoption"';
const currentKeys=oldKeys+',"integration_source","integration_Root_review","integration_independent_review"';
let rt=trans("controller/run.py");
rt.all(oldPrefix,newPrefix,"Distinct current schema").all(oldRoot,newRoot,"Distinct run-root").all(oldBranch,branch,"Distinct fixed branch");
rt.replace('"""Fixed discovery-bound Final11 source fixtures; never a canonical or native run."""','"""Fixed chained-progress consumer19 and Final11 source fixtures; never native work."""',"Current purpose");
rt.replace(oldKeys,currentKeys,"Current integration approval predicates");
rt.replace('len(bundle["files"]) == 11','len(bundle["files"]) == 22',"Exact22 subject count");
const oldPathLiteral='["core/controls/final11.py","host/source/host_final11.py","core/controls/final11-plan.json","source-tests/test_final11_fresh_scope.py","source-tests/test_final11_progress_admission.py","source-tests/references/final11-before.py","source-tests/references/progress-consumer.py","source-tests/progress-inputs/package/binding-template.json","source-tests/progress-inputs/package/role-interface.json","source-tests/progress-inputs/package/donor.json","source-tests/progress-inputs/before/binding-template.json"]';
rt.replace(oldPathLiteral,JSON.stringify(paths),"Exact current subject whitelist");
rt.replace('r"(core|host|source-tests)/[A-Za-z0-9_./-]+"','r"(consumer19|full-continuation|final11)/[A-Za-z0-9_./-]+"',"Isolated current roots");
rt.replace('selection["phase_groups"] == 2 and selection["child_invocations"] == 2 and\n         selection["expected_fixture_methods"] == 31, "Exact two-suite fixture selection")',
'selection["phase_groups"] == 3 and selection["child_invocations"] == 3 and\n         selection["expected_fixture_methods"] == 50, "Exact three-suite fixture selection")',"Exact50 selection");
rt.replace('for key, path in (("final11_core", "core/controls/final11.py"),\n                      ("final11_host", "host/source/host_final11.py"),\n                      ("final11_plan", "core/controls/final11-plan.json")):',
'for key, path in (("consumer_core", "consumer19/after/package_native_evidence.py"),\n                      ("consumer_bootstrap", "consumer19/after/bootstrap_native.py"),\n                      ("consumer_exporter", "consumer19/after/export_successful_outputs.py"),\n                      ("final11_core", "final11/core/controls/final11.py"),\n                      ("final11_host", "final11/host/source/host_final11.py"),\n                      ("final11_plan", "final11/core/controls/final11-plan.json")):',"Both current subject selectors");
rt.replace('root / "core/controls/final11-plan.json"','root / "final11/core/controls/final11-plan.json"',"Preserved discovery validator current path");
rt.replace('need(phase["name"] == "final11-progress", "Exact progress fixture phase")',
'need(phase["name"] in ("consumer-progress", "final11-progress"), "Exact JSON fixture phase")\n        receipt_schema, receipt_count = {\n            "consumer-progress": ("p196.native-continuation-consumer.synthetic-tests.v1", 19),\n            "final11-progress": ("p196.final11-progress-admission.synthetic-tests.v1", 17)\n        }[phase["name"]]',"Two exact JSON fixture contracts");
rt.replace('value["schema"] == "p196.final11-progress-admission.synthetic-tests.v1"','value["schema"] == receipt_schema',"Exact receipt schema by phase");
rt.replace('value["expected_count"] == value["actual_count"] == 17','value["expected_count"] == value["actual_count"] == receipt_count',"Exact19 or17 count by phase");
rt.replace('"Unchanged R1 file-size limit for both Final11 suites"','"Unchanged R1 file-size limit for all three suites"',"Three-suite limit label");
rt.replace('["final11-fresh", "final11-progress"] and','["consumer-progress", "final11-fresh", "final11-progress"] and',"Exact three-phase order");
rt.replace('"Exact two individual fixture suites"','"Exact three individual fixture suites"',"Three-phase label");
rt.replace('len(summary["phases"]) == 2 and summary["actual_fixture_methods"] == 31 and\n        len(set(summary["qualified_fixture_ids"])) == 31 and','len(summary["phases"]) == 3 and summary["actual_fixture_methods"] == 50 and\n        len(set(summary["qualified_fixture_ids"])) == 50 and',"Exact50 final acceptance");
rt.replace('"Owned Final11 source fixtures only:14+17 against exact actual discovery-bound subjects. No owner probe, map/accounting/canonical-test/native execution or final repository acceptance."',
'"Owned current chained-progress source fixtures only:19 consumer+14 fresh+17 progress against exact selected subjects. No owner probe, map/accounting/canonical-test/native execution or final repository acceptance."',"Current result qualification");
const runner=rt.done();
let pt=trans("controller/publish.py");
pt.all(oldPrefix,newPrefix,"Distinct current schema").all(oldRoot,newRoot,"Distinct run-root").all(oldBranch,branch,"Distinct fixed branch");
pt.replace(oldKeys,currentKeys,"Current integration approval predicates");
pt.replace('len(names) == 12 and len(set(names)) == 12','len(names) == 15 and len(set(names)) == 15',"Exact15 output whitelist count");
pt.replace('{"final11-fresh", "final11-progress"} and','{"consumer-progress", "final11-fresh", "final11-progress"} and',"Exact three result phases");
pt.replace('state["actual_fixture_methods"] == 31 and len(set(state["qualified_fixture_ids"])) == 31','state["actual_fixture_methods"] == 50 and len(set(state["qualified_fixture_ids"])) == 50',"Exact50 result gate");
const publisher=pt.done();
const bundle={schema:newPrefix+".subject-bundle.v1",files};
const bundleRaw=pretty(bundle),bundlePin=H.pin(bundleRaw);
need(bundlePin.bytes<=2*1048576,"Existing2MiB bundle cap");
const oldManifest=JSON.parse(before["controller/manifest.json"]),manifest=clone(oldManifest);
manifest.schema=newPrefix+".manifest.v1";manifest.branch=branch;
manifest.integration_source=input.integration_source;
manifest.integration_Root_review=input.integration_Root_review;
manifest.integration_independent_review=input.integration_independent_review;
manifest.fixture_interface=input.fixture_interface;
manifest.consumer_component=input.consumer_component;
manifest.final11_component=input.final11_component;
manifest.current_native_producer_selection=input.current_native_producer_selection;
manifest.historical_prior31_SOURCE=input.prior31_source;
manifest.historical_prior31_SOURCE_review=input.prior31_review;
manifest.historical_prior31_actual_adoption=input.prior31_actual_adoption;
manifest.runner=H.pin(runner);manifest.publisher=H.pin(publisher);manifest.subjects=bundlePin;
manifest.subject_files=files.map(({path,mode,identity})=>({path,mode,identity}));
manifest.caps.selected_output_files=15;manifest.caps.selected_output_posts=16;
manifest.uses.consumer_fixture_invocations=1;
const selection=manifest.subject_selection;
selection.schema=newPrefix+".subject-selection.v1";
selection.phase_groups=3;selection.child_invocations=3;selection.expected_fixture_methods=50;
selection.subjects=bundlePin;
for(const [key,path]of Object.entries({
consumer_core:"consumer19/after/package_native_evidence.py",
consumer_bootstrap:"consumer19/after/bootstrap_native.py",
consumer_exporter:"consumer19/after/export_successful_outputs.py",
final11_core:"final11/core/controls/final11.py",
final11_host:"final11/host/source/host_final11.py",
final11_plan:"final11/core/controls/final11-plan.json"}))selection[key]=byPath[path].identity;
const currentPlan=JSON.parse(byPath["final11/core/controls/final11-plan.json"].complete_utf8);
const oldPlan=JSON.parse(JSON.parse(before["controller/subjects.json"]).files.find(x=>x.path==="core/controls/final11-plan.json").complete_utf8);
need(canonical(currentPlan.maintenance)===canonical(oldPlan.maintenance),"Entire adopted discovery scope remains exact");
need(currentPlan.maintenance.test_count===1016,"Fixed genuine discovery count");
const suiteSpec=[
["consumer-progress","consumer19/test_continuation_consumer.py","ContinuationConsumerTests",[]],
["final11-fresh","final11/source-tests/test_final11_fresh_scope.py","CurrentFullSourceFixtures",["-v"]],
["final11-progress","final11/source-tests/test_final11_progress_admission.py","Final11ProgressAdmissionTests",[]]];
manifest.phases=suiteSpec.map(([name,path,cls,extra])=>{
const methods=[...byPath[path].complete_utf8.matchAll(/^    def (test_[A-Za-z0-9_]+)\(/gm)].map(x=>x[1]).sort();
need(methods.length===({ "consumer-progress":19,"final11-fresh":14,"final11-progress":17})[name],"Actual source method count "+name);
return{FSIZE:1048576,argv:["-I","-B",path,...extra],class:cls,cpu:45,cwd:".",methods,name,reap:3,source:path,source_identity:byPath[path].identity,term:2,wall:45};
});
manifest.outputs=["Root-SOURCE.json","Root-INPUT.json","Root-AUTHORITY.json","authorization.json",
...manifest.phases.flatMap(p=>[p.name+".stdout",p.name+".stderr",p.name+".receipt.json"]),"source-after.json","run-summary.json"];
manifest.qualification="Exact current chained-progress SOURCE subjects only. The prior31 result stays historical. Current integration approvals are required by both authorization and publication; current controls, controller, runtime and50 results remain null.";
const manifestRaw=canonical(manifest),manifestPin=H.pin(manifestRaw);
need(manifestPin.bytes<=131072,"Existing manifest cap");
let wt=trans("workflow/infrastructure-probe.yml");
wt.all(oldBranch,branch,"Distinct fixed branch");
wt.all("subject-migration-final11-fixtures301","subject-migration-chained-progress-fixtures301","Distinct concurrency");
wt.all(oldRoot,newRoot,"Distinct run-root");
wt.replace("name: Final11 current source fixtures","name: Current chained-progress consumer and Final11 source fixtures","Current workflow title");
wt.replace("  final11-source-fixtures:","  chained-progress-source-fixtures:","Current job identity");
wt.replace("Run both exact Final11 source fixture suites","Run all three exact current source fixture suites","Three-suite step label");
function compactPin(v){return canonical(v).trimEnd();}
wt.replace(compactPin(oldManifest.runner),compactPin(manifest.runner),"Current runner pin");
wt.replace(compactPin(oldManifest.publisher),compactPin(manifest.publisher),"Current publisher pin");
wt.replace(compactPin(H.pin(before["controller/manifest.json"])),compactPin(manifestPin),"Current canonical manifest pin");
const workflow=wt.done(),workflowPin=H.pin(workflow);
const controls=JSON.parse(before["templates/Root-controls.json"]);
controls.schema=newPrefix+".inert-control-templates.v1";
const source=controls.templates["control/Root-SOURCE.json"],inputs=controls.templates["control/Root-INPUT.json"],grant=controls.templates["control/Root-AUTHORITY.json"];
for(const [label,obj]of [["SOURCE",source],["INPUT",inputs],["AUTHORITY",grant]]){
obj.schema=newPrefix+".Root-"+label+".v1";obj.manifest=manifestPin;
if("branch"in obj)obj.branch=branch;
}
source.workflow_template=workflowPin;
for(const key of ["integration_source","integration_Root_review","integration_independent_review"])source[key]=manifest[key];
inputs.subject_selection=selection;inputs.subjects=bundlePin;grant.uses=manifest.uses;
controls.subject_binding={integration_source:manifest.integration_source,integration_Root_review:manifest.integration_Root_review,integration_independent_review:manifest.integration_independent_review,fixture_interface:input.fixture_interface,
current_native_producer_selection:input.current_native_producer_selection,consumer_component:input.consumer_component,final11_component:input.final11_component,
manifest:manifestPin,subject_bundle:bundlePin,selection,workflow_template:workflowPin};
controls.qualification="Inert current50 templates only. Root must first adopt current integration and this producer, then fill exactly ten current control pointers and three workflow substitutions. Historical controls and fixture success are not reused. Current integration review pointers are source-preparation prerequisites, never authority.";
const controlsRaw=pretty(controls);
const contract=JSON.parse(before["contracts/runtime-contract.json"]);
contract.schema=newPrefix+".runtime-contract.v1";
contract.status="CONCRETE_CURRENT50_SOURCE_PENDING_CURRENT_REVIEWS_AND_ACTUAL";
contract.scope="Exactly three synthetic fixture children: consumer19, Final11 fresh14, Final11 progress17. No real map, worker, canonical gate, Lean, native, cache or original endpoint.";
contract.source_lineage={prior31_source:input.prior31_source,prior31_review:input.prior31_review,prior31_actual_adoption:input.prior31_actual_adoption,current_integration:input.integration_source,current_integration_Root_review:input.integration_Root_review,current_integration_independent_review:input.integration_independent_review};
contract.controller={parent:manifest.controller_parent,branch,ownership:manifest.ownership,paths:manifest.controller_files,leaves:8,workflow_template:workflowPin,runner:manifest.runner,publisher:manifest.publisher,manifest:manifestPin,controls_template:H.pin(controlsRaw)};
contract.subjects={bundle:bundlePin,files:manifest.subject_files,aliases:22,unique_bodies:17,complete_decoded_bytes:files.reduce((n,r)=>n+r.identity.bytes,0),maximum_leaf_bytes:Math.max(...files.map(r=>r.identity.bytes)),fixture_interface:input.fixture_interface};
contract.phases=manifest.phases;
contract.execution={limits:manifest.caps,argv:manifest.phases.map(p=>({phase:p.name,argv:["python3",...p.argv],cwd:"isolated subjects root"})),true_exits_required:true,complete_separate_streams:true,process_group_reaped_and_absent:true,source_before_after_required:true};
contract.admission={schema_guard:newPrefix,actual_discovery_scope:"The entire prior accepted maintenance subtree remains literal;1016 source-bound IDs, no caller override.",current_integration_source:input.integration_source,current_approvals:{Root:input.integration_Root_review,independent:input.integration_independent_review},control_null_pointers:controls.fillable_control_pointers};
contract.output_contract={paths:manifest.outputs,selected_files:15,selected_posts_including_custody:16,maximum_files:20,maximum_posts:21,aggregate_decoded_bytes:12582912,each_file_bytes:1048576,publication_protocol:"Exact immutable Git blob POST+created identity; no ref/commit writes, retries or redirects. Root independently rereads every body."};
contract.finite_fit={bundle_bytes:bundlePin.bytes,bundle_cap:2097152,bundle_margin:2097152-bundlePin.bytes,manifest_bytes:manifestPin.bytes,manifest_cap:131072,each_leaf_cap:1048576,three_children_max_wall_with_cleanup:150,execute_wall:480,publisher_max_selected_requests_wall:16*8,publisher_wall:180,workflow_timeout_minutes:20,actual_peak_memory:null,actual_elapsed:null,actual_stream_bytes:null};
contract.historical_qualification="Historical31 passed against exact predecessor subjects only. This current50 SOURCE and its qualified JS checks do not claim Python, actual50, native, restored cache, canonical or final acceptance.";
contract.bound_selection=selection;
contract.pending={current_integration_Root_review:input.integration_Root_review,current_integration_independent_review:input.integration_independent_review,controller_SOURCE_review:null,genuine_controls:null,authority:null,controller:null,run:null,actual50:null,publication:null};
const contractRaw=pretty(contract);
const recipe=JSON.parse(before["reproduction/recipe.json"]);
recipe.schema=newPrefix+".reproduction.v1";
recipe.status=contract.status;recipe.scope=contract.scope;
recipe.mechanisms={runner:manifest.runner,publisher:manifest.publisher,workflow_template:workflowPin,manifest:manifestPin,subjects:bundlePin,controls_template:H.pin(controlsRaw),runtime_contract:H.pin(contractRaw)};
recipe.steps=[
{step:1,action:"Authenticate complete accepted prior31 SOURCE96dc, its peer e92 and historical actual adoption92a; authenticate current integration SOURCE5f850, complete current components and exact22-alias fixture interface. Keep prior execution attached to prior source identities."},
{step:2,action:"Run this deterministic pure source assembler on those exact whole bodies and genuine current integration reviews when issued. It accepts no caller fixture count, current native result, run, grant or authority."},
{step:3,action:"Preserve the exact22 alias bodies and relative layout; verify every whole identity, maximum1MiB leaf, whole2MiB bundle and canonical compact manifest encoding. Current50=19+14+17 follows the unchanged source method declarations."},
{step:4,action:"Reconstruct all eight whole forward/inverse pairs. Inspect all changed predicates; preserve the exact supervisor process/stream/resource and publisherHTTP implementations and every existing cap."},
{step:5,action:"Independent and Root SOURCE review must close this concrete current selection. Root alone fills the retained ten genuine control pointers and three workflow substitutions, verifies fresh ownership/time/absence, creates exact8leaves4dirs on sole1f193, and obtains independent ACTUAL review before activation."},
{step:6,action:"After the separately authorized first-create push, authenticate actual controller and current subjects, then run three independent45-second children with2secondTERM+3secondreap cleanup,45/46CPU,1GiBAS,64MiBstack and1MiBFSIZE/eachstream."},
{step:7,action:"Retain all true exits, complete per-suite stdout/stderr, exact method/class IDs,19/17JSON receipts, empty fresh14stdout, source-before/after and failures. The isolated token-bearing publisher performs at most16 selected immutable POSTs within unchanged20file/21POST/12MiB limits."},
{step:8,action:"Root and an independent reviewer wholly read all15 evidence bodies and custody, provider/event/actualsource joins and50outcomes. No inherited prior31 pass or current native acceptance is transferred."}];
recipe.bound_selection=controls.subject_binding;
recipe.mechanism_predecessor={source:input.prior31_source,independent_review:input.prior31_review,historical_actual:input.prior31_actual_adoption};
recipe.future_unknowns={integration_Root_review:input.integration_Root_review,integration_independent_review:input.integration_independent_review,Root_controls:null,SOURCE_review:null,actual_controller:null,actual_delivery:null,actual_results:null,actual_run:null};
const after={
"controller/run.py":runner,"controller/publish.py":publisher,"controller/subjects.json":bundleRaw,
"controller/manifest.json":manifestRaw,"workflow/infrastructure-probe.yml":workflow,
"templates/Root-controls.json":controlsRaw,"contracts/runtime-contract.json":contractRaw,
"reproduction/recipe.json":pretty(recipe)};
function oneSpan(a,b,label){let start=0;while(start<a.length&&start<b.length&&a[start]===b[start])start++;if(start===a.length&&start===b.length)return[];let ae=a.length,be=b.length;while(ae>start&&be>start&&a[ae-1]===b[be-1]){ae--;be--;}return[{offset_utf16:start,before_utf8:a.slice(start,ae),after_utf8:b.slice(start,be),label}];}
const pairs=Object.entries(after).map(([path,body])=>{
const spans=edits[path]||oneSpan(before[path],body,"Complete metadata or bundle successor");let forward=before[path];
for(const s of spans){need(forward.slice(s.offset_utf16,s.offset_utf16+s.before_utf8.length)===s.before_utf8,"Forward span "+path);forward=forward.slice(0,s.offset_utf16)+s.after_utf8+forward.slice(s.offset_utf16+s.before_utf8.length);}
need(forward===body,"Whole forward "+path);
let inverse=body;const inv=[...spans].reverse().map(s=>({offset_utf16:s.offset_utf16,before_utf8:s.after_utf8,after_utf8:s.before_utf8,label:s.label}));
for(const s of inv){need(inverse.slice(s.offset_utf16,s.offset_utf16+s.before_utf8.length)===s.before_utf8,"Inverse span "+path);inverse=inverse.slice(0,s.offset_utf16)+s.after_utf8+inverse.slice(s.offset_utf16+s.before_utf8.length);}
need(inverse===before[path],"Whole inverse "+path);
return{path,before:{identity:H.pin(before[path]),complete_utf8:before[path]},after:{identity:H.pin(body),complete_utf8:body},forward:spans,inverse:inv};
});
return{schema:"p196.chained-progress-source-fixtures.assembled.v1",status:input.integration_Root_review&&input.integration_independent_review?"SOURCE_ONLY_PENDING_CONTROLLER_REVIEW":"DRAFT_SOURCE_ONLY_CURRENT_INTEGRATION_APPROVALS_PENDING",
records:Object.entries(after).map(([path,complete_utf8])=>({path,identity:H.pin(complete_utf8),complete_utf8})),
correspondence:{schema:"p196.chained-progress-source-fixtures.whole-correspondence.v1",coordinate_system:"Sequential current-body UTF16 offsets; completeUTF8 before/after and forward/inverse retained.",pairs},
fit:contract.finite_fit,actual_python:null,actual_controller:null,actual_authority:null,actual_run:null};
};