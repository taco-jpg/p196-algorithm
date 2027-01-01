return function render(H,prior,facts) {
"use strict";
const TARGET={commit:"09ba20ed4e311a3aff58ee99c63c56d46b18230f",tree:"4786488432d04cc2d9b09577772a367b4ee2fea9",lean_tree:"5fa6e4f639ddea7b55ff360eb034c0b1af605d3f"};
const OLD={input:"7c616efea5c09f6e75bb7a5cdeb6cf81f02f59c5",driver:"622c4b56bfbae4f704a9fd151630b9ab33a8cd66",manifest:"8527394d9e68fea9d4a4a851c9406515bd576229",workflow:"66da3bac5a5767cd43617411157ea4d610c41ece"};
function need(v,m){if(!v)throw Error(m);}
function sort(v){return Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;}
function eq(a,b){return JSON.stringify(sort(a))===JSON.stringify(sort(b));}
function enc(v){return JSON.stringify(v,null,2)+"\n";}
function pin(v){return H.pin(v);}
function goodPin(v){return v&&eq(Object.keys(v).sort(),["bytes","git_blob","sha256"])&&Number.isSafeInteger(v.bytes)&&v.bytes>0&&typeof v.git_blob==="string"&&typeof v.sha256==="string"&&/^[a-f0-9]{40}$/.test(v.git_blob)&&/^[a-f0-9]{64}$/.test(v.sha256);}
for(const [k,sha] of Object.entries(OLD))need(typeof prior[k]==="string"&&pin(prior[k]).git_blob===sha,"Exact predecessor "+k);
need(facts.schema==="p196.public-full.common03-fresh-measured-native-facts.v1"&&facts.status==="COMPLETE_ACTUAL_MEASUREMENT_AND_CUSTODY_BOUND"&&eq(facts.target,TARGET),"Actual measured facts required");
need(facts.source_only===true&&facts.native_acceptance===false&&facts.old_products.length===0&&facts.cross_run_restore===false&&facts.inherited_replay_credit===0&&facts.first_job==="common00","Fresh current run and no transferred acceptance");
const counts={expected_input_files:8228,expected_lean_files:8218,expected_modules:7525,expected_registry_fragments:688};
need(eq(facts.counts,counts)&&facts.source_fixture_cases===65&&facts.custody_fixture_cases===12,"Complete current measurement case/count domain");
need(Number.isSafeInteger(facts.common_modules)&&facts.common_modules>=0&&Number.isSafeInteger(facts.exclusive_modules)&&facts.exclusive_modules>=0&&facts.common_modules+facts.exclusive_modules===7525,"Typed exact current schedule counts");
need(facts.common_batches===32&&facts.total_batches===36&&facts.fresh_official_replays===7525&&facts.literal_audits===5&&typeof facts.graph_sha256==="string"&&/^[a-f0-9]{64}$/.test(facts.graph_sha256),"Literal full-gate schedule obligations");
const names=["current-inputs-before.json","current-graph-and-weights.json","current-four-plan.json","current-shared-plan.json","current-registry.json","current-source-domain.json","current-inputs-after.json"];
need(eq(Object.keys(facts.whole_outputs).sort(),[...names].sort())&&names.every(n=>goodPin(facts.whole_outputs[n])&&facts.whole_outputs[n].bytes<=16777216)&&names.reduce((s,n)=>s+facts.whole_outputs[n].bytes,0)<=67108864,"All seven finite whole current outputs");
for(const role of ["measurement_summary","measurement_execution","source_assessment","custody_receipt","Root_measurement_observation","complete_data_join"])need(goodPin(facts[role]),"Whole original current observation "+role);
need(goodPin(facts.measurement_configuration)&&goodPin(facts.custody_configuration)&&facts.measurement_configuration.git_blob==="63df99e25cf0fef9b461860589125d4f7509de75"&&facts.custody_configuration.git_blob==="25a96299e5d74f1903deba4e9352ff14e6458c3d","Exact selected measurement/custody configuration");
const old=JSON.parse(prior.input),cfg=JSON.parse(prior.input);
need(enc(old)===prior.input,"Exact predecessor input serialization");
cfg.snapshot=TARGET;Object.assign(cfg,counts);
const s=cfg.closed_prefix_schedule;
s.expected_common_modules=facts.common_modules;s.expected_exclusive_modules=facts.exclusive_modules;
s.literal_four_plan=facts.whole_outputs["current-four-plan.json"];s.literal_shared_plan=facts.whole_outputs["current-shared-plan.json"];
s.measured_graph=facts.whole_outputs["current-graph-and-weights.json"];s.measured_graph_sha256=facts.graph_sha256;
s.measured_graph_qualification="Complete fresh09ba source-only observations are retained as immutable Git evidence. Native preflight recomputes the literal graph and both plans from the repaired exact checkout. Every7525 compilation and same-object official replay plus all five audits remains required. The schedule starts at fresh common00; no previous-run compilation, product or replay credit is selected.";
s.graph_observation=facts.Root_measurement_observation;s.graph_observation_context=facts.custody_receipt;s.actual_probe_execution=facts.measurement_execution;
s.Root_physical_source="161845520a457d3d2fe23f0a879404bce198f811";
s.Root_physical_actual={bytes:151062,sha256:"d23592665ae609eaf78216e35d236331a1a2e941d0827851b95bd46fff21a4d4",git_blob:"9541cd5c656ec3f1207e500ef7ed1951441967b1"};
s.current_consolidation_selection={bytes:129135,sha256:"2891abff43fa98101d265c54e3472799b939babfa6668ce425683e5c8a5006df",git_blob:"161845520a457d3d2fe23f0a879404bce198f811"};
s.semantic_SOURCE=s.current_consolidation_selection;
s.current_strict_source={
 schema:"p196.public-full.current-whole-domain-source-binding.v1",
 Root_selection:facts.Root_measurement_observation,current_source_binding:s.current_consolidation_selection,
 measurement_SOURCE:{bytes:292340,sha256:"f0942f3af17c627943faf43b7f40febed555b76929c1c4d7bb79b9fbbf9fcd61",git_blob:"e3ec8323c8beb59883efc9cef238aba291a644e8"},
 custody_SOURCE:{bytes:292340,sha256:"f0942f3af17c627943faf43b7f40febed555b76929c1c4d7bb79b9fbbf9fcd61",git_blob:"e3ec8323c8beb59883efc9cef238aba291a644e8"},
 whole_measurement_outputs:facts.whole_outputs,source_assessment:facts.source_assessment,
 complete_data_join:facts.complete_data_join,previous_native_input:pin(prior.input),previous_native_driver:pin(prior.driver),
 qualification:"The complete predecessor input and original failures remain historical evidence only. The current source inventory, graph, weights and both plans come from the fresh09ba measurement. No previous-run compiler product, replay ledger or native acceptance is inherited."
};
need(s.graph_binding_complete===true&&s.required_fresh_same_object_replays===7525&&s.required_literal_audits===5&&s.current_native_result===null&&s.whole_execution_time_prediction===null,"All original final gates remain mandatory");
const input=enc(cfg),pairs=[];
function add(path,before,after,spans,kind){need(before!==after,"Current selected change");pairs.push({path,mode:"100644",type:"blob",before:pin(before),after:pin(after),complete_before:before,complete_after:after,span_kind:kind,spans,whole_inverse:true});}
add(".github/public-p196-shared/public_input.json",prior.input,input,[{field:"snapshot",before:old.snapshot,after:cfg.snapshot},{field:"closed_prefix_schedule",before:old.closed_prefix_schedule,after:s}],"Complete JSON field changes; all other decoded fields and rendering are literal.");
function replace(raw,before,after,count,spans,label){
 need(before!==after&&raw.split(before).length-1===count,"Exact occurrence count "+label);
 let cursor=0;
 for(let n=0;n<count;n++){const at=raw.indexOf(before,cursor);spans.push({label,offset_utf16:at,offset_utf8:pin(raw.slice(0,at)).bytes,before,after});raw=raw.slice(0,at)+after+raw.slice(at+before.length);cursor=at+after.length;}
 return raw;
}
let driver=prior.driver;const ds=[],line=driver.match(/^PINS=(\{[^\n]+\})$/m);need(line,"Whole driver pin map");
const pins=JSON.parse(line[1]);need(eq(pins["public_input.json"],pin(prior.input)),"Literal old input pin");pins["public_input.json"]=pin(input);
driver=replace(driver,line[0],"PINS="+JSON.stringify(pins),1,ds,"PINS.public_input.json");
for(const [k,n] of [["expected_common_modules",facts.common_modules],["expected_exclusive_modules",facts.exclusive_modules]])if(old.closed_prefix_schedule[k]!==n)driver=replace(driver,'selected["'+k+'"]=='+old.closed_prefix_schedule[k],'selected["'+k+'"]=='+n,1,ds,k);
add(".github/public-p196-shared/public_full_verify.py",prior.driver,driver,ds,"Sequential literal current-body spans; invert in reverse order.");
const m=JSON.parse(prior.manifest);need(enc(m)===prior.manifest&&eq(m.files["public_input.json"],pin(prior.input))&&eq(m.files["public_full_verify.py"],pin(prior.driver)),"Exact predecessor manifest");
m.files["public_input.json"]=pin(input);m.files["public_full_verify.py"]=pin(driver);const mr=enc(m);
add(".github/public-p196-shared/control_manifest.json",prior.manifest,mr,[{field:"files.public_input.json",before:pin(prior.input),after:pin(input)},{field:"files.public_full_verify.py",before:pin(prior.driver),after:pin(driver)}],"Complete JSON field changes; all other decoded fields and rendering are literal.");
let workflow=prior.workflow;const ws=[];
workflow=replace(workflow,old.snapshot.commit,TARGET.commit,38,ws,"current target checkout/concurrency");
workflow=replace(workflow,pin(prior.driver).sha256,pin(driver).sha256,37,ws,"whole driver SHA256");
workflow=replace(workflow,pin(prior.manifest).sha256,pin(mr).sha256,37,ws,"whole manifest SHA256");
add(".github/workflows/verify-public-p196-shared.yml",prior.workflow,workflow,ws,"Sequential literal current-body spans; invert in reverse order.");
for(const p of pairs){
 if(p.path.endsWith(".py")||p.path.endsWith(".yml")){
  let reverse=p.complete_after;for(const e of [...p.spans].reverse()){need(reverse.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after,"Exact inverse current span");reverse=reverse.slice(0,e.offset_utf16)+e.before+reverse.slice(e.offset_utf16+e.after.length);}
  need(reverse===p.complete_before,"Whole literal inverse");
 }
}
const names37=[...workflow.matchAll(/^  (common\d{2}|tail\d|verify):$/gm)].map(x=>x[1]);
need(names37.length===37&&names37[0]==="common00"&&names37[36]==="verify","All37 original jobs");
return {schema:"p196.public-full.common03-fresh-native-four-M-binding.v1",status:"SOURCE_BOUND_NATIVE_UNRUN",target:TARGET,selected_measured_facts:pin(enc(facts)),pairs,files:pairs.map(p=>({path:p.path,mode:p.mode,type:p.type,identity:p.after})),schedule:{common:facts.common_modules,exclusive:facts.exclusive_modules,modules:7525,batches:36,jobs:37,dependency_edges:660,fresh_official_replays:7525,literal_audits:5,first_job:"common00"},old_product_selection:[],cross_run_restore:false,current_native_result:null,actual_candidate:null,activation:null};
};