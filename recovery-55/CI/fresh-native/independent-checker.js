return function(H,INPUTraw){
"use strict";
const I=JSON.parse(INPUTraw),checks=[];
function need(ok,label){if(!ok)throw Error(label);checks.push(label);}
function same(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));if(typeof a!=="object")return false;const x=Object.keys(a).sort(),y=Object.keys(b).sort();return same(x,y)&&x.every(k=>same(a[k],b[k]));}
function enc(v){return JSON.stringify(v,null,2)+"\n";}
const R={};for(const [role,r]of Object.entries(I.roles)){need(same(H.pin(r.complete_utf8),r.identity),"Whole role "+role);R[role]=r.complete_utf8;}
const P=JSON.parse(R["native-pairs"]),F=JSON.parse(R["native-facts"]),O=JSON.parse(R["native-observation"]),D=JSON.parse(R["native-data-join"]);
need(H.pin(R["native-pairs"]).git_blob==="ef46cfc4f3621f4de987a2c5fe39b69cbf300cdf","Exact four-pair selector");
need(H.pin(R["native-facts"]).git_blob==="1679b80d7e1c4d8c9a8e79f305a417a9c1a54bfb","Exact current facts");
need(H.pin(R["native-renderer"]).git_blob==="5e159f61ba7babc034f026244e743592aa9d27ca","Literal selected renderer");
need(H.pin(R["native-observation"]).git_blob==="18e28cdfae02199f3687149c4b3e7715255d4990"&&H.pin(R["native-data-join"]).git_blob==="bd82182ff1e5a3bc4ea53c0be41adc40837648d7","Exact retained measurement/data authorities");
need(P.pairs.length===4&&same(P.target,F.target)&&same(F.target,O.target)&&same(F.target,D.target),"Current repaired target joins");
need(F.target.commit==="09ba20ed4e311a3aff58ee99c63c56d46b18230f"&&F.target.tree==="4786488432d04cc2d9b09577772a367b4ee2fea9"&&F.target.lean_tree==="5fa6e4f639ddea7b55ff360eb034c0b1af605d3f","Exact source snapshot");
need(O.run===53100477551&&O.measure_job===164432145586&&O.custody_job===164432297500&&D.provider.GITHUB_RUN_ID===String(O.run),"Whole observation run and jobs");
need(O.status==="PASS_COMPLETE_SOURCE_MEASUREMENT_AND_CUSTODY_BOUND_NATIVE_UNSELECTED"&&O.native_acceptance===false&&O.source_only===true&&D.status==="PASS_COMPLETE_CURRENT_SOURCE_DATA_JOIN_ONLY","Prior measurement is not native acceptance");
for(const key of ["counts","common_modules","exclusive_modules","common_batches","total_batches","graph_sha256","whole_outputs"])need(same(F[key],O[key]),"Facts retain exact observed "+key);
need(same(F.whole_outputs,D.whole_outputs)&&same(F.counts,D.counts)&&same(F.graph_sha256,D.graph_sha256),"Facts retain exact source-data joins");
need(F.common_modules===6605&&F.exclusive_modules===920&&F.common_modules+F.exclusive_modules===7525&&D.schedule.scheduled_compilation_memberships===7525&&D.schedule.duplicated_compilation_memberships===0,"Current complete disjoint population");
need(D.schedule.common_target_counts.reduce((n,v)=>n+v,0)===6605&&D.schedule.tail_target_counts.reduce((n,v)=>n+v,0)===920,"Measured finite partition totals");
need(D.checks===51847&&D.actual_owned_cases.source===65&&D.actual_owned_cases.custody===12&&D.actual_owned_cases.native_calls===0,"Retained actual source cases and bounded reuse");
const expectedPaths=[".github/public-p196-shared/public_input.json",".github/public-p196-shared/public_full_verify.py",".github/public-p196-shared/control_manifest.json",".github/workflows/verify-public-p196-shared.yml"];
for(let i=0;i<4;i++){const p=P.pairs[i];need(p.path===expectedPaths[i]&&p.mode==="100644"&&p.type==="blob","Exact changed path "+i);need(same(H.pin(p.complete_before),p.before)&&same(H.pin(p.complete_after),p.after),"Whole source pair "+i);}
const [ip,dp,mp,wp]=P.pairs,old=JSON.parse(ip.complete_before),current=JSON.parse(ip.complete_after),oldManifest=JSON.parse(mp.complete_before),manifest=JSON.parse(mp.complete_after);
need(enc(old)===ip.complete_before&&enc(current)===ip.complete_after&&enc(oldManifest)===mp.complete_before&&enc(manifest)===mp.complete_after,"Complete exact JSON serializations");
need(same(Object.keys(old),Object.keys(current)),"Input field domain literal");
for(const k of Object.keys(old))if(!["snapshot","closed_prefix_schedule"].includes(k))need(same(old[k],current[k]),"Literal input field "+k);
need(same(current.snapshot,F.target),"Input exact current target");
need(current.toolchain==="leanprover/lean4:v4.19.0"&&current.lean_commit==="6caaee842e9495688c1567e78c0e68dbb96942aa"&&current.checker.commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f","Official compiler/checker versions literal");
need(current.audits.length===5&&same(current.audits,old.audits)&&same(current.resource_policy,old.resource_policy)&&same(current.native_files,old.native_files),"All five audit interfaces/runtime input/resource pins literal");
const restoredInput=JSON.parse(ip.complete_after);restoredInput.snapshot=old.snapshot;restoredInput.closed_prefix_schedule=old.closed_prefix_schedule;
need(enc(restoredInput)===ip.complete_before,"Complete input inverse");
const schedule=current.closed_prefix_schedule;
need(schedule.common_batches===32&&schedule.total_batches===36&&schedule.expected_common_modules===6605&&schedule.expected_exclusive_modules===920,"Exact measured schedule selectors");
need(same(schedule.literal_four_plan,F.whole_outputs["current-four-plan.json"])&&same(schedule.literal_shared_plan,F.whole_outputs["current-shared-plan.json"])&&same(schedule.measured_graph,F.whole_outputs["current-graph-and-weights.json"]),"Complete measured plan identities");
need(same(schedule.graph_observation,F.Root_measurement_observation)&&same(schedule.graph_observation_context,F.custody_receipt)&&same(schedule.actual_probe_execution,F.measurement_execution),"Measurement and custody receipts bind current input");
need(same(schedule.current_strict_source.whole_measurement_outputs,F.whole_outputs)&&same(schedule.current_strict_source.complete_data_join,F.complete_data_join),"All seven output selectors and exact data result");
need(schedule.current_native_result===null&&schedule.required_fresh_same_object_replays===7525&&schedule.required_literal_audits===5&&P.old_product_selection.length===0&&P.cross_run_restore===false&&P.current_native_result===null&&P.activation===null,"No old product/replay/result/activation promotion");
need(same(schedule.baseline_history,old.closed_prefix_schedule.baseline_history),"Historical predecessor remains literal history");
const beforePins=JSON.parse(dp.complete_before.match(/^PINS=(\{[^\n]+\})$/m)[1]),afterPins=JSON.parse(dp.complete_after.match(/^PINS=(\{[^\n]+\})$/m)[1]);
need(same(Object.keys(beforePins),Object.keys(afterPins))&&same(afterPins["public_input.json"],ip.after),"Driver pin domain and new input");
for(const k of Object.keys(beforePins))if(k!=="public_input.json")need(same(beforePins[k],afterPins[k]),"Literal driver dependency/fixture "+k);
need(dp.spans.length===3&&dp.spans[1].before==='selected["expected_common_modules"]==6744'&&dp.spans[1].after==='selected["expected_common_modules"]==6605'&&dp.spans[2].before==='selected["expected_exclusive_modules"]==781'&&dp.spans[2].after==='selected["expected_exclusive_modules"]==920',"Only pin map and two population literals");
function literalPair(p){
 let forward=p.complete_before;
 for(const s of p.spans){need(forward.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before,"Selected forward preimage "+p.path);need(H.utf8(forward.slice(0,s.offset_utf16)).length===s.offset_utf8,"Exact forward byte offset "+p.path);forward=forward.slice(0,s.offset_utf16)+s.after+forward.slice(s.offset_utf16+s.before.length);}
 need(forward===p.complete_after,"Whole literal forward "+p.path);
 let reverse=p.complete_after;
 for(const s of p.spans.slice().reverse()){need(reverse.slice(s.offset_utf16,s.offset_utf16+s.after.length)===s.after,"Selected inverse preimage "+p.path);reverse=reverse.slice(0,s.offset_utf16)+s.before+reverse.slice(s.offset_utf16+s.after.length);}
 need(reverse===p.complete_before,"Whole literal inverse "+p.path);
}
literalPair(dp);literalPair(wp);
need(same(Object.keys(oldManifest.files),Object.keys(manifest.files)),"Manifest file domain literal");
for(const k of Object.keys(manifest.files)){
 const expected=k==="public_input.json"?ip.after:k==="public_full_verify.py"?dp.after:oldManifest.files[k];
 need(same(manifest.files[k],expected),"Complete manifest role "+k);
}
const restoredManifest=JSON.parse(mp.complete_after);restoredManifest.files["public_input.json"]=ip.before;restoredManifest.files["public_full_verify.py"]=dp.before;
need(enc(restoredManifest)===mp.complete_before,"Complete control manifest inverse");
const jobNames=s=>[...s.matchAll(/^  (common\d{2}|tail\d|verify):$/gm)].map(m=>m[1]);
const needs=s=>[...s.matchAll(/^    needs: \[([^\]]+)\]$/gm)].map(m=>m[1].split(",").map(x=>x.trim()));
need(same(jobNames(wp.complete_before),jobNames(wp.complete_after))&&jobNames(wp.complete_after).length===37&&jobNames(wp.complete_after)[0]==="common00","All 37 jobs and fresh start literal");
need(same(needs(wp.complete_before),needs(wp.complete_after))&&needs(wp.complete_after).reduce((n,v)=>n+v.length,0)===660,"All 660 dependency edges literal");
need(wp.spans.length===112,"Exactly 112 workflow identity substitutions");
const groups={};for(const s of wp.spans){groups[s.label]=(groups[s.label]||0)+1;
 if(s.label==="current target checkout/concurrency")need(s.before===old.snapshot.commit&&s.after===current.snapshot.commit,"Exact checkout/concurrency target substitution");
 else if(s.label==="whole driver SHA256")need(s.before===dp.before.sha256&&s.after===dp.after.sha256,"Exact workflow driver identity");
 else if(s.label==="whole manifest SHA256")need(s.before===mp.before.sha256&&s.after===mp.after.sha256,"Exact workflow manifest identity");
 else throw Error("Unexpected workflow change");
}
need(same(groups,{"current target checkout/concurrency":38,"whole driver SHA256":37,"whole manifest SHA256":37}),"Exact workflow substitution domains");
const made=new Function(R["native-renderer"])()(H,{input:ip.complete_before,driver:dp.complete_before,manifest:mp.complete_before,workflow:wp.complete_before},F);
need(enc(made)===R["native-pairs"],"Complete literal renderer reproduces submitted four pairs");
return{schema:"p196.independent.native09ba-four-M.result.v1",status:"PASS_BOUNDED_SOURCE_CORRESPONDENCE_ONLY",input:H.pin(INPUTraw),checks:checks.length,source_pairs:H.pin(R["native-pairs"]),facts:H.pin(R["native-facts"]),renderer:H.pin(R["native-renderer"]),target:P.target,change_scope:{M:4,driver_spans:3,workflow_spans:112,input_fields:2,manifest_roles:2},jobs:37,edges:660,common:6605,exclusive:920,required_fresh_compilations:7525,required_fresh_same_object_replays:7525,required_literal_audits:5,retained_measurement:{observation:H.pin(R["native-observation"]),whole_data_result:H.pin(R["native-data-join"]),own_data_replay:false},independent_findings:[],qualifications:["The bounded read authenticates and joins the retained complete Root measurement observation and author data result; it does not repeat the 51,847-condition whole-output replay.","Existing 65 fixture selectors, native runtime algorithms, same-run restore/emission functions and final acceptance predicates remain literal by whole before/after correspondence; this is not a new independent full audit of unchanged source.","The current_strict_source Root_selection value names the exact Root measurement observation. This review supplies no production activation authority.","No Python or Lean execution, actual current CI-tree approval, original endpoint acquisition, old-product admission or current native result is claimed."],checks_log:checks};
};