"use strict";
// Saved-metadata comparison only. No proof, fixture, controller, or network execution.
const fs=require("fs"),crypto=require("crypto"),{isDeepStrictEqual:eq}=require("util");
const root="/workspace/scratch/5c8c105226cc/";
const owner=root+"calculation/direct196_odd_overflow_5c8c/verification/b_nine_count_stage1/owner_local_preparation/";
const here=root+"calculation/direct196_odd_overflow_5c8c/verification/physical_actual_consumer_admission_inventory/";
const checks=[];
function need(name,ok,detail){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
function pin(b){return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")};}
function read(path,expected){const b=fs.readFileSync(path),p=pin(b);if(expected)for(const k of Object.keys(expected))need("file:"+path+":"+k,p[k]===expected[k],p[k]);return{path,pin:p,value:JSON.parse(b)};}
const a=read(owner+"cached_authorities.json",{bytes:4638903,sha256:"df71badd0e2e6077a9c2574a39e5dfd53018350e77703de25cf8dff44b8552fb",git_blob:"38a4ccc83308ea5b37de979a1474b5097ebd7bac"});
const raw=read(owner+"accepted_raw323_reference.json",{bytes:268695,sha256:"269345daa373df0b879556495cf468167dc09395a69096a64cddea66c60b76a4",git_blob:"0576c243c27f1935ddc944c44dafc28e88c2c19e"});
const partial=read(owner+"partial109_cached_roster.json",{bytes:157428,sha256:"2e3a7a8f6274989efddce4ed209661ad862c9386323fe3928427472ca54e88db",git_blob:"d55e43a1fccb2d3732970818778eacfade436698"});
const registry=read(here+"source_registry.json"),P=partial.value,R=registry.value;
function get(n){const x=Object.entries(a.value.candidate_files).filter(([p])=>p.endsWith("/"+n));need("unique425:"+n,x.length===1,x.length);return JSON.parse(x[0][1]);}
const policy=get("policy.json"),three=get("original_three.json");
const base={...raw.value,...three.accepted331.original_eight_bindings,...P.accepted335.three};
const roster=Object.values(policy.input_modules).flat();
need("raw323",Object.keys(raw.value).length===323,323);
need("base334",Object.keys(base).length===334,334);
need("roster334",roster.length===334&&JSON.stringify([...roster].sort())===JSON.stringify(Object.keys(base).sort()),roster.length);
need("sameRaw323",P.accepted335.raw323.sha256===raw.pin.sha256,P.accepted335.raw323);
need("sameEight",JSON.stringify(P.accepted335.eight)===JSON.stringify(three.accepted331.original_eight_bindings),Object.keys(P.accepted335.eight));
const threeComparisons=[];
need("sameThreeModules",eq(Object.keys(P.accepted335.three).sort(),Object.keys(three.original_global_bindings).sort()),Object.keys(P.accepted335.three));
for(const [module,original]of Object.entries(three.original_global_bindings)){
  const retained=P.accepted335.three[module],target=three.source_targets[module],origin=three.original_contract_origins[module];
  const fields=[["source_sha256","source_sha256"],["object_sha256","object_sha256"],["endpoints","endpoints"],["original_full_type_audit_sha256","full_type_audit_sha256"],["original_receipt_sha256","receipt_sha256"],["original_verification_role","verification_role"],["original_definition_endpoints","definition_endpoints"],["original_mathematical_endpoints","new_endpoints"]];
  for(const [r,o]of fields)need("three:"+module+":"+r,eq(retained[r],original[o]),{retained_field:r,original_field:o});
  for(const k of ["source","object","imports"])need("three:"+module+":"+k,eq(retained[k],target[k]),target[k]);
  need("three:"+module+":wholeOrigin",eq(retained.original_origin,origin),origin);
  for(const k of ["source_commit","run_id","job_id","policy_sha256"])need("three:"+module+":origin:"+k,eq(retained["original_"+k],origin[k]),origin[k]);
  need("three:"+module+":retainedNoRepeat",retained.new_compilation===false&&retained.new_replay===false&&retained.original_definition_theorem_credit===0&&original.status==="ISOLATED_ACCEPTANCE",{new_compilation:retained.new_compilation,new_replay:retained.new_replay,original_status:original.status});
  threeComparisons.push({module,field_mapping:fields,source_object_imports_match:true,whole_origin_matches:true,original_status:original.status,retained_no_repeat:true});
}
const ready={...base,...P.accepted335.I,...P.accepted338.original_j_three_bindings};
need("ready338",Object.keys(ready).length===338&&P.accepted338.total===338,338);
need("pendingNotReady",!ready[P.partial.module]&&P.partial.staged339.ready_membership_for_pending_module===false,P.partial.module);
need("files339",P.partial.staged339.total_object_files_if_installed===339,P.partial.staged339);
need("passedThreeActions",P.partial.successful_actions.length===3&&P.partial.successful_actions.every(x=>x.status==="passed"&&x.exit_code===0),P.partial.successful_actions.map(x=>x.name));
need("failedFullAudit",P.partial.failed_full_type_audit.status==="failed"&&P.partial.failed_full_type_audit.exit_code!==0,P.partial.failed_full_type_audit.log_sha256);
const selected=Object.fromEntries(P.selected.map(x=>[x.module,x]));
const local=Object.fromEntries([...R.old_unadmitted_source_modules,...R.new_physical_and_actual_modules].map(x=>[x.module,x]));
const delegated=R.delegated_boundary,visiting=new Set(),seen=new Set(),order=[],missing=[],accepted={};
function imports(m){return base[m]?.imports||selected[m]?.imports||ready[m]?.imports||local[m]?.literal_imports||(m===delegated.module?[]:null);}
function walk(m){if(m==="Std"||seen.has(m))return;need("acyclic:"+m,!visiting.has(m),m);visiting.add(m);const ds=imports(m);if(!ds)missing.push(m);else{if(base[m])accepted[m]=base[m];else for(const d of ds)walk(d);}visiting.delete(m);seen.add(m);order.push(m);}
R.root_modules.forEach(walk);
const fseen=new Set();
function fw(m){if(fseen.has(m)||base[m]||(ready[m]&&!selected[m]))return;fseen.add(m);for(const d of selected[m]?.imports||[])fw(d);}
fw(R.forced_word.module);
const closure=P.selected.filter(x=>fseen.has(x.module));
need("forcedPin",R.forced_word.source.sha256===selected[R.forced_word.module].source.sha256&&R.forced_word.source.git_blob===selected[R.forced_word.module].source.git_blob,R.forced_word.source);
need("forcedClosure20",closure.length===20,closure.map(x=>x.module));
for(const x of Object.values(local))need("not334:"+x.module,!base[x.module],x.source.sha256);
function classify(m){return base[m]?"ORIGINAL334_ACCEPTED_INPUT":ready[m]?"ADDITIONAL_PARTIAL338_READY_INPUT":m===P.partial.module?"PENDING_THREE_ACTIONS_FAILED_FULL_AUDIT":m===delegated.module?"DELEGATED_ODD_COUNT_INVENTORY_PENDING":selected[m]?"J_TARGET_NOT_ACCEPTED":local[m]?.native_history_status?"OLD_SOURCE_HISTORY_UNESTABLISHED_NOT_ADMITTED":local[m]?"NEW_SOURCE_ONLY_UNCOMPILED":"MISSING_METADATA";}
function bindingSummary(b){
 if(!b)return undefined;
 return {source_sha256:b.source_sha256,object_sha256:b.object_sha256,source:b.source,object:b.object,imports:b.imports,endpoints:b.endpoints,
 full_type_audit_sha256:b.full_type_audit_sha256||b.original_full_type_audit_sha256,original_source_commit:b.original_source_commit,
 original_run_id:b.original_run_id,original_job_id:b.original_job_id,acceptance_source:b.acceptance_source,
 complete_binding_json_sha256:crypto.createHash("sha256").update(JSON.stringify(b)).digest("hex")};
}
const rows=order.map(module=>({module,classification:classify(module),in425original334:!!base[module],inPartialReady338:!!ready[module],imports:imports(module),
 accepted_binding:bindingSummary(base[module]||ready[module]),selected_binding_pointer:selected[module]?{authority_file:partial.path,json_record:"selected[module="+module+"]"}:undefined,
 local_binding_pointer:local[module]?{authority_file:registry.path,json_record:(local[module].native_history_status?"old_unadmitted_source_modules":"new_physical_and_actual_modules")+"[module="+module+"]"}:undefined,
 delegated_boundary:module===delegated.module?delegated:undefined}));
const acceptedSummary=Object.fromEntries(Object.entries(accepted).map(([module,b])=>[module,{source_sha256:b.source_sha256,object_sha256:b.object_sha256,imports:b.imports,
 complete_binding_json_sha256:crypto.createHash("sha256").update(JSON.stringify(b)).digest("hex")} ]));
console.log(JSON.stringify({schema:"p196.physical-actual.saved-dependency-comparison.v1",status:"INVENTORY_ONLY_NO_NEW_ADMISSION",inputs:[a,raw,partial,registry].map(({path,pin})=>({path,...pin})),baseline:{candidate:"4258494ca8330f3c5b04907f06633350044b1f22",original334:334,input_group_counts:Object.fromEntries(Object.entries(policy.input_modules).map(([k,v])=>[k,v.length])),original_three_schema_comparison:threeComparisons,retained_b_finite6:policy.retained_b_finite6},partial_context:{custody_commit:P.custody_commit,custody_peer:P.custody_peer,ready:338,files_with_pending:339,pending:P.partial,planned_audit_only_correction:P.planned_audit_only_correction,planned_audit_only_repair_locator:{commit:"813fd3ad57b5d8a9af6e2876a6977fcdaf6ff966",path:"calculation/direct196_odd_overflow_5c8c/verification/b_odd_gap_eleven_resume_three/physical_gap_audit_repair/BFivePhysicalGap.full6.audit.lean.txt",bytes:2400,sha256:"684a58bea1f3334381ff41ddab9865da823ee9a5b85fe5708ceb413f096547f3",git_blob:"41b8876278be130857d4d765a922ceb8fb304ae5",peer:"ce5b347433b1a2d1dbaa89a975d09bf3c1cc77c6",native_status:"UNEXECUTED",authority:"Exact cached descriptor.future_use.corrected_audit locator supplied by native owner; no new read or execution."},future_fixed_accounting:P.future_fixed_accounting},dependency_order:rows,accepted_original334_closure:acceptedSummary,forced_refinement_closure:closure,forced_summary:{modules:closure.length,full_type_assertions:closure.reduce((n,x)=>n+x.audit.full_type_assertions,0),ready:closure.filter(x=>ready[x.module]).length,partial_not_ready:closure.filter(x=>x.module===P.partial.module).length,unaccepted:closure.filter(x=>!ready[x.module]&&x.module!==P.partial.module).length},source_peer_references:P.source_peer_references,selection_inventory:P.selection_inventory,missing_metadata_modules:missing,reviewer_assumption_correction:{initial_inspection:"Whole JSON equality of original-three acceptance records and retained import records was initially assumed.",resolution:"These are different schemas. Each source/object/endpoint/audit/receipt identity, all source/object/import locations, the complete original-origin object, and retained no-replay flags are now compared explicitly. No controller or custody defect was found.",candidate_change:false},delegated_boundary:delegated,checks,summary:{passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},limits:["The exact accepted original334 roster is the traversal boundary; its accepted internal proofs are not rescheduled or re-reviewed.","No complete current body readback of missing refinement sources is claimed.","Old-provider historical native status remains unestablished.","No accepted proof is scheduled for repetition.","Planned PhysicalGap audit correction is unexecuted.","The separate odd-count provider inventory is not duplicated."]}));
