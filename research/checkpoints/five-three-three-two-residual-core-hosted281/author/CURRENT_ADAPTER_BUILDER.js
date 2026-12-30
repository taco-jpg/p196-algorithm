
const H=new Function(load("dPair_H"))();
const clone=x=>JSON.parse(JSON.stringify(x));
const repo="taco-jpg/p196-algorithm";
const get=n=>load("cap_native281_baseline_"+n);
const S=load("cap_native281_published_source"),A=load("cap_native281_published_audit"),P=load("cap_native281_published_source_peer");
const addon=load("cap_native281_addon278"),admission=load("cap_native281_admission278");
const module="OneEightLow111FiveThreeThreeTwoResidualCore";
const provider="OneEightLow111FiveThreeThreeUpperTwelveContinuationCore";
const ns="P196.Research.OneEightLow111FiveThreeThreeTwoResidual";
const theorem="same_selected_five_three_three_two_residual";
const auditNs=ns+"LiteralAudit",auditTheorem="literal_"+theorem;
const packet="research/checkpoints/five-three-three-two-residual-core-hosted281";
const workflowPath=".github/workflows/p196-five-three-three-two-residual-core.yml";
const sourceRoot="research/checkpoints/five-three-three-two-residual-reviewed-source281";
const sourcePublication="d03866aa7965706a0227b063e24b28df2992a44b";
function rawRecord(raw,doc){return {raw,pin:H.fingerprint(raw),...(doc?{doc}:{}),created:false,whole_read:false};}
function jsonRecord(doc){return rawRecord(JSON.stringify(doc,null,2)+"\n",doc);}
function python(x){
 if(x===null)return"None";if(x===true)return"True";if(x===false)return"False";
 if(Array.isArray(x))return"["+x.map(python).join(",")+"]";
 if(typeof x==="object")return"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+":"+python(v)).join(",")+"}";
 return JSON.stringify(x);
}
function pyToJson(s){
 let out="",i=0;
 while(i<s.length){
  if(s[i]==='"'){let start=i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}out+=s.slice(start,i);continue;}
  if(/[A-Za-z_]/.test(s[i])){let start=i++;while(i<s.length&&/[A-Za-z0-9_]/.test(s[i]))i++;let token=s.slice(start,i);out+=({True:"true",False:"false",None:"null"}[token]??token);continue;}
  out+=s[i++];
 }
 return JSON.parse(out);
}
function edits(raw,groups){
 let out=raw;
 for(const g of groups){
  let count=out.split(g.before).length-1;if(count!==g.occurrences)throw Error("forward count "+g.id+" "+count);
  out=out.split(g.before).join(g.after);
 }
 let inverse=out;
 for(const g of [...groups].reverse()){
  let count=inverse.split(g.after).length-1;if(count!==g.occurrences)throw Error("inverse count "+g.id+" "+count);
  inverse=inverse.split(g.after).join(g.before);
 }
 if(inverse!==raw)throw Error("whole inverse mismatch");
 return out;
}
const baselineAuthority={
 status:"ACTUALLY_ADMITTED278REPAIR01_THREE_GATES",
 head:"16c75678047b8c746fb933084913256c07fa1b94",run:52775526698,job:163350974094,attempt:1,
 publication:"fdd481d02e9a096a251430a95e12a1422c76e0e9",
 admission:admission.pin,
 admission_origin:{commit:"fdd481d02e9a096a251430a95e12a1422c76e0e9",path:"research/checkpoints/five-three-three-upper-twelve-continuation-native278repair01-admitted/ROOT_COMPONENT_ADMISSION.json"},
 runner:get("runner").pin,workflow:get("workflow").pin,template:get("template").pin,
 manifest:get("manifest").pin,identities:get("identities").pin,
 genuine_control_review:get("genuine_review").pin,
 genuine_control_comparisons:42,genuine_control_assessments:12,
 whole_runner_charge_seconds:admission.doc.native.whole_runner_charge_seconds,
 public_receipt:clone(admission.doc.public_receipt),
 actual_three_gates:clone(admission.doc.native.three_stages),
 provider_compile:0,provider_replay:0,
 original_baseline_suites_repeated:false,
 native_intake_repeated_by_author:false
};
if(get("manifest").doc.objects.some(x=>x.module===provider)||get("identities").doc.objects.some(x=>x.module===provider))throw Error("donor already present");
const identities=clone(get("identities").doc);
identities.objects.push(clone(addon.doc.identity));
identities.original60_custody=clone(get("identities").pin);
identities.original60_records_unchanged=true;
identities.qualification="All60 original historical identity rows retained exactly; sole appended Core278repair01 identity is bound to its actual admission and complete public receipt. Null colocated-existence fields are preserved. No current provider execution or new mathematical credit.";
const I=jsonRecord(identities);
const manifest=clone(get("manifest").doc);
manifest.physical_custody_sha256=I.pin.sha256;
manifest.target_order=[module];
manifest.accepted_imports={...manifest.accepted_imports,...clone(addon.doc.accepted_imports)};
manifest.objects.push(clone(addon.doc.carrier));
manifest.activation_enabled=false;
manifest.provenance={
 prior_complete56_manifest:get("manifest").pin,original56_carrier_rows_unchanged:true,
 prior_complete60_identities:get("identities").pin,original60_identity_rows_unchanged:true,
 exact_actual278_addon:addon.pin,
 actual_addon_origin:{commit:"82590178907194689652b7b117f407669d29bf88",path:"research/checkpoints/five-three-three-upper-twelve-continuation-native278repair01-admitted/PROVIDER_ADDON.json"},
 actual_admission:admission.pin,actual_admission_publication:baselineAuthority.publication,
 provider_compile:0,provider_replay:0,new_provider_mathematical_credit:0
};
manifest.qualification="Sole281 target, original22/full22 and2+2 queries. Retain every original56 accepted carrier record and60 historical identity rows; append only actually admitted Core278repair01. Its exact two imports reach the full original56 union. The new target appears only in target_order/TARGETS, never accepted_imports. Restore accepted bytes only; no provider compilation or replay.";
manifest.current_execution_baseline=baselineAuthority;
manifest.current_closure_origins={
 baseline_manifest:get("manifest").pin,baseline_identities:get("identities").pin,addon:addon.pin,
 actual_admission:admission.pin,actual_public_receipt:clone(addon.doc.identity.actual_receipt),
 provider_count:57,historical_identity_count:61,encoded_part_count:234,decoded_bytes:124832528
};
const M=jsonRecord(manifest);
const oldTargetLine=get("runner").raw.split("\n").find(x=>x.startsWith("TARGETS = "));
const oldTargets=pyToJson(oldTargetLine.slice("TARGETS = ".length));
const target={
 module,
 source_pin:[S.pin.bytes,S.pin.sha256],source_git_sha1:S.pin.git_blob_sha1,
 source_imports:[provider],
 source_commands:["#check "+theorem,"#print axioms "+theorem],
 source_queries:[["check",ns+"."+theorem],["axioms",ns+"."+theorem]],
 audit_pin:[A.pin.bytes,A.pin.sha256],audit_git_sha1:A.pin.git_blob_sha1,
 audit_imports:[module],
 audit_commands:["#check "+auditTheorem,"#print axioms "+auditTheorem],
 audit_queries:[["check",auditNs+"."+auditTheorem],["axioms",auditNs+"."+auditTheorem]],
 literal_declarations:1,
 source_review_blob:P.pin.git_blob_sha1,source_review_publication:sourcePublication,
 source_review_path:P.origin.path,source_review_origin:clone(P.origin),
 source_review_scope:"Genuine current Cap950 source review175 comparisons,541 independently evaluated scalar cells with48 applicable,20 assessments. Original22/full22, whole278 and SAME finish preserved. One preactivation redundant-simpa correction retained with its exact inverse; no native281 failure. Source and old proof suites are not rerun by this adapter.",
 source_origin_publication:sourcePublication,source_origin_root:sourceRoot,
 source_origin:clone(S.origin),audit_origin:clone(A.origin),
 source_status:"GENUINE_CURRENT_SOURCE_REVIEW_PASSED_NATIVE_REQUIRED"
};
const oldSelected=JSON.parse(get("runner").raw.split("\n").find(x=>x.startsWith("SELECTED_PROVIDERS = ")).slice("SELECTED_PROVIDERS = ".length));
const selected=[...oldSelected,provider];
const rg=[
 {id:"CURRENT_TARGET",before:oldTargetLine,after:"TARGETS = "+python([target]),occurrences:1},
 {id:"SCOPE_DESCRIPTION",before:'"""Disabled sole278;56 exact admitted providers; original22/full22 source. Fresh independent Root control review and activation required."""',after:'"""Disabled sole281;57 exact admitted providers; original22/full22 source. Fresh independent Root control review and activation required."""',occurrences:1},
 {id:"PACKET_PATH",before:'PACKET = "research/checkpoints/five-three-three-upper-twelve-continuation-core-hosted278"',after:'PACKET = "'+packet+'"',occurrences:1},
 {id:"CUSTODY_TUPLE",before:'PHYSICAL_CUSTODY = (70540, "bbcd326dd6d073a7a6ceff37a9e962be74d836c9b2ec35e842ac1cb3e14fbc7c")',after:'PHYSICAL_CUSTODY = ('+I.pin.bytes+', "'+I.pin.sha256+'")',occurrences:1},
 {id:"CUSTODY_GIT",before:'PHYSICAL_CUSTODY_GIT = "42db26e4e97de1f07e7ee4303a604f244bd3646f"',after:'PHYSICAL_CUSTODY_GIT = "'+I.pin.git_blob_sha1+'"',occurrences:1},
 {id:"SELECTED_PROVIDERS",before:"SELECTED_PROVIDERS = "+JSON.stringify(oldSelected),after:"SELECTED_PROVIDERS = "+JSON.stringify(selected),occurrences:1},
 {id:"HISTORICAL_IDENTITY_COUNT",before:'len(recorded) == 60 and len({row["module"] for row in recorded}) == 60',after:'len(recorded) == 61 and len({row["module"] for row in recorded}) == 61',occurrences:1},
 {id:"SELECTED_COUNT",before:'len(SELECTED_PROVIDERS) == 56 and len(set(SELECTED_PROVIDERS)) == 56',after:'len(SELECTED_PROVIDERS) == 57 and len(set(SELECTED_PROVIDERS)) == 57',occurrences:1},
 {id:"CARRIER_COUNT",before:'len(carriers) == 56 and len({row["module"] for row in carriers}) == 56',after:'len(carriers) == 57 and len({row["module"] for row in carriers}) == 57',occurrences:1},
 {id:"RESULT_SCHEMA",before:"p196-five-three-three-upper-twelve-continuation-native278core-result-v1",after:"p196-five-three-three-two-residual-native281core-result-v1",occurrences:1},
 {id:"RESTORED_COUNT",before:"len(self.provider_paths) == 56",after:"len(self.provider_paths) == 57",occurrences:1},
 {id:"FINAL_PROVIDER_COUNT",before:'len(self.report["restored_accepted_objects"]) == 56',after:'len(self.report["restored_accepted_objects"]) == 57',occurrences:1},
 {id:"SUCCESS_LABEL",before:"PASS_FIVE_THREE_THREE_UPPER_TWELVE_CONTINUATION_CORE",after:"PASS_FIVE_THREE_THREE_TWO_RESIDUAL_CORE",occurrences:1},
 {id:"ACTIVATION_STATUS",before:"ROOT_APPROVED_FIVE_THREE_THREE_UPPER_TWELVE_CONTINUATION_CORE_ACCEPTED_OBJECTS_ONLY",after:"ROOT_APPROVED_FIVE_THREE_THREE_TWO_RESIDUAL_CORE_ACCEPTED_OBJECTS_ONLY",occurrences:1},
 {id:"PROVIDER_RESTORATION_COUNT",before:'"accepted_modules": 56',after:'"accepted_modules": 57',occurrences:1},
 {id:"PHYSICAL_IDENTITY_FILENAME",before:"ACCEPTED_OBJECT_IDENTITIES_60.json",after:"ACCEPTED_OBJECT_IDENTITIES_61.json",occurrences:1},
 {id:"CUSTODY_DESCRIPTION",before:"Pinned original59 identities plus actual admitted273repair01 custody",after:"Pinned original60 identities plus actual admitted278repair01 custody",occurrences:1}
];
const runner=rawRecord(edits(get("runner").raw,rg));
const wg=[
 {id:"WORKFLOW_TITLE",before:"name: P196 five three three upper twelve continuation core with56 admitted providers",after:"name: P196 five three three two residual core with57 admitted providers",occurrences:1},
 {id:"ISOLATED_SCOPE_PATHS",before:"five-three-three-upper-twelve-continuation",after:"five-three-three-two-residual",occurrences:7},
 {id:"PACKET_NUMBER",before:"core-hosted278",after:"core-hosted281",occurrences:2},
 {id:"STEP_DESCRIPTION",before:"the five three three upper twelve continuation core",after:"the five three three two residual core",occurrences:1},
 {id:"DERIVED_RUNNER_HASHES",before:get("runner").pin.sha256,after:runner.pin.sha256,occurrences:2},
 {id:"PHYSICAL_IDENTITY_FILENAME",before:"ACCEPTED_OBJECT_IDENTITIES_60.json",after:"ACCEPTED_OBJECT_IDENTITIES_61.json",occurrences:2},
 {id:"CUSTODY_TUPLE",before:'len(custody)==70540 and hashlib.sha256(custody).hexdigest()=="bbcd326dd6d073a7a6ceff37a9e962be74d836c9b2ec35e842ac1cb3e14fbc7c"',after:'len(custody)=='+I.pin.bytes+' and hashlib.sha256(custody).hexdigest()=="'+I.pin.sha256+'"',occurrences:1}
];
const workflow=rawRecord(edits(get("workflow").raw,wg));
const T=clone(get("template").doc);
const preserveKeys=["enabled","status","scope_id","activation_id","expected_branch","approved_preparation_commit","approved_runner_sha256","approved_workflow_sha256","target_order","maximum_new_targets","physical_custody_sha256","standard_pins_sha256","closed_manifest_pin","current_control_review_pin","approved_task_id","task","limits","runner_budget_seconds","provider_restoration","deduplication","prior_accounting","required_actual_actor","required_current_control_review"];
for(const k of Object.keys(T))if(!preserveKeys.includes(k))delete T[k];
Object.assign(T,{
 enabled:false,status:"DISABLED_CURRENT_ROOT_CONTROL_REVIEW_REQUIRED",scope_id:"281core",activation_id:null,
 expected_branch:"main",approved_preparation_commit:null,approved_runner_sha256:runner.pin.sha256,
 approved_workflow_sha256:workflow.pin.sha256,target_order:[module],maximum_new_targets:1,
 physical_custody_sha256:I.pin.sha256,closed_manifest_pin:[M.pin.bytes,M.pin.sha256],
 current_control_review_pin:null,approved_task_id:null,task:null,deduplication:null,
 required_actual_actor:null,required_current_control_review:null,
 required_selected_providers:57,available_selected_providers:57,
 required_historical_identities:61,available_historical_identities:61,final_encoded_parts:234,final_decoded_bytes:124832528,
 current_source_authority:{source:S.pin,audit:A.pin,source_peer:P.pin,source_origin:S.origin,audit_origin:A.origin,peer_origin:P.origin,source_review_comparisons:175,source_review_new_scalar_cells:541,source_review_applicable_scalar_cells:48,source_review_assessments:20,old_suite_repeated:false},
 current_source_peer:P.pin,
 required_activation_status:"ROOT_APPROVED_FIVE_THREE_THREE_TWO_RESIDUAL_CORE_ACCEPTED_OBJECTS_ONLY",
 operative_peer_alias:packet+"/CURRENT_CONTROL_REVIEW.json",
 expected_current_control_reviewer:"Root797, independent of current adapter author Cap950. Cap950 previously reviewed source281; that source authority is reused without rerun.",
 qualification:"Disabled sole281 from actually admitted278repair01. Exactly57 accepted providers/61 identities/234 ordered parts/124832528 decoded bytes, with all original56 carriers/60 identity rows unchanged and only actual Core278repair01 appended. Source281 remains never-entered and source-only until a fresh strict compile, default same-object replay and full22 literal audit all pass. Fresh Root current review, task, activation and operative ledger remain null.",
 current_executed_baseline:baselineAuthority,
 current_scope_qualification:{source_module:module,source_inputs:[22],source_queries:2,full_literal_queries:2,audit_native_alias:"source/"+module+"Audit.lean.txt",audit_namespace:auditNs,selected_direct_providers:[provider],whole_parent278:true,same_original_finish:true,current_revision:"281core",baseline_object_is_selected_actual_provider:true,provider_payload_actions_by_author:0},
 zero_admission_export_provenance:clone(get("template").doc.zero_admission_export_provenance),
 latest_root_accounting_observation:{known_lower_bound_seconds:null,exact_total_seconds:null,operative_ledger:false,old70705_status:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",status:"ROOT_WILL_BIND_FRESH_CURRENT_LEDGER"},
 current_closure_origins:clone(manifest.current_closure_origins),
 required_source_publication_binding:{source_origin:S.origin,audit_origin:A.origin,genuine_peer_origin:P.origin,genuine_peer_required_installation_alias:packet+"/CURRENT_SOURCE_REVIEW.json"},
 required_actual_parent278_admission:{status:"ACTUALLY_ADMITTED_REPAIR01",publication:baselineAuthority.publication,admission:admission.pin,addon:addon.pin,addon_origin:manifest.provenance.actual_addon_origin,public_receipt:clone(addon.doc.identity.actual_receipt),object:clone(addon.doc.carrier.expected_object),native:{head:baselineAuthority.head,run:baselineAuthority.run,job:baselineAuthority.job,attempt:1},whole_runner_charge_seconds:baselineAuthority.whole_runner_charge_seconds,accounting_status:"ALREADY_ROOT_CLOSED_ONCE_NO_NEW_CHARGE_HERE"},
 parent_source_compatibility:{original_source_review_retained:P.pin,actual_parent_source:get("template").doc.current_source_authority.source,actual_parent_full_audit:get("template").doc.current_source_authority.audit,actual_parent_repair_peer:get("template").doc.current_source_authority.source_peer,all36_original_headers_and_public_types_retained:true,full_parent_audit_unchanged:true,qualification:"Actual278repair01 changes private finite-proof endings and a local emission alias. Source281's prior full22/whole278 proof authority is retained; no mathematical source suite is rerun."},
 current_revision:"281core",native_execution:0,provider_execution:0
});
T.provider_restoration.accepted_modules=57;
const template=jsonRecord(T);
function blobOrigin(pin){return{kind:"standalone_git_blob",repository:repo,blob_sha:pin.git_blob_sha1};}
const standardPin=clone(load("cap_native280_installation").doc.files.find(x=>x.role==="unchanged_standard_metadata").pin);
const installation=jsonRecord({
 schema:"p196-exact-native-physical-installation-v1",scope:"281core",status:"DISABLED_NO_ACTIVATION_INCLUDED",
 files:[
  {path:workflowPath,role:"workflow",pin:workflow.pin,origin:blobOrigin(workflow.pin)},
  {path:packet+"/HOSTED_RUNNER.py",role:"runner",pin:runner.pin,origin:blobOrigin(runner.pin)},
  {path:packet+"/ACTIVATION.TEMPLATE.json",role:"disabled_template_not_operative_activation",pin:template.pin,origin:blobOrigin(template.pin)},
  {path:packet+"/ACCEPTED_OBJECT_IDENTITIES_61.json",role:"sixty_original_identities_plus_actual278repair01",pin:I.pin,origin:blobOrigin(I.pin)},
  {path:packet+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json",role:"exact_current_provider_manifest_required_alias",pin:M.pin,origin:blobOrigin(M.pin)},
  {path:packet+"/STANDARD_LIBRARY_PINS.json",role:"unchanged_standard_metadata",pin:standardPin,origin:{kind:"immutable_git_commit_path",repository:repo,commit:baselineAuthority.head,path:"research/checkpoints/five-three-three-upper-twelve-continuation-core-hosted278/STANDARD_LIBRARY_PINS.json",blob_sha:standardPin.git_blob_sha1}},
  {path:packet+"/source/"+module+".lean.txt",role:"exact_new_target_source_required_alias",pin:S.pin,origin:S.origin},
  {path:packet+"/source/"+module+"Audit.lean.txt",role:"exact_full_literal_audit_required_native_alias",pin:A.pin,origin:A.origin},
  {path:packet+"/CURRENT_SOURCE_REVIEW.json",role:"exact_genuine_source_peer_required_alias",pin:P.pin,origin:P.origin}
 ],
 required_current_root_review:{path:packet+"/CURRENT_CONTROL_REVIEW.json",pin:null,owner:797,status:"Actual independent current Root control review required at this bootstrap alias before activation."},
 future_activation:{path:packet+"/ACTIVATION.json",included_in_preparation:false,pin:null,owner:797},
 actual_source_authority:T.current_source_authority,
 audit_alias_qualification:"Publication audit remains at its exact original73ea source281 CoreLiteralAudit.lean.txt path. Native destination uses CoreAudit.lean.txt required by the unchanged runner; exact bytes are identical.",
 provider_parts:{count:234,copy_into_preparation:false,restore_only_from_manifest_immutable_origins:true},
 original_consumed_activation:{commit:baselineAuthority.head,path:"research/checkpoints/five-three-three-upper-twelve-continuation-core-hosted278/ACTIVATION.json",modify:false},
 current_revision:"281core"
});
function topDelta(beforeRaw,afterRaw){
 const b=JSON.parse(beforeRaw),a=JSON.parse(afterRaw),operations=[],orders=[];
 const isObject=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 function walk(x,y,path){
  if(eq(x,y))return;
  if(Array.isArray(x)&&Array.isArray(y)){
   if(x.length===y.length){for(let i=0;i<x.length;i++)walk(x[i],y[i],[...path,i]);return;}
   let common=Math.min(x.length,y.length);
   if(x.slice(0,common).every((v,i)=>eq(v,y[i]))){
    if(y.length>x.length)for(let i=x.length;i<y.length;i++)operations.push({kind:"array_insert",path:[...path,i],value:y[i]});
    else for(let i=x.length-1;i>=y.length;i--)operations.push({kind:"array_remove",path:[...path,i],value:x[i]});
    return;
   }
  }
  if(isObject(x)&&isObject(y)){
   const xk=Object.keys(x),yk=Object.keys(y);
   if(!eq(xk,yk))orders.push({path,before:xk,after:yk});
   for(const k of xk)if(!Object.hasOwn(y,k))operations.push({kind:"remove",path:[...path,k],before:x[k]});
   for(const k of yk){
    if(!Object.hasOwn(x,k))operations.push({kind:"add",path:[...path,k],after:y[k]});
    else walk(x[k],y[k],[...path,k]);
   }
   return;
  }
  operations.push({kind:"replace",path,before:x,after:y});
 }
 walk(b,a,[]);
 function apply(raw,inverse){
  let d=JSON.parse(raw);
  const parent=path=>path.slice(0,-1).reduce((v,k)=>v[k],d);
  for(const op of inverse?[...operations].reverse():operations){
   const p=parent(op.path),k=op.path.at(-1);
   const kind=inverse?({add:"remove",remove:"add",array_insert:"array_remove",array_remove:"array_insert",replace:"replace"}[op.kind]):op.kind;
   const before=inverse?op.after:op.before,after=inverse?op.before:op.after;
   if(kind==="array_insert"){if(!Array.isArray(p)||k>p.length)throw Error("insert index");p.splice(k,0,clone(op.value));}
   else if(kind==="array_remove"){if(!Array.isArray(p)||!eq(p[k],op.value))throw Error("remove index");p.splice(k,1);}
   else if(kind==="add"){if(Object.hasOwn(p,k))throw Error("add preimage");p[k]=clone(after);}
   else if(kind==="remove"){if(!Object.hasOwn(p,k)||!eq(p[k],before))throw Error("remove preimage");delete p[k];}
   else {if(!eq(p[k],before))throw Error("replace preimage");p[k]=clone(after);}
  }
  for(const order of [...orders].sort((x,y)=>y.path.length-x.path.length)){
   const old=order.path.reduce((v,k)=>v[k],d),keys=inverse?order.before:order.after;
   if(keys.length!==Object.keys(old).length||!keys.every(k=>Object.hasOwn(old,k)))throw Error("key order members");
   const next=Object.fromEntries(keys.map(k=>[k,old[k]]));
   if(order.path.length)parent(order.path)[order.path.at(-1)]=next;else d=next;
  }
  return JSON.stringify(d,null,2)+"\n";
 }
 if(apply(beforeRaw,false)!==afterRaw||apply(afterRaw,true)!==beforeRaw)throw Error("metadata whole inverse");
 return {before:H.fingerprint(beforeRaw),after:H.fingerprint(afterRaw),operations,object_key_orders:orders,whole_forward_verified:true,whole_inverse_verified:true};
}
const delta=jsonRecord({
 schema:"p196-current281-exact-control-delta-v1",scope:"281core",baseline:baselineAuthority,
 runner:{before:get("runner").pin,after:runner.pin,groups:rg,whole_forward_verified:true,whole_inverse_verified:true},
 workflow:{before:get("workflow").pin,after:workflow.pin,groups:wg,whole_forward_verified:true,whole_inverse_verified:true},
 metadata:{
  identities:topDelta(get("identities").raw,I.raw),
  manifest:topDelta(get("manifest").raw,M.raw),
  disabled_template:topDelta(get("template").raw,template.raw)
 },
 unchanged_native_functions:"Only enumerated fixed target, scope, count and immutable pin substitutions. Strict/default replay/full audit, final integrity, helper, transport and resource logic are unchanged.",
 actual_parent_addon:addon.pin,new_provider_mathematical_credit:0,
 old_source_or_control_suites_repeated:0,native_execution:0,provider_execution:0,activation_mutation:0,ref_mutation:0
});
store("cap_native281_identities",I);store("cap_native281_manifest",M);store("cap_native281_runner",runner);store("cap_native281_workflow",workflow);store("cap_native281_template",template);store("cap_native281_installation",installation);store("cap_native281_delta",delta);
store("cap_native281_builder_state",{module,provider,ns,theorem,auditNs,auditTheorem,packet,workflowPath,target,oldTargets,selected,baselineAuthority,standardPin,runner_groups:rg,workflow_groups:wg});
return {module,packet,pins:{identities:I.pin,manifest:M.pin,runner:runner.pin,workflow:workflow.pin,template:template.pin,installation:installation.pin,delta:delta.pin},groups:{runner:rg.length,workflow:wg.length}};
