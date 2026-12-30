
const H=new Function(load("dPair_H"))();
const clone=x=>JSON.parse(JSON.stringify(x));
const get=n=>load("cap_native280_baseline_"+n);
const S=load("cap_native280_source"),A=load("cap_native280_audit"),P=load("cap_native280_source_peer");
const repo="taco-jpg/p196-algorithm";
const module="OneEightLow111FiveFourNineZeroOrLowerReturnCore";
const ns="P196.Research.OneEightLow111FiveFourNineZeroOrLowerReturn";
const theorem="same_selected_five_four_nine_returns_zero_or_lower";
const auditNs=ns+"LiteralAudit",auditTheorem="literal_"+theorem;
const oldPacket="research/checkpoints/five-three-twelve-forced-fifteen-core-hosted276";
const packet="research/checkpoints/five-four-nine-zero-or-lower-return-core-hosted280";
const workflowPath=".github/workflows/p196-five-four-nine-zero-or-lower-return-core.yml";
const imports=["OneEightLow111BaseOneFiveNonzeroNextPortsCore","HeadTenTransientReflectedCarries"];
function pyToJson(s){
 let out="",i=0;
 while(i<s.length){
  if(s[i]==='"'){let st=i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}out+=s.slice(st,i);continue;}
  if(/[A-Za-z_]/.test(s[i])){let st=i++;while(i<s.length&&/[A-Za-z0-9_]/.test(s[i]))i++;let tok=s.slice(st,i);out+=({True:"true",False:"false",None:"null"}[tok]??tok);continue;}
  out+=s[i++];
 }
 return JSON.parse(out);
}
function python(x){
 if(x===null)return"None";if(x===true)return"True";if(x===false)return"False";
 if(Array.isArray(x))return"["+x.map(python).join(",")+"]";
 if(typeof x==="object")return"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+":"+python(v)).join(",")+"}";
 return JSON.stringify(x);
}
function rawRecord(raw,doc){return{raw,pin:H.fingerprint(raw),...(doc?{doc}:{}),created:false,whole_read:false};}
function jsonRecord(doc){return rawRecord(JSON.stringify(doc,null,2)+"\n",doc);}
function edits(raw,groups){
 let out=raw;
 for(const g of groups){
  const count=out.split(g.before).length-1;
  if(count!==g.occurrences)throw Error("edit count "+g.label+" "+count);
  out=out.split(g.before).join(g.after);
 }
 let inv=out;
 for(const g of [...groups].reverse()){
  const count=inv.split(g.after).length-1;
  if(count!==g.occurrences)throw Error("inverse count "+g.label+" "+count);
  inv=inv.split(g.after).join(g.before);
 }
 if(inv!==raw)throw Error("raw inverse");
 return out;
}
const oldTargetLine=get("runner").raw.split("\n").find(l=>l.startsWith("TARGETS = "));
const target=clone(pyToJson(oldTargetLine.slice(10))[0]);
Object.assign(target,{
 module,source_pin:[S.pin.bytes,S.pin.sha256],source_git_sha1:S.pin.git_blob_sha1,
 source_imports:imports,source_commands:["#check "+theorem,"#print axioms "+theorem],
 source_queries:[["check",ns+"."+theorem],["axioms",ns+"."+theorem]],
 audit_pin:[A.pin.bytes,A.pin.sha256],audit_git_sha1:A.pin.git_blob_sha1,audit_imports:[module],
 audit_commands:["#check "+auditTheorem,"#print axioms "+auditTheorem],
 audit_queries:[["check",auditNs+"."+auditTheorem],["axioms",auditNs+"."+auditTheorem]],
 literal_declarations:1,source_review_blob:P.pin.git_blob_sha1,
 source_review_publication:P.origin.commit,source_review_path:P.origin.path,
 source_review_origin:clone(P.origin),
 source_review_scope:"Genuine independent Cap950 source review:175 current comparisons,92 independent closed scalar cases with11 applicable,16 assessments; original22/full22,whole273,SAME finish. Current control author950 retains this source decision without rerun; Root797 must independently review the new controller delta.",
 source_origin_publication:S.origin.commit,
 source_origin_root:"research/checkpoints/five-four-nine-zero-or-lower-return-source280",
 source_status:"GENUINE_SOURCE_REVIEW_PASSED_NATIVE_PENDING_ALL_ACTUAL_PROVIDERS_BOUND"
});
const runnerGroups=[
 {label:"scope_docstring",before:'"""Disabled sole276;56 exact admitted providers; original22/full22 source. Fresh independent Root control review and activation required."""',after:'"""Disabled sole280;56 exact admitted providers; original22/full22 source. Fresh independent Root control review and activation required."""',occurrences:1},
 {label:"packet",before:'PACKET = "'+oldPacket+'"',after:'PACKET = "'+packet+'"',occurrences:1},
 {label:"sole_target_and_source_authority",before:oldTargetLine,after:"TARGETS = "+python([target]),occurrences:1},
 {label:"result_schema",before:"p196-five-three-twelve-forced-fifteen-native276core-result-v1",after:"p196-five-four-nine-zero-or-lower-return-native280core-result-v1",occurrences:1},
 {label:"success_label",before:"PASS_FIVE_THREE_TWELVE_FORCED_FIFTEEN_CORE",after:"PASS_FIVE_FOUR_NINE_ZERO_OR_LOWER_RETURN_CORE",occurrences:1},
 {label:"activation_label",before:"ROOT_APPROVED_FIVE_THREE_TWELVE_FORCED_FIFTEEN_CORE_ACCEPTED_OBJECTS_ONLY",after:"ROOT_APPROVED_FIVE_FOUR_NINE_ZERO_OR_LOWER_RETURN_CORE_ACCEPTED_OBJECTS_ONLY",occurrences:1}
];
const runner=rawRecord(edits(get("runner").raw,runnerGroups));
const workflowGroups=[
 {label:"readable_scope",before:"five three twelve forced fifteen",after:"five four nine zero or lower return",occurrences:2},
 {label:"packet",before:oldPacket,after:packet,occurrences:2},
 {label:"concurrency_scope",before:"group: p196-five-three-twelve-forced-fifteen-single-root-custody",after:"group: p196-five-four-nine-zero-or-lower-return-single-root-custody",occurrences:1},
 {label:"runtime_directory",before:'/"p196-five-three-twelve-forced-fifteen-core-hosted"',after:'/"p196-five-four-nine-zero-or-lower-return-core-hosted"',occurrences:1},
 {label:"workflow_path",before:".github/workflows/p196-five-three-twelve-forced-fifteen-core.yml",after:workflowPath,occurrences:1},
 {label:"artifact_scope",before:"name: p196-five-three-twelve-forced-fifteen-native-",after:"name: p196-five-four-nine-zero-or-lower-return-native-",occurrences:1},
 {label:"artifact_evidence_path",before:"/p196-five-three-twelve-forced-fifteen-core-hosted/evidence",after:"/p196-five-four-nine-zero-or-lower-return-core-hosted/evidence",occurrences:1},
 {label:"exact_runner_hashes",before:get("runner").pin.sha256,after:runner.pin.sha256,occurrences:2}
];
const workflow=rawRecord(edits(get("workflow").raw,workflowGroups));
const admitted=get("admission").doc;
const executed={
 status:"ACTUALLY_ADMITTED276REPAIR01_WITH_ROOT_COMPLETE_INTAKE",
 head:admitted.native.head,run:admitted.native.run_id,job:admitted.native.job_id,attempt:1,
 runner:get("runner").pin,workflow:get("workflow").pin,template:get("template").pin,
 manifest:get("manifest").pin,identities:get("identities").pin,
 genuine_control_review:get("peer").pin,genuine_control_comparisons:32,genuine_control_assessments:8,
 retained_prior_original276_control_review:"00870e37e1f1202c1d1712c0920f05cf762d4ca7",
 retained_prior_original276_comparisons:83,prior_suites_rerun:0,
 publication:"d90b6c8b1bf0382481ede3a0ae11b312bb409a62",
 admission:get("admission").pin,
 admission_path:"research/checkpoints/five-three-twelve-forced-fifteen-native276repair01-admitted/ROOT_COMPONENT_ADMISSION.json",
 public_receipt:admitted.public_receipt,
 root_intake_checks:35,root_transport_checks:103,
 three_stages:admitted.native.three_stages,
 whole_runner_charge_seconds:admitted.native.whole_runner_charge_seconds,
 accounting_status:"ROOT_CLOSED_ONCE_NO_NEW_CHARGE_HERE",
 independent_native_intake_by_author:false,
 baseline_target_is_not_a_provider:true
};
const manifestDoc=clone(get("manifest").doc);
manifestDoc.target_order=[module];
manifestDoc.qualification="Sole280 target,original22/full22 and2+2 queries. All56 accepted carrier records and all56 accepted-import entries are exact from the actually successful276repair01 baseline;60 historical identities remain byte-exact. Direct imports are admitted Core273 and HeadTenTransientReflectedCarries. No276 object is selected. Same222 transport parts/122555208 decoded bytes. Restore accepted bytes only;provider compile/replay0.";
manifestDoc.current_execution_baseline=clone(executed);
manifestDoc.current_closure_origins.accepted_headten_authority.theorem="same_head_ten_lower_reflected_one";
const manifest=jsonRecord(manifestDoc);
const t=clone(get("template").doc);
t.scope_id="280core";t.approved_runner_sha256=runner.pin.sha256;t.approved_workflow_sha256=workflow.pin.sha256;
t.target_order=[module];t.closed_manifest_pin=[manifest.pin.bytes,manifest.pin.sha256];
t.current_source_authority={source:S.pin,audit:A.pin,source_peer:P.pin,source_publication:S.origin.commit,
 source_root:target.source_origin_root,source_origin:S.origin,audit_origin:A.origin,source_review_origin:P.origin,
 source_review_comparisons:175,source_review_new_scalar_cases:92,source_review_applicable_scalar_cases:11,
 source_review_assessments:16,prior_source_suite_repeated:false};
t.current_source_peer=P.pin;
t.required_activation_status="ROOT_APPROVED_FIVE_FOUR_NINE_ZERO_OR_LOWER_RETURN_CORE_ACCEPTED_OBJECTS_ONLY";
t.operative_peer_alias=packet+"/CURRENT_CONTROL_REVIEW.json";
t.expected_current_control_reviewer="Actual Root797 independent of current adapter author950";
t.qualification="Disabled first-native280 adapter from the actually admitted276repair01 engine. Exact original22/full22 source and genuine Cap950175/92/16 source review are bound to distinct actual source/peer publications. Every selected provider row,import edge,identity,resource,parser,exporter and three-gate function stays exact. Fresh Root task,independent current control review,current ledger and activation remain required.";
t.current_executed_baseline=clone(executed);
t.current_scope_qualification={source_module:module,source_inputs:[22],source_queries:2,full_literal_queries:2,
 audit_native_alias:"source/"+module+"Audit.lean.txt",audit_namespace:auditNs,
 selected_direct_providers:imports,whole_parent273:true,same_original_finish:true,
 current_revision:"280first_native",actual276_object_is_not_a_provider:true,
 provider_payload_actions_by_author:0};
t.current_closure_origins=clone(manifestDoc.current_closure_origins);
t.required_source_publication_binding={commit:S.origin.commit,source_root:target.source_origin_root,
 source:S.pin,audit:A.pin,source_origin:S.origin,audit_origin:A.origin,
 genuine_peer_origin:P.origin,genuine_peer_required_installation_alias:packet+"/CURRENT_SOURCE_REVIEW.json"};
t.current_revision="280first_native";
t.prior_successful_execution_baseline=clone(executed);
t.required_added_headten_provider_custody.accepted_headten_source_authority.theorem="same_head_ten_lower_reflected_one";
const template=jsonRecord(t);
const installation=clone(get("installation").doc);
installation.scope="280core";
const sourceAuthority={source_publication:S.origin.commit,source_root:target.source_origin_root,source:S.pin,audit:A.pin,
 source_origin:S.origin,audit_origin:A.origin,genuine_peer_origin:P.origin,genuine_peer:P.pin};
const pinByRole={workflow:workflow.pin,runner:runner.pin,disabled_template_not_operative_activation:template.pin,
 unchanged_sixty_historical_identities:get("identities").pin,exact_current_provider_manifest_required_alias:manifest.pin,
 unchanged_standard_metadata:installation.files.find(x=>x.role==="unchanged_standard_metadata").pin,
 exact_new_target_source_required_alias:S.pin,exact_full_literal_audit_required_native_alias:A.pin,exact_genuine_source_peer_required_alias:P.pin};
const oldModule="OneEightLow111FiveThreeTwelveForcedFifteenCore";
for(const row of installation.files){
 row.path=row.role==="workflow"?workflowPath:row.path.replace(oldPacket,packet).replace(oldModule,module);
 row.pin=clone(pinByRole[row.role]);
 if(row.role==="exact_new_target_source_required_alias")row.origin=clone(S.origin);
 else if(row.role==="exact_full_literal_audit_required_native_alias")row.origin=clone(A.origin);
 else if(row.role==="exact_genuine_source_peer_required_alias")row.origin=clone(P.origin);
 else if(!row.origin)row.origin={kind:"standalone_git_blob",repository:repo,blob_sha:row.pin.git_blob_sha1};
}
installation.required_current_root_review.path=packet+"/CURRENT_CONTROL_REVIEW.json";
installation.future_activation.path=packet+"/ACTIVATION.json";
installation.actual_source_authority=sourceAuthority;
installation.audit_alias_qualification="Install the unchanged full280 audit at "+module+"Audit.lean.txt. The actual publication filename is "+module+"LiteralAudit.lean.txt;actual namespace "+auditNs+";original22/full22 and2+2 ordered queries remain exact.";
installation.identity_alias_qualification="Install the same60-identity body at ACCEPTED_OBJECT_IDENTITIES_60.json. No selected provider or historical identity is added.";
installation.provider_parts="All56 provider rows/import entries from actual276repair01 remain exact;222 parts/122555208 decoded bytes. No provider payload download/copy/decode/reencode/compile/replay by this author.";
installation.current_revision="280first_native";
installation.original_consumed_activation={scope:"276core",path:oldPacket+"/ACTIVATION.json",preserved_at_head:admitted.native.head,
 pin:null,pin_qualification:"Actual head/run/admission are bound;opaque activation body not newly acquired or inferred.",preparation_must_not_modify:true};
const installRec=jsonRecord(installation);
function topPatch(a,b){const keys=[...new Set([...Object.keys(a),...Object.keys(b)])];return keys.filter(k=>JSON.stringify(a[k])!==JSON.stringify(b[k])).map(k=>({key:k,before_present:Object.hasOwn(a,k),before:a[k],after_present:Object.hasOwn(b,k),after:b[k]}));}
const metaDocs=[["manifest",manifest],["template",template],["installation",installRec]].map(([name,rec])=>({
 name,baseline:get(name).pin,current:rec.pin,top_level_operations:topPatch(get(name).doc,rec.doc),
 original_key_order:Object.keys(get(name).doc),current_key_order:Object.keys(rec.doc)}));
const delta=jsonRecord({schema:"p196-exact-current-adapter-inverses-v1",scope:"280core",baseline:executed,
 executable:[{name:"runner",baseline:get("runner").pin,current:runner.pin,groups:runnerGroups},
 {name:"workflow",baseline:get("workflow").pin,current:workflow.pin,groups:workflowGroups}],
 metadata:metaDocs,
 preservation:"All56 selected provider rows/import entries,60 historical identities and inherited native-gate functions remain exact. No ACT payload or installed/ref/native mutation.",
 current_source_authority:sourceAuthority,actual_baseline_activation_head_is_not_blob:admitted.native.head,
 independent_control_review:null,activation:null,task:null});
for(const [name,rec]of Object.entries({runner,workflow,manifest,template,installation:installRec,delta}))store("cap_native280_"+name,rec);
store("cap_native280_target",target);store("cap_native280_executed_baseline",executed);
store("cap_native280_builder_helpers",{pyToJson:pyToJson.toString(),python:python.toString(),edits:edits.toString()});
store("cap_native280_paths",{packet,workflow:workflowPath,module,namespace:ns,audit_namespace:auditNs});
return{pins:Object.fromEntries(Object.entries({runner,workflow,manifest,template,installation:installRec,delta}).map(([k,v])=>[k,v.pin])),
 runner_groups:runnerGroups.length,workflow_groups:workflowGroups.length,metadata_operations:metaDocs.map(x=>[x.name,x.top_level_operations.length])};

