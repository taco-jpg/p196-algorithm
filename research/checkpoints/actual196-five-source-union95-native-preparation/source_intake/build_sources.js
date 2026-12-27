function buildFiveSourceIntake(I,H) {
  const files={},checks=[];
  const clone=x=>JSON.parse(JSON.stringify(x));
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  const eq=(a,b)=>stable(a)===stable(b);
  const check=(id,ok,detail)=>{checks.push({id,passed:!!ok,detail:detail||null});if(!ok)throw Error(id);};
  const emit=(p,x)=>{if(p in files)throw Error("duplicate "+p);files[p]=typeof x==="string"?x:json(x);};
  const parse=n=>JSON.parse(I.records[n].body);
  const pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  for(const [name,r] of Object.entries(I.records))check("input:"+name,pinEq(H(r.body),r.pin),"Complete ordinary UTF-8 input; no original terminal or opaque payload.");
  const S=parse("scope.json"),A=parse("SOURCE_API_BINDINGS.json"),P=parse("PROJECT_CLOSURE.json"),U=parse("PROVIDER_UNION94.json");
  const accepted=parse("accepted174");
  check("exact-accepted-partition",accepted.length===1&&accepted[0].module===S.targets[0].module&&accepted[0].verification_status==="LEAN_VERIFIED_STRICT_COMPILE_OFFICIAL_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT");
  const added=accepted[0],old174=S.targets[0];
  check("accepted-source-pin",added.source.bytes===old174.source_bytes&&added.source.sha256===old174.source_sha256&&added.source.git_blob===old174.source_git_blob);
  check("accepted-three-stage-status",added.original_acceptance.stage_receipts.length===3&&added.original_acceptance.stage_receipts.every(x=>x.status==="PASS"));
  check("accepted-null-canonical-key",added.original_acceptance.canonical_replay_key===null&&added.original_acceptance.trace===null);
  check("accepted-zero-old-replay",added.original_acceptance.old_module_replays===0&&added.original_acceptance.old_module_builds===0);
  check("base94-complete",U.provider_count===94&&U.order.length===94&&Object.keys(U.providers).length===94&&U.source_object_files===188);
  check("base94-does-not-yet-include174",!U.order.includes(added.module));
  const targets=[],moduleBindings={},authorities=[],sourceFiles=[];
  for(let i=0;i<I.targets.length;i++){
    const R=I.targets[i],t=clone(R.baseline_target),suffix=t.module.split(".").pop(),report=JSON.parse(R.review.body);
    check("target-order:"+i,t.module===S.targets[i+1].module);
    for(const role of ["source","audit","review"])check("body:"+i+":"+role,pinEq(H(R[role].body),R[role].pin));
    t.source_path=I.prefix+"/sources/"+suffix+".lean.txt";
    t.audit_path=I.prefix+"/sources/ImportedAudit"+(i+1)+".lean.txt";
    if(i===0){
      Object.assign(t,{source_origin_commit:I.current_repair.source_commit,source_origin_path:I.current_repair.source_path,source_bytes:R.source.pin.bytes,source_sha256:R.source.pin.sha256,source_git_blob:R.source.pin.git_blob});
      t.original_source_review={commit:I.current_repair.review_commit,path:I.current_repair.review_path,...R.review.pin,local_file:"reviews/"+suffix+".COMBINED_REVIEW.json"};
      t.source_review_schema="p196-independent-source-api-review-v1";
      check("current-repair-source-origin",report.source.commit===t.source_origin_commit&&report.source.path===t.source_origin_path);
      check("current-original-audit-authority",report.audit.commit===t.audit_origin_commit&&report.audit.path===t.audit_origin_path);
      check("current-audit-unchanged",R.audit.pin.bytes===R.baseline_target.audit_bytes&&R.audit.pin.sha256===R.baseline_target.audit_sha256&&R.audit.pin.git_blob===R.baseline_target.audit_git_blob);
    }else{
      const before=clone(R.baseline_target),after=clone(t);delete before.source_path;delete before.audit_path;delete after.source_path;delete after.audit_path;
      check("untouched-original-authority:"+i,eq(before,after),"Only local transport paths and audit numbering change.");
    }
    check("source-pin-target:"+i,R.source.pin.bytes===t.source_bytes&&R.source.pin.sha256===t.source_sha256&&R.source.pin.git_blob===t.source_git_blob);
    check("audit-pin-target:"+i,R.audit.pin.bytes===t.audit_bytes&&R.audit.pin.sha256===t.audit_sha256&&R.audit.pin.git_blob===t.audit_git_blob);
    check("review-pin-target:"+i,pinEq(R.review.pin,t.original_source_review));
    check("review-schema:"+i,report.schema===t.source_review_schema);
    check("review-source-audit:"+i,report.source.bytes===t.source_bytes&&report.source.sha256===t.source_sha256&&report.audit.bytes===t.audit_bytes&&report.audit.sha256===t.audit_sha256);
    check("review-endpoints:"+i,eq(report.endpoints,t.endpoints)&&report.explicit_imported_types===1);
    check("source-imports:"+i,eq([...R.source.body.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim()),t.imports));
    check("no-new-proof-placeholder:"+i,!/^\s*(?:axiom|sorry|admit)\b/m.test(R.source.body)&&!/\b(?:sorry|admit)\b/.test(R.source.body.replace(/\/-[\s\S]*?-\//g,"").replace(/--.*$/gm,"")));
    const bindings={source:{commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},audit:{commit:t.audit_origin_commit,path:t.audit_origin_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},genuine:clone(t.original_source_review),schema:t.source_review_schema};
    moduleBindings[t.module]=bindings;
    for(const role of ["source","audit","review"]){
      const authority=role==="review"?bindings.genuine:bindings[role];
      const relative=role==="source"?"sources/"+suffix+".lean.txt":role==="audit"?"sources/ImportedAudit"+(i+1)+".lean.txt":"reviews/"+suffix+".COMBINED_REVIEW.json";
      emit(relative,R[role].body);sourceFiles.push({path:relative,...R[role].pin,original_authority:authority,complete_text_read_origin:R[role].origin});
      const inherited=A.original_authority.find(x=>x.module===t.module&&x.role===role);
      authorities.push(i===0&&role!=="audit"?{module:t.module,role,origin:{commit:authority.commit,path:authority.path},pin:R[role].pin,complete_text_read_at:R[role].origin.commit,complete_text_path:R[role].origin.path,proof:{kind:"actual-current-source-or-review-origin",source_pair_metadata:I.current_metadata.source_pair,review_final_metadata:I.current_metadata.review_final}}:clone(inherited));
      check("original-authority-present:"+i+":"+role,!!authorities[authorities.length-1]);
    }
    targets.push(t);
  }
  check("fixed-five-selection",targets.length===5&&targets.every(t=>t.module!==added.module));
  check("one-type-per-target",targets.every(t=>t.endpoints.length===1&&t.explicit_imported_types===1));
  const endpoints=targets.flatMap(t=>t.endpoints),names=targets.map(t=>t.module);
  const descriptor=H(stable(targets)).sha256;
  const inventory=parse("FULL_TYPE_INVENTORY.json");inventory.schema="p196-five95-full-type-inventory-v1";inventory.modules=inventory.modules.filter(x=>names.includes(x.module));inventory.new_module_count=5;inventory.new_endpoint_count=5;
  const types=parse("FULL_PUBLIC_TYPES.json");types.schema="p196-five95-full-public-types-v1";types.full_type_count=5;
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","trimmed_type_pins"])if(types[key])types[key]=Object.fromEntries(Object.entries(types[key]).filter(([k])=>endpoints.includes(k)));
  check("full-types-exact-five",inventory.modules.length===5&&Object.keys(types.full_public_types).length===5);
  for(const R of I.targets){const r=JSON.parse(R.review.body);for(const e of r.endpoints){check("literal-public-type:"+e,types.full_public_types[e]===r.full_public_types[e]);check("literal-audit-type:"+e,types.full_expanded_types[e]===r.full_expanded_types[e]);check("literal-raw-type:"+e,types.raw_public_types[e]===r.raw_public_types[e]);}}
  const ready174={module:added.module,imports:clone(old174.imports),source:clone(added.source),object:{...clone(added.original_acceptance.object),git_blob:null,body_read_in_this_task:false},restoration:"received_git1",accepted_key:null,acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT",original_acceptance:clone(added.original_acceptance),original_identity:clone(added.original_identity),descriptor_origin:null,carrier:null,status:"ACCEPTED_ORIGINAL_OBJECT_PORTABLE_RECEIVING_PENDING"};
  const expected={schema:"p196-five-union95-expected-v1",status:"EXACT_BASE94_PLUS_ACCEPTED174_RECEIVING_PENDING",base_provider_count:94,base_source_object_files:188,provider_count:95,source_object_files:190,base_union_pin:clone(I.records["PROVIDER_UNION94.json"].pin),order:U.order.concat(added.module),providers:clone(U.providers).concat(ready174),actual_received_descriptor:null,actual_received_plan:null,restoration_verified:false,old_builds:0,old_replays:0};
  check("all94-provider-tuples-preserved",eq(expected.providers.slice(0,94),U.providers));
  check("expected95-unique",expected.order.length===95&&new Set(expected.order).size===95);
  const project=clone(P);project.schema="p196-five95-project-closure-expected-v1";project.status="EXACT_SOURCE_DAG_PORTABLE174_RECEIVING_PENDING";project.old_module_count=95;project.new_module_count=5;project.new_endpoint_count=5;project.new_native_stages=15;project.old_modules=clone(P.old_modules).concat(ready174);project.new_modules=P.new_modules.filter(x=>names.includes(x.module));project.qualification="All 100 module identities, order and direct edges are retained. The accepted174 object has no portable carrier until Root executes the separately reviewed receiver. No old module is rebuilt or replayed.";
  check("project-order-literal",eq(project.project_order,P.project_order)&&project.project_order.length===100);
  check("project-edges-literal",eq(project.project_edges,P.project_edges));
  check("project-partition",eq(project.project_order,project.old_modules.map(x=>x.module).concat(names)));
  const seen=new Set(project.standard_modules);
  for(const m of project.project_order){check("dag:"+m,project.project_edges[m].every(d=>seen.has(d)));seen.add(m);}
  const scope=clone(S);Object.assign(scope,{schema:"p196-five-source-union95-fixed-scope-v1",status:"SOURCE_ONLY_RECEIVER_AND_RUNTIME_PENDING",source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,targets,new_module_count:5,new_endpoint_count:5,old_module_count:95,provider_union_count:95,new_native_stages:15,authentic_original_receipt_binding:false,portable_provider_ready_count:94,extra1_restoration_binding_pending:true,received_one_final:null,preceding_six_retirement:I.inactive_result,preceding_six_accepted_modules:[added.module],preceding_six_unattempted_modules:names.slice(1),current_repaired_source_origin:I.current_repair.source_commit,current_repaired_genuine_report:I.current_repair.review_commit,current_repaired_genuine_final:I.current_repair.review_final});
  delete scope.future_eight_outcome;delete scope.future_eight_retirement;
  scope.inherited_received_three_final=S.received_three_final;
  scope.inherited_receiving_retirement=S.inactive_receiving_retirement;
  delete scope.received_three_final;delete scope.inactive_receiving_retirement;
  check("inactive-unbound",["source_commit","activation_base","root_control_review","independent_control_review","received_one_final"].every(k=>scope[k]===null));
  check("no-old-proof-process",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.receiver_original_requests_in_this_gate===0);
  const iface={schema:"p196-five-received-git1-interface-v1",status:"AGREED_EXECUTABLE_INTEGRATION_PENDING_ACTUAL_RECEIVER",receiver_author:"Incoming /root/incoming_repair_gate",execution_owner:"Root95 /root",descriptor_file:"VERIFIED_ORIGINALS.json",descriptor_schema:"p196-verified-original-modules-receiving-v2",descriptor_status:"VERIFIED",module_order:[added.module],member_count:10,common_member_roles:["dependency_context","run_identity","artifact_bindings"],per_module_roles:["source","object","audit","accepted_record","compile_receipt","replay_receipt","audit_receipt"],member_origin_fields:["commit","path","bytes","sha256","git_blob","original_member"],actual_descriptor_origin:null,actual_carrier:null,installer:"restore_received_git1.py",call:"restore(here, context, evidence, cache, base_result)",plan_file:"EXTRA_RECEIVED_GIT1_PLAN.json",plan_schema:"p196-five-received-git1-restoration-plan-v1",result_file:"EXTRA_RECEIVED_GIT1_RESULT.json",result_status:"VERIFIED_RECEIVED_GIT1_DATA_ONLY",base:{providers:94,source_object_files:188},extra:{providers:1,source_object_files:2},complete:{providers:95,source_object_files:190},provider_restoration:"received_git1",accepted_key:null,acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT",old_git3_plan_file:"EXTRA_PROVIDER_RESTORATION_PLAN.json",old_git3_plan_unchanged:true,new_plan_distinct_from_old_git3:true,original_requests_from_native_gate:0,opaque_payload_reads_by_preparation:0,proof_processes_by_preparation:0};
  check("distinct-plan-file",iface.plan_file!==iface.old_git3_plan_file);
  check("exact-10-received-members",iface.common_member_roles.length+iface.per_module_roles.length===iface.member_count);
  const delta={schema:"p196-five95-source-selection-delta-v1",baseline_commit:I.baseline_core,baseline_prefix:I.baseline_prefix,current_prefix:I.prefix,baseline_targets:S.targets,current_targets:targets,accepted_provider_removed_from_targets:added.module,untouched_source_audit_review_authorities:names.slice(1),repaired_source:{before:S.targets[1],after:targets[0],author:"Root95",genuine_final:I.current_repair.review_final,source_edits_by_this_assembler:false},counts:{before:{new_modules:6,endpoints:6,stages:18,old_modules:94},after_expected:{new_modules:5,endpoints:5,stages:15,old_modules:95}},project_order_unchanged:true,all94_existing_provider_rows_unchanged:true,old_audit_authority_preserved:true,current_native_approval:false,receiver_actual_binding_pending:true};
  const binding={schema:"p196-five95-source-api-bindings-v1",source_preparation_origin:null,current_repair:clone(I.current_repair),modules:moduleBindings,original_authority:authorities,baseline_accepted174_authority:A.original_authority.filter(x=>x.module===added.module),native_acceptance_of_selected_targets:false,original_module_recompilation_requested:false};
  emit("scope.json",scope);
  emit("TARGETS.json",{schema:"p196-five95-targets-v1",targets,target_descriptor_sha256:descriptor,source_edit_by_assembler:false,full_endpoints:5,native_stages:15});
  emit("FULL_TYPE_INVENTORY.json",inventory);emit("FULL_PUBLIC_TYPES.json",types);
  emit("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",{schema:"p196-five95-source-review-schema-allowlist-v1",allowed_schemas:["p196-independent-source-api-review-v1"],per_module:Object.fromEntries(names.map(m=>[m,"p196-independent-source-api-review-v1"]))});
  emit("SOURCE_API_BINDINGS.json",binding);
  emit("PROVIDER_UNION94.json",I.records["PROVIDER_UNION94.json"].body);
  emit("EXTRA_PROVIDER_RESTORATION_PLAN.json",I.records["EXTRA_PROVIDER_RESTORATION_PLAN.json"].body);
  emit("restore_received_git3.py",I.records["restore_received_git3.py"].body);
  emit("PRECEDING_SIX_ACCEPTED_THEOREMS.json",I.records.accepted174.body);
  emit("PROVIDER_UNION95_EXPECTED.json",expected);emit("PROJECT_CLOSURE_EXPECTED.json",project);
  emit("RESTORATION_INTERFACE.json",iface);emit("SOURCE_ASSEMBLY_DELTA.json",delta);
  emit("READINESS.json",{schema:"p196-five95-readiness-v1",status:"SOURCE_ONLY_RECEIVER_AND_RUNTIME_PENDING",source_selection_complete:true,full_type_count:5,native_stage_count:15,existing_provider_count:94,expected_provider_count:95,accepted174_metadata_present:true,actual174_carrier:null,actual174_plan:null,runtime_candidate:null,current_root_control:null,current_independent_control:null,activation_commit:null,activation_base:null,original_requests:0,native_processes:0,old_proof_replays:0,opaque_payload_reads:0,remaining:["Receive the accepted174 exact source/object and eight ordinary custody members through the separate Root-owned receiver.","Bind the actual descriptor and ready git1 plan while preserving the literal old94 restoration.","Publish and independently review the complete current FIVE controller, cache, workflow and control contract.","Root freezes the actual reviewed scope and activates it."]});
  emit("CHECKPOINT.md","# Fixed FIVE source intake for union95\n\nThis inactive source checkpoint selects the repaired TenEightThirteen module and the four unattempted modules from the measured SIX run. All five source/audit/review bodies are preserved from their actual authorities. The accepted TenSeventeenFour module is excluded from new native processes and moves into the expected old-provider set.\n\nThe literal base94 union, received-git3 installer and its existing plan are retained. A separately named received-git1 plan will add accepted174 only after the Root-owned receiver publishes its actual portable members. No original archive, object payload, native process, proof replay, branch update, or current runtime approval is part of this source assembly.\n\nThe complete 100-module dependency order and direct edges are unchanged. Current source preparation, activation and control identities remain null by design. The new controller and receiver-dependent plan are still pending; this checkpoint cannot execute the proposed native stage.\n");
  emit("SOURCE_FILE_MANIFEST.json",{schema:"p196-five95-source-file-manifest-v1",actual_parent:I.parent,source_preparation_commit:null,prefix:I.prefix,files:sourceFiles,actual_source_authority_retained:true,source_edit_by_assembler:false});
  emit("AUTHOR_CHECKS.json",{schema:"p196-five95-source-intake-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,qualification:"Pure JavaScript source/data checks only. No Python, Lean, native process, original artifact, opaque payload, or prior proof replay."});
  return {files,checks,descriptor,targets};
}
