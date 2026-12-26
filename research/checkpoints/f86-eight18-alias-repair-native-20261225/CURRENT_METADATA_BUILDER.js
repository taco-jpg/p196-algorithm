(function buildMetadata(config, files, baselineRows, claim, code, hash) {
 const J=x=>JSON.stringify(x,null,2)+"\n", out={}, old=JSON.parse(JSON.stringify(config.old));
 const scope=config.scope, limits=old.limits, approval="INDEPENDENT_CONTROL_REVIEW.json", fence=claim.fence;
 const codeHashes=Object.fromEntries(code.map(p=>{const r=files[p]!==undefined?hash(files[p]):baselineRows.find(r=>r.path===(p==="prior/five_actual/run_gate.py"?"run_gate.py":p));if(!r)throw Error("Missing code "+p);return[p,r.sha256];}));
 const pins={...old,schema:"p196-r64-eight18-twelfth-fourteenth-repair-native-v1",enabled:false,new_scope:scope,
  closure:{file:"accepted_imports.json",sha256:hash(files["accepted_imports.json"]).sha256,expected_import_count:48},
  targets:config.targets,control_review:{file:approval,sha256:hash(files[approval]).sha256},native_task_fence:fence,
  activation_blockers:["Genuine exact-current independent controls approval pending.","Root live fence"+fence+" ownership, unused route and finalization checks pending."],
  proposed_branch:config.branch,proposed_workflow:".github/workflows/research-f86-eight18-twelfth-fourteenth-repair-native-20261225.yml",
  source_authorities:config.authorities,new_source_commits:["843d9f45c944cba4fdb0f9b76717e162a21fe8a8"],new_source_review_commits:["020145166ecd658765efa40cfcab9c79aef8c172"],
  current_dependency_admission:{commit:"8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7",file:"accepted_seven/ROOT_NATIVE_ACCEPTANCE.json",sha256:"76698ca876b09e815f42ac4c479d9579be658dbf1e89139eb18a81d2e8a8c51f",old47_unchanged:true,new_accepted_inputs:48,selected_original_byte_custody:true,full_archive_custody:false,seven_restore_only:true},
  exact_new_endpoint_contract:{original_binders:17,original_premises:14,conclusion_implications:5,new_public_premises:0,new_endpoints:4,ordered_targets:config.targets.map(t=>t.module),full_type_bindings:config.endpoints.map(e=>({endpoint:e.endpoint,literal_type_sha256:e.literal_type_sha256,audit_literal_type_sha256:e.audit_literal_type_sha256}))},
  historical_actual47_config:{commit:"ffda28338edc3a97118b97b9b44aa9757c2832b5",root:"research/checkpoints/f86-eight18-seven-fourteenth-repaired-native-20261225",file:"prior/five_actual/gate_pins.json",sha256:baselineRows.find(r=>r.path==="gate_pins.json").sha256,packet_tree:"8ae6adf0284e4b253c8cdbe2bc3d8fdc6eecf751",genuine_control_review_commit:"99005eeb6609f1fc4f428118015f7fe8bfe13d93",aggregate_status:"failed",only_admitted_new_prefix:"Seven",historical_only:true},files:{}};
 const noFiles=p=>Object.fromEntries(Object.entries(p).filter(([k])=>k!=="files")), before=noFiles(old),after=noFiles(pins),groups=[];
 for(const key of [...new Set([...Object.keys(before),...Object.keys(after)])].sort())if(JSON.stringify(before[key])!==JSON.stringify(after[key]))groups.push({field:key,before_present:key in before,after_present:key in after,before:key in before?before[key]:null,after:key in after?after[key]:null});
 let reversed=JSON.parse(JSON.stringify(after));for(const g of groups.slice().reverse()){if(g.before_present)reversed[g.field]=g.before;else delete reversed[g.field];}
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 if(JSON.stringify(canon(reversed))!==JSON.stringify(canon(before)))throw Error("Configuration inverse differs");
 out["CURRENT_CONFIG_DELTA.json"]=J({schema:1,baseline_commit:"ffda28338edc3a97118b97b9b44aa9757c2832b5",baseline_file:"prior/five_actual/gate_pins.json",current_file:"gate_pins.json",excluded_dynamic_field:"files",group_count:groups.length,groups,whole_non_file_inverse_exact:true,original_limits_runtime_toolchain_unchanged:true,execution:{controller:0,helper:0,AST:0,Lean:0,replay:0,model:0,original_provider:0,ref:0}});
 out["CONTROL_REVIEW_REQUIREMENTS.json"]=J({schema:1,status:"INACTIVE_CANDIDATE_REQUIRES_GENUINE_CURRENT_CONTROLS_REVIEW",required_approval_status:config.status,scope,limits,
  operative_review_descriptor_exact_keys:["file","sha256"],required_approval_fields:["schema","status","approved_scope","approved_limits","approved_code_sha256","approved_immutable_input_sha256","approved_workflow_sha256","approved_input_handoff_sha256","approved_operative_closure"],
  approved_code_files:code,approved_code_sha256:codeHashes,immutable_rule:"gate_pins.files excluding only INDEPENDENT_CONTROL_REVIEW.json",current_file_count:null,pin_count:null,immutable_approval_count:null,
  inverse_groups:{controller:15,workflow:9,config_non_file:groups.length},fence_snapshot:fence,
  current_source_review:{commit:"020145166ecd658765efa40cfcab9c79aef8c172",candidate:"843d9f45c944cba4fdb0f9b76717e162a21fe8a8",actual_schema:1,per_target_scope:{new_modules:1,endpoints:1},actual_check_count:1857,current_reviewed_files:191},
  required:[
   "Read complete current controller/workflow, all15/9 forward and inverse groups, source and original acceptance interfaces.",
   "Authenticate all2497 actual ffda baseline identities at unchanged paths or exact prior/five_actual copies, genuine99005 approval, and original47 input boundary.",
   "Bind genuine Seven8d7ee prefix admission, exact3 successful stages and same original object, failed Zero compilation and unattempted successors without accepting them.",
   "Preserve original47 operative records/providers/context. SOURCE_INPUT_INTERFACE explicitly joins the different historical source-packet ZeroTail original_acceptance schema.",
   "Verify three additive Seven git_blob/original_mode aliases against the unchanged resolver. All original rich Seven fields remain exact.",
   "Verify48 accepted/4 uncompiled targets,52 nodes/88 project/5Std edges, ordered compile/replay/full audit, at most12 native starts, stop-first-failure and cumulative object retention.",
   "Use actual020145 schemas: native_acceptance false,1857 static checks, full types including initial LF, original17/14/five; Zero and Thirteenth source stdout has no required axiom print, all four audits do.",
   "Check the new6051-byte Seven source/object preseed, preservation of all prior payloads/read-only modes, unchanged resolver/runtime/native primitives.",
   "Check exact27 projection paths and current byte/hash pairs, four allowed new objects only,16MiB bounds and honest historical-object omissions.",
   "Verify strict current fence"+fence+", disabled guard, exact two-key review descriptor,18 code hashes and full immutable map. Preserve8 early fence2 bodies.",
   "Require Root-only live ownership/finalization/activation. This author packet has zero native attempts and no current independent approval."
  ],roles:{control_author:"root/uniform_gluing",current_control_reviewer:"root/audit_existing or Root-designated independent reviewer",source_repair_author:"root/uniform_gluing",genuine_current_source_reviewer:"root/audit_existing",prior_actual47_control_author:"root/cap_continuation",prior_actual47_control_reviewer:"root/audit_existing",original_collector_and_admission:"root"},
  author_data_recipe:"CURRENT_DATA_INPUT_RECIPE.json",native_execution:0,ref_mutations:0});
 out["READINESS.json"]=J({schema:1,status:"DISABLED_FOUR_REPAIRED_SOURCES_APPROVED_CURRENT_CONTROLS_PENDING",scope,gate_enabled:false,current_control_review:null,source_reviews:config.authorities,current_genuine_seven_admission:pins.current_dependency_admission,actual_task:JSON.parse(files["ACTUAL_NATIVE_CLAIM.json"]),snapshot_is_not_live_lease_assertion:true,new_native_attempts:0,root_only_finalization:true,workflow_metadata_check_is_mandatory:true,author_controller_or_check_invocations:0,original_failure:{commit:"55a1974406bc41c354db7e4a15c6d0ebf742566c",run:51995445634,head:"ffda28338edc3a97118b97b9b44aa9757c2832b5",seven_only_accepted:true,zero_failed_compile:true,three_successors_unattempted:true,original_LOG:1,original_ART:0},runtime_actual_entries:5151,outer_minutes:360});
 out["FINALIZATION_CONTRACT.json"]=J({schema:1,status:"DISABLED_REQUIRES_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW",
  allowed_root_finalization:{control_review:"Replace only pending INDEPENDENT_CONTROL_REVIEW.json with the genuine exact-current independent review.",gate_pins:"Change only enabled false to true, activation_blockers to [], control_review.sha256 and files.INDEPENDENT_CONTROL_REVIEW.json. Any other operative change requires separate exact review.",active_workflow:"Root alone adds byte-identical WORKFLOW.yml at proposed_workflow after complete readbacks, actual live same-task fence"+fence+" ownership and unused route checks."},
  operative_review_descriptor_exact_keys:["file","sha256"],scope,limits,native_body_sha256:"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4",seven_restore_only:true,old_accepted_proof_processes:0,
  immutable_manifest_excludes:["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"],
  immutable_manifest_reason:"Avoid self-reference and exclude finalization-mutable pins/review. gate_pins.files still binds every body except itself; approval covers every pin except current review.",
  author_execution_counts:{controller:0,helper:0,AST:0,Lean:0,replay:0,model:0,original_provider:0,ref_mutation:0}});
 return {files:out,pins,configGroups:groups,codeHashes};
})
