function buildFivePrefixRepair(I,H,R) {
const checks=[],files={},check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
const J=v=>JSON.stringify(v,null,2)+"\n",B=I.baseline_files,p=I.prefix,rel="snapshot_prefix_repair/";
check("input_schema",I.schema==="p196-five-snapshot-prefix-repair-inputs-v1");
check("actual_inactive_parent",/^[0-9a-f]{40}$/.test(I.actual_parent.sha)&&I.actual_parent.tree.sha===I.actual_parent_tree);
check("literal_five_prefix",p==="research/checkpoints/actual196-five-exterior-union93-native-preparation");
const oldReader=B["git_origin_cache.py"],oldController=B["prepare_five_union93_gate.py"],oldContract=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"]);
const readerBefore='            and str(relative(origin["path"])).startswith("research/checkpoints/actual196-eight-exterior-native-preparation/")';
const readerAfter='            and str(relative(origin["path"])).startswith(CACHE_PREFIX.rsplit("/", 1)[0] + "/")';
const reader=R.once(oldReader,readerBefore,readerAfter),oldRP=H(oldReader),rp=H(reader),oldCP=H(oldController);
check("reader_exact_inverse",R.once(reader,readerAfter,readerBefore)===oldReader);
check("baseline_reader_pin",R.same(oldRP,I.baseline_reader_pin));
check("baseline_controller_pin",R.same(oldCP,I.baseline_controller_pin));
const pinFrame=pin=>' "git_origin_cache.py": '+JSON.stringify(pin,null,1).replace(/\n/g,"\n ");
const controllerBefore=pinFrame(oldRP),controllerAfter=pinFrame(rp),controller=R.once(oldController,controllerBefore,controllerAfter),cp=H(controller);
check("controller_exact_inverse",R.once(controller,controllerAfter,controllerBefore)===oldController);
check("controller_three_field_pin",controller.includes(controllerAfter)&&Object.keys(rp).sort().join(",")==="bytes,git_blob,sha256");
check("reader_exact_minus31_bytes",rp.bytes===oldRP.bytes-31);
check("controller_length_unchanged",cp.bytes===oldCP.bytes);
const oldBlocks=R.blocks(oldController),newBlocks=R.blocks(controller),rb=R.blocks(oldReader),rn=R.blocks(reader);
check("controller_callable_inventory",R.same(oldBlocks.list.map(x=>x.name),newBlocks.list.map(x=>x.name)));
for(let i=0;i<oldBlocks.list.length;i++)check("unchanged_controller_"+oldBlocks.list[i].name,oldBlocks.list[i].body===newBlocks.list[i].body);
check("reader_callable_inventory",R.same(rb.list.map(x=>x.name),rn.list.map(x=>x.name)));
check("reader_globals_exact",rb.preamble===rn.preamble);
for(let i=0;i<rb.list.length;i++)if(rb.list[i].name!=="ApiOriginCache")check("unchanged_reader_"+rb.list[i].name,rb.list[i].body===rn.list[i].body);
const oldClass=rb.list.find(x=>x.name==="ApiOriginCache").body,newClass=rn.list.find(x=>x.name==="ApiOriginCache").body;
check("reader_class_exact_one_frame",R.once(oldClass,readerBefore,readerAfter)===newClass);
const cm=reader.match(/^CACHE_PREFIX = ("[^"]+")$/m);
check("fixed_cache_prefix_present",!!cm);
const fixed=JSON.parse(cm[1]),expectedPrefix=fixed.slice(0,fixed.lastIndexOf("/"))+"/";
const binding=JSON.parse(B["ORIGIN_CACHE_BINDING.json"]),origin=binding.manifest_origin,manifestPin=oldContract.roles.origin_cache_manifest;
check("fixed_cache_and_binding_equal",fixed===p+"/origin-cache"&&binding.cache_prefix===fixed);
check("origin_manifest_actual_five_path",origin.path===p+"/GIT_ORIGIN_CACHE_MANIFEST.json");
check("snapshot_binding_unchanged",binding.snapshot_commit===I.snapshot_commit&&binding.snapshot_tree===I.snapshot_tree&&binding.snapshot_cache_tree===I.snapshot_cache_tree);
check("manifest_original_pin_preserved",["bytes","sha256","git_blob"].every(k=>origin[k]===manifestPin[k]));
check("guard_commit_conjunct_preserved",reader.includes('require(origin["commit"] == self.snapshot_commit\n'+readerAfter));
check("guard_pin_conjunct_preserved",reader.includes(readerAfter+'\n            and {key: origin[key] for key in ("bytes", "sha256", "git_blob")} == manifest_pin,'));
check("reader_binding_prefix_equality_preserved",reader.includes('require(self.binding["cache_prefix"] == CACHE_PREFIX'));

const canonical=v=>typeof v==="string"&&v.length>0&&!/[\0\\:\n\r]/.test(v)&&!v.startsWith("/")&&v.split("/").every(s=>s!==""&&s!=="."&&s!==".."&&s!==".git");
const model=(expected,o=origin,b=binding)=>b.cache_prefix===fixed&&o.commit===b.snapshot_commit&&canonical(o.path)&&o.path.startsWith(expected)&&["bytes","sha256","git_blob"].every(k=>o[k]===manifestPin[k]);
const oldPrefix="research/checkpoints/actual196-eight-exterior-native-preparation/";
const cases=[
{name:"measured_old_guard_rejects_actual_five_origin",prefix:oldPrefix,origin,expected:false},
{name:"current_guard_accepts_actual_five_origin",prefix:expectedPrefix,origin,expected:true},
{name:"current_guard_rejects_old_eight_origin",prefix:expectedPrefix,origin:{...origin,path:oldPrefix+"GIT_ORIGIN_CACHE_MANIFEST.json"},expected:false},
{name:"current_guard_rejects_sibling_prefix",prefix:expectedPrefix,origin:{...origin,path:p+"-other/GIT_ORIGIN_CACHE_MANIFEST.json"},expected:false},
{name:"current_guard_rejects_unrelated_prefix",prefix:expectedPrefix,origin:{...origin,path:"research/checkpoints/unrelated/GIT_ORIGIN_CACHE_MANIFEST.json"},expected:false},
{name:"current_guard_rejects_parent_traversal",prefix:expectedPrefix,origin:{...origin,path:p+"/../GIT_ORIGIN_CACHE_MANIFEST.json"},expected:false},
{name:"current_guard_rejects_absolute_path",prefix:expectedPrefix,origin:{...origin,path:"/"+origin.path},expected:false},
{name:"current_guard_rejects_wrong_snapshot_commit",prefix:expectedPrefix,origin:{...origin,commit:"0".repeat(40)},expected:false},
{name:"current_guard_rejects_wrong_bytes",prefix:expectedPrefix,origin:{...origin,bytes:origin.bytes+1},expected:false},
{name:"current_guard_rejects_wrong_sha256",prefix:expectedPrefix,origin:{...origin,sha256:"0".repeat(64)},expected:false},
{name:"current_guard_rejects_wrong_git_blob",prefix:expectedPrefix,origin:{...origin,git_blob:"0".repeat(40)},expected:false}
];
for(const c of cases){c.observed=model(c.prefix,c.origin);check(c.name,c.observed===c.expected);}
check("current_guard_rejects_changed_binding_prefix",!model(expectedPrefix,origin,{...binding,cache_prefix:oldPrefix+"origin-cache"}));
const scope=JSON.parse(I.parent_scope),oldScope=JSON.parse(B["scope.json"]);
check("scope_inactive_and_unbound",scope.status==="PREPARED_INACTIVE"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
check("scope_fixed_fields_exact",R.same(scope,oldScope));
check("fixed_five_full_fifteen_93",scope.targets.length===5&&scope.new_module_count===5&&scope.new_endpoint_count===5&&scope.new_native_stages===15&&scope.old_module_count===93);
check("no_failure_terminal_body",I.failure.original_terminal_body_included===false&&I.failure.receiving_method==="Root supplied immutable identity and diagnostic; no log body read");
check("failure_before_restoration_or_lean",I.failure.restoration_reached===false&&I.failure.native_stages_reached===false&&I.failure.native_accepted_modules===0);
check("actual_parent_leaf_bindings_complete",I.parent_bindings.length===I.protected_paths.length&&new Set(I.parent_bindings.map(x=>x.path)).size===I.parent_bindings.length);
for(const x of I.parent_bindings){const e=I.protected_paths.find(y=>y.path===x.path);check("retired_parent_"+x.path,!!e&&x.commit===I.actual_parent.sha&&x.leaf.type==="blob"&&x.leaf.mode==="100644"&&x.leaf.sha===e.git_blob&&x.leaf.size===e.bytes);}
check("cache_subtree_inherited_exact",I.parent_cache_binding.entry.type==="tree"&&I.parent_cache_binding.entry.sha===binding.snapshot_cache_tree);
const contract=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"]);
check("original_contract_24_roles",Object.keys(contract.roles).length===24);
for(const [role,pin] of Object.entries(contract.roles))check("baseline_role_"+role,I.parent_bindings.some(x=>x.path===pin.path&&x.leaf.sha===pin.git_blob&&x.leaf.size===pin.bytes));
contract.reviewed_commit=null;contract.source_identity_binding_pending=true;
contract.roles.origin_cache_adapter={path:p+"/git_origin_cache.py",...rp};
contract.roles.controller={path:p+"/prepare_five_union93_gate.py",...cp};
contract.actual_preceding_retirement=I.actual_parent.sha;
contract.current_approval=false;contract.current_root_control=null;contract.current_independent_control=null;contract.activation_base=null;
contract.measured_runtime_repair={kind:"manifest-origin-prefix-coupled-to-fixed-cache-prefix",historical_runtime_core:I.baseline_core.sha,failed_run:I.failure.run_id,failed_job:I.failure.job_id,actual_retirement:I.actual_parent.sha,reader_frame_count:1,controller_pin_frame_count:1,source_audit_changes:0,cache_entry_changes:0};
contract.review_requirements=[
"Authenticate the measured single prefix-guard frame and complete inverse.",
"Authenticate the controller embedded reader bytes/SHA256/Git row; every controller callable remains byte-identical.",
"Verify old-fails/current-passes/wrong-prefix-rejects static evidence, without original-terminal or Python/native execution.",
"Preserve all five source/audit/review identities, full public types,93 import-only providers,200 cache entries and resource/checker guards.",
"Authenticate the current24-role contract and actual inactive linear parent; historical controls do not approve this changed runtime.",
"Require fresh Root and independent controls before freeze, ref update or native dispatch."
];
contract.author_disclosure={runtime_repair_preparer:"Incoming",measured_failure_custodian:"Root",independent_runtime_reviewer:"R134",historical_controls:"Retained in ancestry; no historical check count is represented as a fresh current review."};
for(const [role,pin] of Object.entries(oldContract.roles))if(!["controller","origin_cache_adapter"].includes(role))check("unchanged_current_role_"+role,R.same(contract.roles[role],pin));
check("contract_runtime_guards_exact",["schema","required_report_schema","required_status","required_literals","required_positive_fields","required_nonempty_fields","freeze_fields","controls_required","distinct_reviewer_strings_required","target_descriptor_sha256"].every(k=>R.same(contract[k],oldContract[k])));

const readiness=JSON.parse(B["READINESS.json"]);
readiness.status="PREPARED_INACTIVE_PREFIX_REPAIR_CURRENT_IDENTITY_AND_CONTROLS_PENDING";
readiness.current_runtime_commit=null;readiness.source_identity_binding_pending=true;
readiness.actual_preceding_retirement=I.actual_parent.sha;readiness.measured_preflight_failure=I.failure;
readiness.current_root_control=null;readiness.current_independent_control=null;readiness.activation_base=null;
readiness.blockers=["Actual source identity binding and fresh Root/independent controls are required before activation."];
const frames=[{path:"git_origin_cache.py",before:readerBefore,after:readerAfter,before_pin:oldRP,after_pin:rp},{path:"prepare_five_union93_gate.py",before:controllerBefore,after:controllerAfter,before_pin:oldCP,after_pin:cp}];
files["git_origin_cache.py"]=reader;files["prepare_five_union93_gate.py"]=controller;
files["CONTROL_REVIEW_CONTRACT.json"]=J(contract);files["READINESS.json"]=J(readiness);
files["CURRENT_REVISION.json"]=J({schema:"p196-five-current-runtime-revision-v1",status:"PREFIX_REPAIR_PREPARED_INACTIVE",actual_core:null,source_identity_binding_pending:true,actual_preceding_retirement:I.actual_parent.sha,historical_core:I.baseline_core.sha,historical_author_final:I.baseline_author_final.sha,current_evidence_prefix:rel,source_audit_changes:0,cache_entry_changes:0,historical_documents:["CONTROL_DELTA.json","FUNCTION_BINDINGS.json","AUTHOR_CHECKS.json","CORE_BINDING.json","PUBLICATION_READBACK.json"],qualification:"The prior preparation documents retain their actual historical identities. This revision's exact delta, checks and current binding identify the changed runtime. No old approval or native acceptance is reused."});
files[rel+"EXACT_DELTA.json"]=J({schema:"p196-five-prefix-repair-exact-delta-v1",frames,whole_program_inverse_verified:true,reader_body_changes:1,controller_callable_changes:0,scope_changes:0,source_audit_changes:0,provider_changes:0,cache_entry_changes:0,workflow_changes:0});
files[rel+"FUNCTION_BINDINGS.json"]=J({schema:"p196-five-prefix-repair-function-bindings-v1",controller_before:oldCP,controller_after:cp,unchanged_controller_blocks:oldBlocks.list.map(x=>({name:x.name,...H(x.body)})),reader_before:oldRP,reader_after:rp,reader_api_class_before:H(oldClass),reader_api_class_after:H(newClass),unchanged_reader_blocks:rb.list.filter(x=>x.name!=="ApiOriginCache").map(x=>({name:x.name,...H(x.body)})),strict_native_stage_unchanged:true,resource_limits_unchanged:true,base91_plus_git2_restoration_unchanged:true});
files[rel+"BOUNDARY_CASES.json"]=J({schema:"p196-five-prefix-repair-boundary-model-v1",qualification:"Pure-JS string/identity/pin boundary model tied to the exact Python guard frame; not Python or native execution.",fixed_cache_prefix:fixed,derived_manifest_prefix:expectedPrefix,cases,binding_prefix_mutation_rejected:true});
files[rel+"PROVENANCE.json"]=J({schema:"p196-five-prefix-repair-provenance-v1",baseline_core:I.baseline_core,baseline_author_final:I.baseline_author_final,actual_inactive_parent:I.actual_parent,failure:I.failure,parent_runtime_prefix_binding:I.parent_prefix_binding,parent_cache_binding:I.parent_cache_binding,protected_parent_leaves:I.parent_bindings,prior_controls_current_approval:false,original_terminal_body_included:false,author_original_requests:0,author_parser_invocations:0,author_python_native_executions:0,ref_mutations:0});
files[rel+"CONSTRUCTION_QUALIFICATION.json"]=J(I.construction_qualification);
files[rel+"ARGUMENT.md"]="# Measured FIVE snapshot-prefix repair\n\nThe failed preflight compared the current FIVE manifest origin against a stale EIGHT prefix. The cache prefix and actual snapshot were already FIVE. The repair changes that single rejecting prefix argument to the parent directory of the fixed CACHE_PREFIX constant. The binding equality, canonical relative-path check, actual snapshot commit equality, complete manifest pins, published tree path, current cache subtree and all later address checks remain exact.\n\nThe controller changes only its embedded reader pin. Every controller callable, all strict native stages, resource limits, five Lean/audit/review identities,93 import-only provider identities,200 cached entries, workflow and restoration programs remain unchanged. The failure is recorded from Root's supplied metadata; no terminal or archive body was acquired or parsed here.\n\nThe saved JavaScript reproducer constructs the exact two runtime frames and current24-role contract. It checks both whole-program inverses and old-fails/current-passes/wrong-prefix-rejects cases. The model is static boundary evidence, not Python/native execution. Fresh current controls and actual Root activation remain required.\n";
const report={schema:"p196-five-prefix-repair-author-checks-v1",status:"PASS_STATIC_PREFIX_REPAIR_NATIVE_PENDING",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,controller_callable_changes:0,reader_frame_count:1,controller_pin_frame_count:1,boundary_cases:cases.length+1,original_terminal_requests:0,original_log_reads:0,original_parser_invocations:0,python_or_lean_executions:0,native_dispatches:0,ref_mutations:0};
files[rel+"AUTHOR_CHECKS.json"]=J(report);
return {files,report,contract,frames};
}
