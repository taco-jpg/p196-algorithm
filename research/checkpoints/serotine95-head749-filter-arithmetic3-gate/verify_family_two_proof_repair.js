function verifyFiniteCopyGateRetry(input,built,pin,canonicalJson,diffJson,applyJsonDelta,files,baselineReviews,activeWorkflowAbsent){
 const checks=[];const check=(name,pass)=>checks.push({name,pass:Boolean(pass)});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const old=input.baselineController,now=built.controller,scope=built.scope;
 const originalRegions=s=>{const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return m.map((x,i)=>({name:x[1],text:s.slice(x.index,i+1<m.length?m[i+1].index:s.length)}));};
 const oldRegions=originalRegions(old),newRegions=originalRegions(now);
 check("baseline_controller_git_exact",pin(old).git_blob==="51819f25c4749112f00210118f7819162a35393c");
 check("baseline_descriptor_canonicalization_exact",pin(canonicalJson(input.baselineScope.targets)).sha256==="19cd189a8fa7ffdf8e9527e846affe833de5db82b44a69ab30710ce364b35d02");
 check("new_descriptor_canonicalization_exact",pin(canonicalJson(scope.targets)).sha256===built.descriptor);
 check("one_controller_substitution_forward",old.replace(built.controllerEdit.before,built.controllerEdit.after)===now);
 check("one_controller_substitution_inverse",now.replace(built.controllerEdit.after,built.controllerEdit.before)===old);
 check("all_controller_bytes_from_first_function_unchanged",old.slice(old.indexOf("\ndef sha("))===now.slice(now.indexOf("\ndef sha(")));
 check("all_27_executable_region_names_unchanged",oldRegions.length===27&&equal(oldRegions.map(x=>x.name),newRegions.map(x=>x.name)));
 for(let i=0;i<oldRegions.length;i++)check("byte_identical_controller_region_"+oldRegions[i].name,oldRegions[i].text===newRegions[i].text);
 const oldClass=oldRegions.find(x=>x.name==="NativeGate").text,newClass=newRegions.find(x=>x.name==="NativeGate").text;
 const methods=s=>{const m=[...s.matchAll(/^    def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)];return m.map((x,i)=>({name:x[1],text:s.slice(x.index,i+1<m.length?m[i+1].index:s.length)}));};
 const oldMethods=methods(oldClass),newMethods=methods(newClass);
 check("same_seven_native_methods",oldMethods.length===7&&equal(oldMethods.map(x=>x.name),newMethods.map(x=>x.name)));
 for(let i=0;i<oldMethods.length;i++)check("byte_identical_native_method_"+oldMethods[i].name,oldMethods[i].text===newMethods[i].text);
 const scopeDelta=diffJson(input.baselineScope,scope);
 const allowed=["status","source_commit","activation_base","root_control_review","independent_control_review","targets.0.source_origin_commit","targets.0.source_origin_path","targets.0.source_bytes","targets.0.source_sha256","targets.0.source_git_blob","targets.0.original_source_review.commit","targets.0.original_source_review.path","targets.0.original_source_review.bytes","targets.0.original_source_review.sha256","targets.0.original_source_review.git_blob"];
 check("exact_fifteen_scope_changes",equal(scopeDelta.map(x=>x.path.join(".")),allowed));
 check("scope_forward_inverse_exact",equal(applyJsonDelta(input.baselineScope,scopeDelta),scope)&&equal(applyJsonDelta(scope,scopeDelta,true),input.baselineScope));
 const contractDelta=diffJson(input.baselineContract,built.contract);
 check("exact_five_contract_changes",equal(contractDelta.map(x=>x.path.join(".")),["reviewed_commit","target_descriptor_sha256","roles.controller.sha256","roles.controller.git_blob","source_snapshot"]));
 check("contract_forward_inverse_exact",equal(applyJsonDelta(input.baselineContract,contractDelta),built.contract)&&equal(applyJsonDelta(built.contract,contractDelta,true),input.baselineContract));
 check("scope_unfrozen",scope.status==="UNFROZEN");
 for(const key of ["source_commit","activation_base","root_control_review","independent_control_review"])check("cleared_scope_"+key,scope[key]===null);
 check("same_module_endpoint_old_stage_counts",scope.new_module_count===2&&scope.new_endpoint_count===2&&scope.old_module_count===2&&scope.new_native_stages===6);
 for(const key of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"])check("zero_"+key,scope[key]===0);
 check("canonical_verifier_not_invoked",scope.canonical_verifier_invoked===false);
 check("original_seven_byte_intake_complete",scope.seven_ancestor_original_bytes_ready===true);
 check("family_target_completely_unchanged",equal(scope.targets[1],input.baselineScope.targets[1]));
 check("copy_audit_all_fields_unchanged",Object.keys(scope.targets[0]).filter(k=>k.startsWith("audit")).every(k=>equal(scope.targets[0][k],input.baselineScope.targets[0][k])));
 check("no_active_workflow_in_baseline",activeWorkflowAbsent);
 check("all_prepared_paths_inside_checkpoint",built.files.every(x=>x.path.startsWith(input.prefix+"/")));
 check("no_active_workflow_added",built.files.every(x=>!x.path.startsWith(".github/workflows/")));
 check("strict_compiler_flags_preserved",now.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 check("same_memory_cpu_time_caps",now.includes("CAP=8*1024**3\nBUDGET=1200")&&now.includes('assert len(os.sched_getaffinity(0))==1'));
 check("same_official_checker_identity",old.match(/^VERIFIER_SHA=.*$/m)[0]===now.match(/^VERIFIER_SHA=.*$/m)[0]);
 check("same_adapter_pin_and_byte_length",old.match(/^ADAPTER_SHA=.*$/m)[0]===now.match(/^ADAPTER_SHA=.*$/m)[0]&&old.match(/^ADAPTER_BYTES=.*$/m)[0]===now.match(/^ADAPTER_BYTES=.*$/m)[0]);
 check("same_original_input_pin_dictionary",old.slice(old.indexOf("INPUT_PINS="),old.indexOf("\nCONTROL_PATHS="))===now.slice(now.indexOf("INPUT_PINS="),now.indexOf("\nCONTROL_PATHS=")));
 for(const [role,binding] of Object.entries(built.contract.roles)){
   const text=role==="controller"?now:files[binding.path.slice(input.prefix.length+1)];
   check("role_full_pin_"+role,text!==undefined&&pin(text).bytes===binding.bytes&&pin(text).sha256===binding.sha256&&pin(text).git_blob===binding.git_blob);
 }
 for(const role of Object.keys(built.contract.roles).filter(x=>x!=="controller"))check("unchanged_role_binding_"+role,equal(built.contract.roles[role],input.baselineContract.roles[role]));
 for(const [i,target] of scope.targets.entries()){
   const source=i===0?input.source:files[target.source_path.slice(input.prefix.length+1)];
   const audit=files[target.audit_path.slice(input.prefix.length+1)];
   const review=JSON.parse(i===0?input.reviewText:files[target.original_source_review.local_file]);
   for(const [role,text] of [["source",source],["audit",audit]]){
     const p=pin(text),r=review[role];
     check("target_"+i+"_"+role+"_origin_binding",r.commit===target[role+"_origin_commit"]&&r.path===target[role+"_origin_path"]);
     check("target_"+i+"_"+role+"_complete_bytes",p.bytes===target[role+"_bytes"]&&p.sha256===target[role+"_sha256"]&&p.git_blob===target[role+"_git_blob"]);
     check("target_"+i+"_"+role+"_review_pins",r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob);
   }
   check("target_"+i+"_genuine_review_schema_status",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING");
   check("target_"+i+"_genuine_review_module_commit_endpoints",review.module===target.module&&review.reviewed_commit===target.source_origin_commit&&equal(review.endpoints,target.endpoints));
   check("target_"+i+"_review_no_blocker_no_native_acceptance",review.blockers.length===0&&review.checks_failed===0&&review.native_acceptance===false);
   const publicTypes={};for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))publicTypes[target.module+"."+m[1]]=source.slice(m.index+m[0].length,source.indexOf(":=",m.index)).trim();
   const expanded={};const examples=[...audit.matchAll(/^example\b/gm)];for(let j=0;j<examples.length;j++)expanded[target.endpoints[j]]=audit.slice(examples[j].index+examples[j][0].length,audit.indexOf(":=",examples[j].index)).trim();
   check("target_"+i+"_full_types_match_public_audit_review",equal(publicTypes,expanded)&&equal(publicTypes,review.full_public_types)&&equal(expanded,review.full_expanded_types)&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
 }
 for(const [role,review] of Object.entries(baselineReviews)){
   check("genuine_baseline_"+role+"_control_pass",review.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&review.reviewed_commit==="95f3bc3713750171978e18c3403fcc0df1e4a08d"&&review.checks_failed===0&&review.blockers.length===0);
   check("genuine_baseline_"+role+"_controller_matches_retired_actual",review.controller.sha256===pin(old).sha256&&review.controller.git_blob===pin(old).git_blob);
 }
 check("new_review_genuine_origin_exact",input.reviewOrigin.commit==="daab73d392a32e3bc201b892ad4922779ec8df75"&&pin(input.reviewText).git_blob==="dc5c74c665d3b037cc717b233ba28494a9ae183f");
 check("original_copy_audit_origin_retained",scope.targets[0].audit_origin_commit==="90c07af04949d1f9283fc5f08260e393c5472244");
 check("both_target_sources_exact_reviewed_origins",scope.target_sources_unchanged===true&&scope.targets.every(x=>x.source_or_audit_edited===false));
 check("control_contract_unchanged_acceptance_schema",built.contract.required_schema==="p196-r134-finite-copy-unbounded-family-control-review-v1"&&built.contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 return{schema:"p196-finite-copy-two-proof-repair-gate-static-checks-v1",status:"INACTIVE_PREPARATION_STATIC_PASS_NATIVE_PENDING",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_calls:0,original_log_requests:0,original_payload_requests:0,accepted_proof_reexecutions:0,qualification:"These checks compare complete source/control bytes, genuine existing review bindings and reversible metadata changes. No controller, restoration helper, compiler, checker or accepted proof is invoked."};
}
