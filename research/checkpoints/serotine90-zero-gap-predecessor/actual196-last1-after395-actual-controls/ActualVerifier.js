/* Source-only actual-data verifier template. No I/O, native execution, archive acquisition,
   synthetic receipts, or host-schema inference. The caller must authenticate external_expected
   from the actual future host and its original log before invoking this function. */
function verifyActual196LastOneActual(input, U) {
  const require = (v, m) => { if (!v) throw Error(m); };
  const own = (o, k) => Object.prototype.hasOwnProperty.call(o, k);
  const obj = v => v && typeof v === "object" && !Array.isArray(v);
  const same = (a, b, m) => require(U.equalLosslessValues(a, b), m);
  const keys = (a, expected, m) => same(Object.keys(a).sort(), [...expected].sort(), m);
  const checks = [];
  const pass = name => checks.push(name);
  const hex40 = v => typeof v === "string" && /^[0-9a-f]{40}$/.test(v);
  const pin = r => {
    require(obj(r) && Number.isSafeInteger(r.bytes) && r.bytes >= 0 &&
      typeof r.sha256 === "string" && /^[0-9a-f]{64}$/.test(r.sha256), "Invalid byte record");
    const git = r.git_blob || r.computed_git_blob;
    require(hex40(git), "Byte record lacks exact Git identity");
    if (r.git_blob && r.computed_git_blob) require(r.git_blob === r.computed_git_blob, "Conflicting Git aliases");
    return {bytes:r.bytes, sha256:r.sha256, computed_git_blob:git};
  };
  const pinned = (actual, expected, label) => U.assertIdentity(pin(actual), pin(expected), label);
  const safeAbs = (p, label) => require(typeof p === "string" && p.startsWith("/") &&
    !p.endsWith("/") && !p.includes("\\") && p.split("/").slice(1).every(x => x && x !== "." && x !== ".."),
    "Unbound/unsafe absolute " + label);
  const hashText = (body, record, label) => {
    require(typeof body === "string", "Missing original text: " + label);
    U.assertIdentity(U.rawIdentity(U.utf8Encode(body, U.LIMITS.logical_record_bytes)), pin(record), label);
    return U.parseLosslessJSON(body);
  };
  const numericLexeme = x => {
    if (typeof x === "number") {
      require(Number.isSafeInteger(x) && !Object.is(x, -0), "Untagged rounded numeric value");
      return String(x);
    }
    require(obj(x) && typeof x[U.NUMBER_TAG] === "string" && typeof x.source === "string", "Missing lossless number token");
    return x.source;
  };
  const ratio = x => {
    const text = numericLexeme(x);
    require(text.length <= 128, "Timing token exceeds bounded verifier format");
    const m = /^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(text);
    require(m, "Invalid timing token");
    const exponent = Number(m[4] || "0") - (m[3] || "").length;
    require(Number.isSafeInteger(exponent) && Math.abs(exponent) <= 128, "Timing exponent bound");
    let n = BigInt(m[2] + (m[3] || ""));
    if (m[1]) n = -n;
    return exponent >= 0 ? [n * 10n ** BigInt(exponent), 1n] : [n, 10n ** BigInt(-exponent)];
  };
  const cmp = (a, b) => { const x=ratio(a),y=ratio(b),d=x[0]*y[1]-y[0]*x[1]; return d<0n?-1:d>0n?1:0; };
  const between = (x, lo, hi, label, strictLo=false, strictHi=false) =>
    require((strictLo ? cmp(x,lo)>0 : cmp(x,lo)>=0) && (strictHi ? cmp(x,hi)<0 : cmp(x,hi)<=0),
      "Numeric bound: " + label);
  const fingerprint = (r, label, maximum=536870912) => {
    keys(r, ["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"], label+" fingerprint fields");
    pin(r);
    require(r.bytes === r.size && r.bytes <= maximum, label+" size");
    for (const k of ["device","inode","mode","size","mtime_ns","ctime_ns","links"])
      require(/^\d+$/.test(numericLexeme(r[k])), label+" nonnegative exact "+k);
    require(Number.isSafeInteger(r.mode) && (r.mode & 0o170000) === 0o100000, label+" regular mode");
    return r;
  };
  require(obj(input)&&input.schema==="p196-actual196-last1-after395-actual-input-v1","Wrong actual196 last1 actual input schema");
  require(obj(input.fixed_scope),"Missing fixed actual196 last1 scope");
  pinned(input.fixed_scope.record,{"bytes":49376,"computed_git_blob":"63e313bab947d0d8f40047ca36205fc5c691e192","sha256":"51817e573b1776dde2ef67752ff66b17af363d24ed28471c49140488b8dc5dfd"},"Fixed accepted395 actual196 scope");
  const scope=hashText(input.fixed_scope.body,input.fixed_scope.record,"Fixed actual196 scope").value;
  const targets=scope.targets,f=scope.foundation,fa=scope.foundation_authority,parent395=scope.parent395;
  const accepted395=readActual196FixedAccepted395Authority(input,U);
  const projection=records=>Object.fromEntries(Object.entries(records).map(([path,r])=>[path,pin(r)]));
  require(scope.schema==="p196-actual196-last1-after395-spec-v1"&&scope.status==="INACTIVE_SOURCE_ONLY_ACCEPTED395_AND_REPAIRED_LAST1_BOUND"&&targets.length===1,"Exact source-only last1 component");
  same(targets,accepted395.handoff.targets,"Literal repaired full5 handoff target");
  same(scope.counts,{"fresh_modules":1,"new_full_endpoints":1,"explicit_arguments":5,"source_compiles":1,"same_object_replays":1,"full_audit_files":1,"native_stages":3,"retained_parent_objects":3,"retained_parent_context_files":8,"new_fixed_source_audit_files":2,"initial_context_objects":3,"initial_context_files":10,"final_context_objects":4,"final_context_files":11,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"primary_explicit_arguments":5,"supplemental_explicit_arguments":0,"full_audit_examples":1},"Exact one full5 triple and3/8 to3/10 to4/11");
  same(scope.infrastructure,[],"No new infrastructure");
  same(scope.source_control.logical_module_prior_attempts,[1],"One genuine prior logical actual196 failed compile");
  same(scope.source_control.selected_source_native_attempts,[0],"Exact repaired source bytes unattempted");
  require(scope.future_current_execution===null&&scope.future_carrier_authority===null&&scope.future_direct_input_validation===null&&scope.future_parent_authority===null,"Source scope invents no future current data");
  require(f.module==="P196.Foundations.LychrelDigitSums"&&pin(f.source).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&pin(f.object).computed_git_blob==="63f80c5d3211e3835241337b7622593246519fb3","Exact accepted Foundation pair remains retained");
  require(parent395.state==="ROOT_AND_PEER_ADMITTED_ACCEPTED395_THREE_OBJECTS_EIGHT_FILES"&&parent395.future_physical_carrier_equality_to_historical395===false,"Historical mathematical parent is separate from current physical carrier");
  same(parent395.execution,accepted395.root.execution,"Fixed original395 execution");
  pinned(parent395.root_adoption_record,accepted395.historicalAuthorityRecord,"Scope exact Root395 adoption");
  pinned(parent395.root_prefix_record,accepted395.root.root_partial_admission,"Scope complete historical Root395 partial decision");
  pinned(parent395.independent_review_record,accepted395.historicalPeerRecord,"Scope exact independent395 review");
  pinned(parent395.original_stage03_record,accepted395.originalStage03Record,"Scope exact completed395 audit");
  same(projection(parent395.accepted_context),accepted395.acceptedContext,"Scope exact admitted eight-file byte projection");
  same(parent395.excluded_uncompiled_context_paths,accepted395.excludedUncompiledPaths,"Scope exact excluded old wrapper source/audit");
  same(parent395.accepted_generic_module,accepted395.root.module,"Scope accepted generic module");
  same(parent395.accepted_generic_endpoints,accepted395.root.full_endpoints,"Scope full accepted generic endpoints");
  same(parent395.accepted_generic_statements,accepted395.root.full_statements,"Scope full accepted generic public statements");
  same(parent395.historical_primary_artifact,accepted395.root.current_primary_artifact,"Historical395 artifact remains separate provenance");
  pinned(parent395.historical_primary_binding_record,accepted395.root.current_primary_binding,"Historical395 inventory identity");
  require(pin(parent395.failed_wrapper_source).computed_git_blob==="3f403e842587902872ffb61583aad0b5845b1b0e","Original failed wrapper source retained as history");
  require(pin(parent395.exact_runtime_zip_record).computed_git_blob==="8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68"&&parent395.exact_runtime_zip_record.sha256===scope.runtime.zip_sha256&&parent395.exact_runtime_zip_record.bytes<=scope.runtime.zip_max_bytes,"Exact retained approved R95 runtime");
  for(const[path,r]of Object.entries(scope.foundation_context))pinned(parent395.accepted_context[path],r,"Retained Foundation byte identity "+path);
  const acceptedParentModules=Object.keys(parent395.accepted_context).filter(path=>path.endsWith(".olean")).map(path=>path.slice(0,-6).replace(/\//g,"."));
  require(acceptedParentModules.length===3,"Only three accepted project objects");
  same(scope.dependency_closure.retained_modules,acceptedParentModules,"Exact retained dependency module list");
  for(const row of targets){
    require(!acceptedParentModules.includes(row.module),"Accepted module cannot be a fresh target");
    same(row.imports,[parent395.accepted_generic_module],"Only direct accepted generic dependency");
    same(row.source_axiom_endpoints,row.endpoints,"Complete current source endpoint queried");
    same(row.audit_axiom_endpoints,row.endpoints,"Complete current imported endpoint queried");
    require(row.audit_examples===1&&row.audit_example_arities.length===1&&row.audit_example_arities[0]===5&&row.supplemental_statements.length===0&&row.supplemental_explicit_arguments===0,"One full5 caller without supplemental expansion");
    require(row.prior_native_attempts===0&&row.selected_source_native_attempts===0&&row.source_native_acceptance===null,"Literal handoff exact-source attempt fields remain distinct from logical prior1");
    pinned(scope.fixed_input_files.find(x=>x.path===row.source.path),row.source,"Exact selected source input");
    pinned(scope.fixed_input_files.find(x=>x.path===row.audit.path),row.audit,"Exact complete imported audit input");
  }
  same(scope.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Unchanged allowed standard axioms");
  require(scope.direct_input_paths.length===13&&new Set(scope.direct_input_paths).size===13,"Exactly direct13 inputs");
  same(scope.direct_input_paths,["context/P196/Foundations/LychrelDigitSums.lean","context/P196/Foundations/LychrelDigitSums.olean","context/P196/Direct196Nongrowth/GroupThreeXPrefixPredecessor.lean","context/P196/Direct196Nongrowth/GroupThreeXPrefixPredecessor.olean","context/ImportedAudits/Ancestry01.lean","context/P196/Direct196Nongrowth/GroupThreeXWholeWordPredecessorObstruction.lean","context/P196/Direct196Nongrowth/GroupThreeXWholeWordPredecessorObstruction.olean","context/ImportedAudits/Ancestry02.lean","authority/root-adoption.original.json","authority/root-prefix.original.json","authority/independent-review.original.json","authority/stage03.original.json","authority/host-accepted395-input-validation.json"],"Literal direct accepted395 input path set");
  for(const name of accepted395.checks)pass(name);
  const prior=scope.prior_native_costs,budget=scope.native_group_caps;
  same(budget,accepted395.caps,"Unchanged cumulative1200 group caps");
  same(prior,accepted395.prior,"Exact conservative ancestry4/231/157 charge");
  require(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1&&scope.limits.default_stack_unchanged===true,"Unchanged strict runtime limits");
  const availableGroupWall=budget.wall_seconds-prior.wall_seconds,availableGroupCPU=budget.cpu_seconds-prior.cpu_seconds;
  require(availableGroupWall===969&&availableGroupCPU===1043&&scope.full28_native_costs_included===false,"No cumulative budget reset or full28 cost transfer");
  same(accepted395.originalAttempt.prior_native_history,scope.retry_history,"Historical378 provenance remains literal");
  same(accepted395.originalAttempt.current_retry_native_history,scope.retry_history385,"Historical385 provenance remains literal");
  same(accepted395.originalAttempt.continuation391_native_history,scope.retry_history391,"Historical391 provenance remains literal");
  const history395=scope.retry_history395;
  require(history395.state==="GENUINE395_GENERIC_TRIPLE_ADMITTED_ACTUAL196_COMPILE_FAILED_NO_WRAPPER_ADMISSION","Distinct additive395 failed-wrapper history");
  same(history395.execution,parent395.execution,"Additive395 original execution");
  pinned(history395.root_adoption_record,parent395.root_adoption_record,"Additive395 Root");
  pinned(history395.root_prefix_record,parent395.root_prefix_record,"Additive395 historical scoped Root decision");
  pinned(history395.independent_review_record,parent395.independent_review_record,"Additive395 independent review");
  same(history395.measured_cost_lexemes,accepted395.peer.current_measured_cost_lexemes,"Exact395 original decimal lexemes");
  same(history395.previous_charge,accepted395.peer.previous_conservative_debit,"Additive previous3/201/152");
  same(history395.current_charge,accepted395.peer.current_conservative_debit,"Additive positive395 ceilings30/5");
  same(history395.cumulative_charge,prior,"Cumulative4/231/157");
  same(history395.remaining_budget,accepted395.remaining,"Remaining969/1043");
  require(history395.charged_integers_are_measurements===false&&history395.method==="EXACT_POSITIVE_DECIMAL_CEILING"&&history395.accepted_generic_native_reruns===0&&history395.failed_wrapper_object_installed===false,"No measured-charge relabeling, accepted rerun or failed object admission");
  const checkPriorReceipt=(r,label)=>{
    same(r.native_group_caps,budget,label+" exact cumulative caps");
    same(r.prior_native_costs,prior,label+" exact conservative prior");
    same(r.prior_native_history,scope.retry_history,label+" original378 history");
    same(r.current_retry_native_history,scope.retry_history385,label+" original385 history");
    same(r.continuation391_native_history,scope.retry_history391,label+" distinct391 history");
    same(r.continuation395_native_history,history395,label+" distinct395 history");
    same(r.logical_module_prior_attempts,[1],label+" genuine logical wrapper prior attempt");
    same(r.selected_source_native_attempts,[0],label+" selected repaired bytes unattempted");
    require(r.full28_native_costs_included===false,label+" excludes unrelated full28 costs");
  };
  const checkCosts=(r,label,atAcceptance)=>{
    keys(r,["prior_wall_seconds","prior_cpu_seconds","current_wall_seconds","current_measured_child_cpu_seconds","wall_cap_seconds","cpu_cap_seconds"],label+" actual cost fields");
    require(r.prior_wall_seconds===231&&r.prior_cpu_seconds===157&&r.wall_cap_seconds===1200&&r.cpu_cap_seconds===1200,label+" prior-inclusive caps");
    require(cmp(r.current_wall_seconds,0)>=0&&cmp(r.current_measured_child_cpu_seconds,0)>=0,label+" nonnegative measured costs");
    if(atAcceptance){between(r.current_wall_seconds,0,availableGroupWall,label+" acceptance wall within1200",false,true);between(r.current_measured_child_cpu_seconds,0,availableGroupCPU,label+" child CPU within1200",false,true);}
  };
  pass("Original378/385/391 history is literal; distinct395 adds conservative30/5 once to4/231/157");
  require(obj(input.fixed_binding_template),"Missing exact inactive last1 template");
  pinned(input.fixed_binding_template.record,{"bytes":1492,"computed_git_blob":"a491117bd2acd4dbc62238e81d1560a3e3038174","sha256":"838f858f4e6582e6a184fc286f959ad563c9ff57803637806963830c733acf52"},"Fixed actual196 inactive template");
  const inactive=hashText(input.fixed_binding_template.body,input.fixed_binding_template.record,"Fixed actual196 template").value;
  require(inactive.state==="INACTIVE_SOURCE_ONLY_ACCEPTED395_BOUND_NO_CURRENT_EXECUTION","Literal inactive source state");
  const selectedControllerRecord={"bytes":32506,"computed_git_blob":"1abc9365ef175eaecf4037e65558a28f0d5900c7","sha256":"9ebd17d4428e83424a0fe9ea8420ff8a2a2284f824b6a08efc0eda3bc6b25165"};
  const e=input.external_expected;
  require(obj(e),"Missing mandatory externally authenticated current host/execution/input authority");
  keys(e,["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","host_input_validation_original","current_carrier_expected","materialization_paths","raw_file_records"],"Exact22 external current slots");
  for(const k of ["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record"])pin(e[k]);
  for(const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])require(hex40(e[k]),"Unbound external "+k);
  for(const k of ["run_id","job_id"])require(Number.isSafeInteger(e[k])&&e[k]>0,"Unbound external "+k);
  require(e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Unbound current attempt/terminal outcome");
  require(e.run_id!==accepted395.root.execution.run_id&&e.job_id!==accepted395.root.execution.job_id&&e.source_commit!==accepted395.root.execution.source_commit,"Original395 cannot be current actual196 execution");
  for(const k of ["workflow_name","job_name","os_defpath"])require(typeof e[k]==="string"&&e[k].length>0,"Unbound external "+k);
  safeAbs(e.runner_temp,"runner_temp");
  require(obj(e.component_binding_original)&&obj(e.host_input_validation_original),"Both genuine current binding and input-validation originals required");
  const binding=hashText(e.component_binding_original.body,e.component_binding_original.record,"Original current component binding").value;
  const validation=hashText(e.host_input_validation_original.body,e.host_input_validation_original.record,"Original accepted395 input-validation receipt").value;
  const execution=["source_commit","base_commit","run_id","job_id","attempt"];
  const currentExecution=Object.fromEntries(execution.map(k=>[k,e[k]]));
  for(const k of [...execution,"workflow_name","job_name"])same(binding[k],e[k],"Current binding/external "+k);
  require(binding.schema==="p196-actual196-last1-after395-run-binding-v1"&&binding.state==="ROOT_BOUND_AUTHENTICATED_ACCEPTED395_FOR_ACTUAL196_LAST_ONE"&&binding.supplier_mode==="RESTORE_THREE_ACCEPTED395_OBJECTS_BUILD_ACTUAL196_ONLY","Inactive or wrong actual196 binding");
  require(binding.provider_requests_by_component===0&&binding.accepted_dependency_native_runs===0&&binding.current_native_prior_attempts===4,"No provider or accepted-dependency native work; cumulative four prior attempts");
  same(binding.root_input_review,e.host_source_review,"Root current host-source review");
  same(binding.current_host_source_review,e.host_source_review,"Same reviewed current host source");
  pinned(binding.controller_record,selectedControllerRecord,"Exact selected actual196 controller");
  pinned(binding.scope_record,input.fixed_scope.record,"Exact selected actual196 scope");
  pinned(binding.root_parent_admission_record,accepted395.historicalAuthorityRecord,"Exact Root395 authority in current binding");
  pinned(binding.independent_parent_review_record,accepted395.historicalPeerRecord,"Exact peer395 authority in current binding");
  keys(binding,["schema","state","supplier_mode","controller_record","scope_record","source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","host_input_validation_record","root_parent_admission_record","independent_parent_review_record","provider_requests_by_component","accepted_dependency_native_runs","current_native_prior_attempts"],"Exact24 native binding fields");
  keys(inactive,Object.keys(binding),"Inactive template and current binding field set");
  const dynamic=new Set(Object.keys(inactive).filter(k=>inactive[k]===null));dynamic.add("state");
  for(const k of Object.keys(inactive))if(!dynamic.has(k))same(binding[k],inactive[k],"Literal inactive-template field "+k);
  require(obj(e.materialization_paths),"Missing externally authenticated materialization paths");
  keys(e.materialization_paths,["input_root","runtime_root","whole_current_carrier_custody"],"Exact three external local paths");
  for(const k of Object.keys(e.materialization_paths)){
    safeAbs(e.materialization_paths[k],k);same(binding[k],e.materialization_paths[k],"Actual current materialization "+k);
    require(binding[k].startsWith(e.runner_temp+"/"),"Materialization outside owned runner storage "+k);
  }
  const mpaths=Object.values(e.materialization_paths);
  require(new Set(mpaths).size===3,"Distinct input/runtime/carrier paths");
  for(const left of mpaths)for(const right of mpaths)if(left!==right)require(!left.startsWith(right+"/"),"Input/runtime/whole carrier paths must not overlap");
  require(!binding.whole_current_carrier_custody.startsWith(e.runner_temp+"/"+scope.paths.work_directory+"/"),"Whole current carrier cannot be inside mutable native work");
  pinned(binding.current_carrier_record,e.current_carrier_expected,"Externally authenticated future physical whole carrier");
  require(binding.current_carrier_record.bytes>0&&binding.current_carrier_record.bytes<=scope.limits.carrier_max_bytes,"Finite whole current carrier bound");
  pinned(e.host_input_validation_original.record,binding.host_input_validation_record,"Whole separate exported input validation equals native binding");
  require(pin(e.host_input_validation_original.record).bytes>0&&pin(e.host_input_validation_original.record).bytes<=scope.limits.small_input_bytes,"Bounded complete current input receipt");
  keys(validation,["schema","status","current_execution","parent_execution","accepted395_execution","current_carrier_record","primary_binding_record","parent_custody_validation_record","root_parent_admission_record","root_prefix_review_record","independent_parent_review_record","original_stage03_record","original_stage03_context","accepted_context","accepted_context_objects","accepted_context_files","excluded_uncompiled_context_paths","exact_runtime_zip_record","runtime_materialization_record","runtime_manifest_sha256","runtime_regular_file_count","input_file_count","all_current_carrier_members_authenticated","all_accepted_context_members_authenticated","original_stage03_context_preserved","failed_wrapper_object_installed","ancestry_prior_native_costs","full28_native_costs_included","full28_target_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","historical_archive_endpoint_requests","provider_requests_by_native_component","native_processes_by_reader","native_acceptance_claimed"],"Exact37 direct accepted395 input-validation fields");
  require(validation.schema==="p196-actual196-last1-accepted395-input-validation-v1"&&validation.status==="AUTHENTICATED_ACCEPTED395_CONTEXT_3_OBJECTS_8_FILES_FOR_LAST1","Literal direct accepted395 input-validation schema/status");
  keys(validation.current_execution,execution,"Exact current input-validation execution fields");
  for(const k of execution)same(validation.current_execution[k],e[k],"Current receipt/external execution "+k);
  same(validation.accepted395_execution,accepted395.root.execution,"Historical accepted395 execution remains distinct from physical future parent");
  keys(validation.parent_execution,[...execution,"terminal_conclusion"],"Complete separately authenticated physical parent execution");
  for(const k of ["source_commit","base_commit"])require(hex40(validation.parent_execution[k]),"Physical parent execution "+k);
  for(const k of ["run_id","job_id"])require(Number.isSafeInteger(validation.parent_execution[k])&&validation.parent_execution[k]>0,"Physical parent execution "+k);
  require(validation.parent_execution.attempt===1&&["success","failure"].includes(validation.parent_execution.terminal_conclusion),"Physical parent complete terminal qualification");
  require(validation.parent_execution.run_id!==e.run_id&&validation.parent_execution.job_id!==e.job_id&&validation.parent_execution.source_commit!==e.source_commit,"Physical parent cannot be current execution");
  pinned(validation.current_carrier_record,binding.current_carrier_record,"Validation/current physical whole-carrier identity");
  for(const k of ["primary_binding_record","parent_custody_validation_record"])require(pin(validation[k]).bytes>0,"Positive complete physical-custody identity "+k);
  pinned(validation.original_stage03_record,accepted395.originalStage03Record,"Validation/original395 completed stage03 identity");
  same(validation.original_stage03_context,accepted395.originalContext,"Validation preserves complete original ten-file epoch");
  same(projection(validation.accepted_context),accepted395.acceptedContext,"Validation selects only eight admitted byte identities");
  require(validation.accepted_context_objects===3&&validation.accepted_context_files===8&&validation.input_file_count===13,"Only accepted3/8 and complete direct13");
  same([...validation.excluded_uncompiled_context_paths].sort(),accepted395.excludedUncompiledPaths,"Validation excludes only two old pending wrapper texts");
  pinned(validation.root_parent_admission_record,accepted395.historicalAuthorityRecord,"Current validation/Root395");
  pinned(validation.root_prefix_review_record,accepted395.root.root_partial_admission,"Current validation/exact historical Root partial decision");
  pinned(validation.independent_parent_review_record,accepted395.historicalPeerRecord,"Current validation/peer395");
  pinned(validation.exact_runtime_zip_record,parent395.exact_runtime_zip_record,"Only the exact approved retained R95 runtime ZIP");
  require(validation.exact_runtime_zip_record.sha256===scope.runtime.zip_sha256&&validation.exact_runtime_zip_record.bytes<=scope.runtime.zip_max_bytes,"Exact current R95 byte bounds");
  require(pin(validation.runtime_materialization_record).bytes>0,"Positive complete current R95 materialization receipt");
  require(validation.runtime_manifest_sha256===scope.runtime.manifest_sha256&&validation.runtime_regular_file_count===scope.runtime.regular_file_count,"Exact approved R95 materialization");
  require(validation.all_current_carrier_members_authenticated===true&&validation.all_accepted_context_members_authenticated===true&&validation.original_stage03_context_preserved===true,"Complete current carrier and admitted-context authentication");
  require(validation.failed_wrapper_object_installed===false&&validation.full28_native_costs_included===false&&validation.native_acceptance_claimed===false,"No pending wrapper object or full28 native credit");
  same(validation.ancestry_prior_native_costs,{attempts:4,wall_seconds:231,cpu_seconds:157},"Only cumulative ancestry prior charge");
  for(const k of ["full28_target_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","historical_archive_endpoint_requests","provider_requests_by_native_component","native_processes_by_reader"])require(validation[k]===0,"Direct13 no-rerun/no-historical-extraction "+k);
  pass("Current binding and separate input-validation original join actual execution and exact admitted395 context; physical future parent custody remains externally authenticated");
  const stageRows=[],names=["compiler-before-native"];
  for(let i=0;i<targets.length;i++)for(let k=0;k<3;k++){
    const number=3*i+k+1,kind=["compile","replay","audit"][k],name=String(number).padStart(2,"0")+"-"+kind;
    stageRows.push({number,kind,name,row:targets[i],target_index:i});names.push(name);
  }
  names.push("compiler-after-native");
  const stageNames=stageRows.map(s=>s.name),byStage=Object.fromEntries(stageRows.map(s=>[s.name,s]));
  const expectedSuccess=["accepted395-parent-validation.json"];
  for(const n of names){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedSuccess.push("stages/"+n+"/"+tail);
    if(n.startsWith("compiler-"))expectedSuccess.push(n+".json");
    else expectedSuccess.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
  }
  expectedSuccess.push("actual196-last1-acceptance.json","attempt-result.json");
  require(expectedSuccess.length===31&&new Set(expectedSuccess).size===31,"Exact31 actual196 last1 original member set");
  require(obj(input.raw_files) && obj(e.raw_file_records), "Missing actual original file map");
  keys(input.raw_files,Object.keys(e.raw_file_records),"Original file map/external decoder equality");
  const raw = {}, values = {}, analyses = {};
  for (const [name, item] of Object.entries(input.raw_files)) {
    require(expectedSuccess.includes(name), "Unexpected component raw member: "+name);
    require(obj(item),"Missing original file wrapper");
    pinned(item.record,e.raw_file_records[name],name+" external decoded pin");
    const p=pin(item.record), max=name.endsWith(".bin")?16777216:8388608;
    require(p.bytes <= max,name+" byte limit");
    let bytes;
    if (own(item,"base64")) {
      require(!own(item,"parts"),"Ambiguous original transport");
      bytes=U.decodeCanonicalBase64(item.base64);
    } else {
      require(Array.isArray(item.parts) && item.parts.length <= 512,"Missing bounded canonical original parts");
      require(p.bytes===0 ? item.parts.length===0 : item.parts.length>0,"Empty original part convention");
      bytes=new Uint8Array(p.bytes); let offset=0;
      for (const part of item.parts) {
        require(part.offset===offset,"Original part offset/gap");
        const piece=U.decodeCanonicalBase64(part.base64);
        U.assertIdentity(U.rawIdentity(piece),pin(part.record),"Original part");
        require(piece.length>0 && piece.length<=32768 && offset+piece.length<=p.bytes,"Original part bounds");
        bytes.set(piece,offset); offset+=piece.length;
      }
      require(offset===p.bytes,"Incomplete original parts");
    }
    U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes");
    raw[name]=bytes;
    if (name.endsWith(".json")) {
      const a=U.parseLosslessJSON(U.utf8Decode(bytes)); analyses[name]=a;
      values[name]=a.value;
    }
  }
  const missingSuccess=expectedSuccess.filter(n=>!own(raw,n));
  require(Object.keys(raw).length<=31,"Actual196 native raw file bound");
  if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0,"Successful output lacks exact31 raw originals: "+missingSuccess.join(","));
  pass("Authenticated whole raw bytes; decimal and large-integer tokens parsed losslessly");
  const needJSON = name => { require(own(values,name),"Missing raw JSON: "+name); return values[name]; };
  const rawPin = name => { require(own(raw,name),"Missing raw bytes: "+name); return U.rawIdentity(raw[name]); };
  const sameExecution = (r,label) => { for (const k of execution) same(r[k],e[k],label+" "+k); };
  const cwd=e.runner_temp+"/"+scope.paths.work_directory+"/context";
  const runtime=binding.runtime_root, lean=runtime+"/"+scope.runtime.lean_relative_path, checker=runtime+"/"+scope.runtime.checker_relative_path;
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const commands={"compiler-before-native":[lean,"--version"],"compiler-after-native":[lean,"--version"]};
  for(const s of stageRows)commands[s.name]=s.kind==="compile"
    ?[lean,...flags,"--root="+cwd,"-o",s.row.context_object,s.row.context_source]
    :s.kind==="replay"?[checker,"-v",s.row.module]:[lean,...flags,"--root="+cwd,s.row.context_audit];
  let environment=null,affinity=null;
  function checkProcess(name, requirePass) {
    const prefix="stages/"+name+"/",start=needJSON(prefix+"started.json"),p=needJSON(prefix+"process-result.json");
    require(start.schema==="p196-original18-owned-stage-start-v1" && start.status==="STARTED" &&
      p.schema==="p196-original18-owned-stage-result-v1","Process schema "+name);
    keys(start,["schema","status","name","command","cwd","environment","timeout_seconds","overall_remaining_seconds","cpu_remaining_seconds","cpu_affinity","virtual_memory_bytes","default_stack_unchanged","source_commit","raw_stdout","raw_stderr"],"Exact process-start fields");
    keys(p,[...Object.keys(start),"returncode","timed_out","interrupted_signal","stream_limit_exceeded","raw_streams_complete","residual_group_after_leader_exit","cleanup_error","failure","warning_seen","stdout","stderr","elapsed_seconds","aggregate_wall_seconds"],"Exact process-result fields");
    require(start.raw_stdout==="stdout.bin" && start.raw_stderr==="stderr.bin","Exact stream names");
    for (const k of Object.keys(start)) if (!["schema","status"].includes(k)) same(p[k],start[k],name+" original start/result "+k);
    require(start.name===name && start.cwd===cwd && start.source_commit===e.source_commit,"Process identity "+name);
    same(start.command,commands[name],"Exact command "+name);
    const env=start.environment;
    require(obj(env) && env.LEAN_PATH===cwd && env.LEAN_SYSROOT===runtime+"/runtime/toolchain" &&
      env.PATH===runtime+"/runtime/toolchain/bin:"+e.os_defpath && env.LC_ALL==="C" &&
      env.LEAN_NUM_THREADS==="1" && env.KERNEL_REPLAY_JOBS==="1" && env.KERNEL_REPLAY_BATCH_SIZE==="1" &&
      env.TMPDIR===e.runner_temp,"Exact native environment "+name);
    keys(env,["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE","TMPDIR",...(own(env,"RUNNER_TRACKING_ID")?["RUNNER_TRACKING_ID"]:[])],"Environment fields");
    if (environment===null) environment=env; else same(env,environment,"Unchanged environment");
    require(Array.isArray(start.cpu_affinity) && start.cpu_affinity.length===1 &&
      Number.isSafeInteger(start.cpu_affinity[0]) && start.cpu_affinity[0]>=0 &&
      start.virtual_memory_bytes===8589934592 && start.default_stack_unchanged===true,"Finite resource controls "+name);
    if (affinity===null) affinity=start.cpu_affinity; else same(start.cpu_affinity,affinity,"One unchanged CPU");
    between(start.overall_remaining_seconds,0,availableGroupWall,"prior-inclusive cumulative wall remaining",true);
    between(start.cpu_remaining_seconds,1,availableGroupCPU,"prior-inclusive cumulative CPU remaining");
    const cap=name.startsWith("compiler-")?30:byStage[name].kind==="audit"?60:1800;
    require(cmp(start.timeout_seconds,cmp(start.overall_remaining_seconds,cap)<0?start.overall_remaining_seconds:cap)===0,"Exact process timeout min");
    require(cmp(p.elapsed_seconds,0)>=0,"Negative process elapsed");
    require(cmp(p.aggregate_wall_seconds,0)>=0,"Negative aggregate elapsed");
    for (const tail of ["stdout.bin","stderr.bin"]) {
      const k=tail==="stdout.bin"?"stdout":"stderr";
      if (p[k]!==null) { fingerprint(p[k],name+" "+k); pinned(p[k],rawPin(prefix+tail),name+" "+k+" raw join"); }
      else require(!own(raw,prefix+tail),"Null stream record conflicts with original");
    }
    const decodeClean = requirePass || p.status==="PASS";
    const out=decodeClean && own(raw,prefix+"stdout.bin")?U.utf8Decode(raw[prefix+"stdout.bin"]):null;
    const err=decodeClean && own(raw,prefix+"stderr.bin")?U.utf8Decode(raw[prefix+"stderr.bin"]):null;
    if (requirePass || p.status==="PASS") {
      require(p.status==="PASS" && p.returncode===0 && p.timed_out===false && p.interrupted_signal===null &&
        p.stream_limit_exceeded===false && p.raw_streams_complete===true &&
        p.residual_group_after_leader_exit===false && p.cleanup_error===null && p.failure===null &&
        p.warning_seen===false && out!==null && err!==null,"Clean successful process "+name);
      require(!/\bwarning\s*:|declaration uses ['"]sorry/im.test(out+"\n"+err),"Raw warning "+name);
    } else require(p.status==="FAILED","Unknown failed process status");
    pass("Actual process/command/streams/resources "+name);
    return p;
  }
  function printed(name,row) {
    const text=U.utf8Decode(raw["stages/"+name+"/stdout.bin"])+"\n"+U.utf8Decode(raw["stages/"+name+"/stderr.bin"]);
    const out={};
    for (const m of text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)) {
      require(!own(out,m[1]),"Duplicate axiom endpoint");out[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean).sort();
    }
    for (const m of text.matchAll(/'([^']+)' does not depend on any axioms/g)) {
      require(!own(out,m[1]),"Duplicate axiom-free endpoint");out[m[1]]=[];
    }
    keys(out,row.endpoints,"Exactly the qualified actual196 target endpoint");
    for (const list of Object.values(out)) require(list.every(x=>scope.allowed_axioms.includes(x)),"Disallowed axiom");
    return out;
  }

  const attempted=stageNames.filter(n=>own(values,"stage-results/"+n+".json"));
  same(attempted,stageNames.slice(0,attempted.length),"Only the actual contiguous native prefix");
  const attempt=needJSON("attempt-result.json");
  require(attempt.schema==="p196-actual196-last1-attempt-v1","Attempt schema");
  sameExecution(attempt,"Attempt execution");
  checkPriorReceipt(attempt,"Attempt");
  if (own(values,"actual196-last1-acceptance.json"))
    checkPriorReceipt(needJSON("actual196-last1-acceptance.json"),"Acceptance");
  checkCosts(attempt.native_costs,"Attempt",false);
  require(attempt.retained_prefix_native_runs===0 && attempt.provider_requests_by_component===0 &&
    attempt.canonical_ledger_written===false && attempt.partial_object_presence_is_not_acceptance===true &&
    Array.isArray(attempt.completed_stage_records) && Array.isArray(attempt.raw_export_errors),"Attempt zero-credit/custody fields");
  require(attempt.completed_stage_records.length===attempted.length,"Attempt/raw stage count");
  require(attempt.completed_prefix_requires_separate_root_and_peer_admission===(attempt.failure!==null),"Exact partial-prefix review qualification");
  const observedProcesses={},observedCompilers={},stages={},stageInputs={};
  for (const name of names) {
    const prefix="stages/"+name+"/";
    if (own(values,prefix+"process-result.json")) {
      observedProcesses[name]=checkProcess(name,e.terminal_outcome==="SUCCESS");
    } else if (e.terminal_outcome==="SUCCESS") require(false,"Missing success process: "+name);
  }
  for (const phase of ["before-native","after-native"]) {
    const name="compiler-"+phase, path=name+".json";
    if (!own(values,path)) continue;
    const c=values[path],p=observedProcesses[name];
    require(p && p.status==="PASS" && c.schema==="p196-original18-exact-compiler-observation-v1" &&
      c.status==="EXACT_VERSION_PASSED" && c.phase===phase &&
      c.version===scope.runtime.expected_version && c.stderr_used_for_version===false,"Compiler observation "+phase);
    same(c.command,commands[name],"Compiler command");
    same(c.process,p,"Compiler original process");
    require(U.utf8Decode(raw["stages/"+name+"/stdout.bin"]).trim()===scope.runtime.expected_version,"Strict stdout version");
    fingerprint(c.lean_identity,"compiler executable");
    require(c.lean_identity.sha256===scope.runtime.lean_sha256,"Exact R95 Lean executable");
    observedCompilers[phase]=c;
  }
  for(const [i,name]of attempted.entries()){
    const sr=byStage[name],row=sr.row,kind=sr.kind,module=row.module;
    const r=needJSON("stage-results/"+name+".json"),si=needJSON("stage-inputs/"+name+".json"),p=observedProcesses[name];
    require(r.schema==="p196-original18-native-stage-v1"&&r.module===module&&r.kind===kind&&r.classification==="NEW_SOURCE"&&["PASS","FAILED"].includes(r.status),"Exact stage target/kind "+name);
    require(r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false&&r.mathematical_endpoint_credit===null,"No stage canonical or synthetic credit "+name);
    same(r.command,commands[name],"Literal strict native command "+name);
    require(si.module===module&&si.classification==="NEW_SOURCE"&&si.full_interface_count===(kind==="audit"?row.endpoints.length:null)&&si.new_mathematical_credit===null,"Exact input full-interface count "+name);
    same(si.context_before,r.context_before,"Complete stage input/before epoch "+name);
    same(si.direct_dependency_objects,r.direct_dependency_objects,"Exact dependency epoch join "+name);
    keys(r.direct_dependency_objects,row.imports,"Exact direct imports "+name);
    for(const dep of row.imports)same(r.direct_dependency_objects[dep],r.context_before[dep.replace(/\./g,"/")+".olean"],"Actual same dependency object "+dep);
    same(si.source,r.context_before[row.context_source],"Stage source fingerprint "+name);
    pinned(si.source,row.source,"Selected unchanged or repaired source "+name);
    pinned(r.context_before[row.context_audit],row.audit,"Complete imported audit "+name);
    if(r.process!==null){require(p,"Embedded process has no separate genuine original");same(r.process,p,"Embedded/separate original process "+name);}
    if(r.status==="PASS"){
      require(p&&p.status==="PASS"&&r.process!==null&&r.context_after!==null&&r.error===null,"Clean observed native pass "+name);
      if(kind!=="replay")same(r.observed_axioms,printed(name,row),"Raw exact axiom observations "+name);
      else require(r.observed_axioms===null,"Kernel replay does not fabricate axiom prints");
    }else{
      require(r.error!==null&&i===attempted.length-1,"Failed actual stage must be the terminal native prefix");
      if(p&&p.status==="FAILED")require(r.process===null&&r.context_after===null,"Failed process call cannot invent returned tuple or post-stage context");
    }
    const ref=attempt.completed_stage_records[i];
    require(ref.name===name&&ref.module===module&&ref.kind===kind&&ref.classification==="NEW_SOURCE"&&ref.status===r.status,"Actual attempt/stage reference "+name);
    pinned(ref.record,rawPin("stage-results/"+name+".json"),"Whole original stage reference "+name);
    stages[name]=r;
  }
  pass("Exact attempted prefix, full-interface counts, qualified source/audit prints and zero-ledger fields");
  if (attempted.length) require(observedCompilers["before-native"],"Native prefix lacks strict before-native compiler record");
  if (observedCompilers["after-native"]) require(attempted.length===3 && Object.values(stages).every(r=>r.status==="PASS"),"After-native compiler without all three passing native stages");
  if(observedCompilers["before-native"]&&observedCompilers["after-native"])same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity,"Unchanged exact compiler executable epoch");
  let previousAggregate=null;
  for (const name of names) if (observedProcesses[name]) {
    const value=observedProcesses[name].aggregate_wall_seconds;
    if (previousAggregate!==null) require(cmp(value,previousAggregate)>=0,"Nonmonotone original process sequence");
    previousAggregate=value;
  }
  const haveParent=own(values,"accepted395-parent-validation.json");
  let parent=null,baseEpoch=null,finalEpoch=null;
  if(haveParent){
    parent=values["accepted395-parent-validation.json"];
    require(parent.schema==="p196-actual196-last1-accepted395-parent-validation-v1"&&parent.status==="ADMITTED395_EIGHT_FILES_THREE_OBJECTS_RESTORED_NO_ACCEPTED_NATIVE_RERUN","Literal admitted395 parent validation");
    keys(parent,["schema","status","parent_execution","current_physical_parent_execution","root_adoption_record","root_prefix_record","independent_review_record","current_input_validation_record","original_stage03_record","original_stage03_context","accepted_context_identity","restored_parent_context_epoch","restored_parent_object_epoch","excluded_uncompiled_context_paths","original395_batch_outcome","failed_wrapper_object_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","provider_requests_by_component","canonical_ledger_written","prior_native_costs","full28_native_costs_included","initial_context_records","new_source_audit_files","current_carrier_record"],"Exact27 parent-validation fields");
    same(parent.parent_execution,parent395.execution,"Native parent validation preserves original395 execution");
    same(parent.current_physical_parent_execution,validation.parent_execution,"Native validation keeps future physical parent execution separate");
    pinned(parent.root_adoption_record,parent395.root_adoption_record,"Parent validation final Root395");
    pinned(parent.root_prefix_record,parent395.root_prefix_record,"Parent validation complete historical Root scoped decision");
    pinned(parent.independent_review_record,parent395.independent_review_record,"Parent validation final peer395");
    pinned(parent.current_input_validation_record,e.host_input_validation_original.record,"Native validation joins complete separate host input original");
    pinned(parent.original_stage03_record,parent395.original_stage03_record,"Native validation exact original395 completed audit");
    same(parent.original_stage03_context,accepted395.originalContext,"Native validation retains original ten-file epoch");
    same(projection(parent.accepted_context_identity),accepted395.acceptedContext,"Native exact eight admitted byte identities");
    same(parent.excluded_uncompiled_context_paths,parent395.excluded_uncompiled_context_paths,"Same two excluded pending old wrapper texts");
    require(parent.original395_batch_outcome==="FAILURE"&&parent.failed_wrapper_object_installed===false,"Past failed wrapper remains excluded");
    for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","provider_requests_by_component"])require(parent[k]===0,"Parent validation zero operation "+k);
    require(parent.canonical_ledger_written===false&&parent.new_source_audit_files===2&&parent.full28_native_costs_included===false,"No ledger, no full28 cost and exactly two new fixed texts");
    same(parent.prior_native_costs,prior,"Native parent validation retains ancestry prior4/231/157");
    fingerprint(parent.current_carrier_record,"Whole current physical carrier",scope.limits.carrier_max_bytes);
    pinned(parent.current_carrier_record,binding.current_carrier_record,"Native whole current carrier identity");
    baseEpoch=parent.restored_parent_context_epoch;
    keys(baseEpoch,Object.keys(parent395.accepted_context),"Exactly eight restored accepted paths");
    require(Object.keys(baseEpoch).length===8&&Object.keys(baseEpoch).filter(path=>path.endsWith(".olean")).length===3,"Full current3/8 parent epoch");
    for(const[path,expected]of Object.entries(parent395.accepted_context)){fingerprint(baseEpoch[path],"Restored accepted path "+path);pinned(baseEpoch[path],expected,"Restored exact accepted bytes "+path);}
    keys(parent.restored_parent_object_epoch,acceptedParentModules,"Exactly three restored accepted objects");
    for(const module of acceptedParentModules)same(parent.restored_parent_object_epoch[module],baseEpoch[module.replace(/\./g,"/")+".olean"],"Accepted module/path same current epoch "+module);
    keys(parent.initial_context_records,[...Object.keys(baseEpoch),...targets.flatMap(r=>[r.context_source,r.context_audit])],"Exact initial3/10 source/audit context");
    for(const path of Object.keys(baseEpoch))same(parent.initial_context_records[path],baseEpoch[path],"Initial unchanged accepted epoch "+path);
    for(const row of targets){fingerprint(parent.initial_context_records[row.context_source],"Initial repaired source");fingerprint(parent.initial_context_records[row.context_audit],"Initial full5 audit");pinned(parent.initial_context_records[row.context_source],row.source,"Exact selected repaired wrapper");pinned(parent.initial_context_records[row.context_audit],row.audit,"Literal complete imported full5 audit");}
    pass("Only the admitted395 three objects/eight files are restored; original ten-file epoch is preserved separately");
  }
  if(attempted.length){
    require(baseEpoch,"Native stage without original accepted395 parent validation");
    const initial=stages["01-compile"].context_before;
    keys(initial,[...Object.keys(baseEpoch),...targets.flatMap(r=>[r.context_source,r.context_audit])],"Exact initial3/10 context");
    for(const path of Object.keys(baseEpoch))same(initial[path],baseEpoch[path],"Same restored parent epoch "+path);
    for(const row of targets){
      fingerprint(initial[row.context_source],"New source");fingerprint(initial[row.context_audit],"Full audit");
      pinned(initial[row.context_source],row.source,"Exact new source initial");pinned(initial[row.context_audit],row.audit,"Exact complete audit initial");
    }
    same(parent.initial_context_records,initial,"Original accepted395 validation and first stage initial epoch");
    let epoch=initial;
    for(const name of attempted){
      const r=stages[name],sr=byStage[name];
      same(r.context_before,epoch,"Exact sequential context before "+name);
      if(r.status!=="PASS")continue;
      if(sr.kind==="compile"){
        const path=sr.row.context_object,after=r.context_after;
        require(!own(epoch,path),"New compilation cannot overwrite an accepted object");
        keys(after,[...Object.keys(epoch),path],"Only one new compiled object "+name);
        for(const p of Object.keys(epoch))same(after[p],epoch[p],"Compile preserves complete prior epoch "+p);
        fingerprint(after[path],"New object "+name);require(after[path].bytes>0,"Empty compiled object");
        epoch=after;
      }else same(r.context_after,epoch,"Same complete object/context epoch through "+name);
      if(sr.kind==="audit")same(stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms,r.observed_axioms,"Same source/full imported audit axiom map "+sr.row.module);
    }
    finalEpoch=epoch;
    pass("Initial3/10 to4/11 with all three admitted objects immutable through same-object replay/full audit");
  }
  const numericTokens={};
  for (const [name,a] of Object.entries(analyses)) numericTokens[name]={
    record:pin(e.raw_file_records[name]),tokens:a.number_tokens
  };
  const common={
    schema:"p196-actual196-last1-after395-original-data-verification-v1",
    scope:"ONE_REPAIRED_ACTUAL196_FULL5_TRIPLE_AGAINST_EXTERNALLY_AUTHENTICATED_ACCEPTED395_CONTEXT",
    host_custody_or_archive_authenticated_by_this_verifier:false,
    binary_payloads_acquired_or_authenticated_by_this_verifier:false,
    execution:currentExecution,
    host_controller_record:pin(e.host_controller_record),
    host_run_binding_record:pin(e.host_run_binding_record),
    host_source_review:e.host_source_review,host_actual_output_review:e.host_actual_output_review,
    original_log_record:pin(e.original_job_log_record),decoder_record:pin(e.decoder_record),
    binding_decoder_record:pin(e.binding_decoder_record),
    component_binding_original_record:pin(e.component_binding_original.record),
    host_input_validation_original_record:pin(e.host_input_validation_original.record),
    raw_file_count:Object.keys(raw).length,
    raw_records:Object.fromEntries(Object.entries(e.raw_file_records).map(([k,v])=>[k,pin(v)])),
    successful_output_missing_members:missingSuccess,
    attempted_native_stages:attempted,compiler_observations:Object.keys(observedCompilers),
    all_original_number_tokens:numericTokens,
    parent395_root_adoption_record:pin(parent395.root_adoption_record),
    parent395_root_prefix_record:pin(parent395.root_prefix_record),
    parent395_independent_record:pin(parent395.independent_review_record),
    parent395_execution:parent395.execution,
    historical395_original_stage03_record:pin(parent395.original_stage03_record),
    historical395_original_attempt_record:accepted395.originalAttemptRecord,
    historical395_full_ten_file_context:accepted395.originalContext,
    accepted_parent_context:accepted395.acceptedContext,
    accepted_parent_modules:acceptedParentModules,
    accepted_parent_object_records:Object.fromEntries(acceptedParentModules.map(module=>[module,pin(parent395.accepted_context[module.replace(/\./g,"/")+".olean"])])),
    accepted_generic_full_endpoints_retained_without_rerun:parent395.accepted_generic_endpoints,
    accepted_dependency_native_runs:0,
    current_carrier_expected:pin(e.current_carrier_expected),
    current_physical_parent_execution:validation.parent_execution,
    current_physical_parent_binding_record:pin(validation.primary_binding_record),
    historical395_primary_artifact:parent395.historical_primary_artifact,
    historical395_primary_binding_record:pin(parent395.historical_primary_binding_record),
    current_carrier_equality_to_historical395_required:false,
    historical_archive_extractions:0,
    prior_native_costs:prior,native_group_caps:budget,
    current_native_group_budget_after_prior:{wall_seconds:availableGroupWall,cpu_seconds:availableGroupCPU},
    prior_native_history:scope.retry_history,current_retry_native_history:scope.retry_history385,
    continuation391_native_history:scope.retry_history391,continuation395_native_history:history395,
    logical_module_prior_attempts:[1],selected_source_native_attempts:[0],full28_native_costs_included:false,
    prior_charge_is_conservative_ceiling:true,prior_cpu_debit_is_measurement:false,final_cpu_measurement:null,
    old_proof_suites_executed:0,native_processes_executed_by_verifier:0,
    no_future_originals_synthesized:true
  };
  require(obj(attempt.accepted_fresh_modules)&&obj(attempt.present_fresh_objects),"Explicit partial/accepted maps required");
  const targetByModule=Object.fromEntries(targets.map(r=>[r.module,r]));
  for(const m of Object.keys(attempt.present_fresh_objects)){
    require(own(targetByModule,m),"Only the repaired actual196 fresh object may be listed");
    fingerprint(attempt.present_fresh_objects[m],"Observed partial object "+m);
  }
  for(const[m,f]of Object.entries(attempt.accepted_fresh_modules)){
    const row=targetByModule[m];require(row,"Unexpected or previously admitted fresh-module credit");
    const ti=targets.indexOf(row),triple=["compile","replay","audit"].map((k,j)=>String(3*ti+j+1).padStart(2,"0")+"-"+k);
    require(triple.every(n=>stages[n]&&stages[n].status==="PASS"),"Observed accepted current module needs all three genuine stages");
    require(f.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&f.canonical_replay_key===null&&f.ledger_written===false&&f.trace===null,"Observed module qualification");
    pinned(f.source,row.source,"Observed module exact source");
    same(f.endpoints,row.endpoints,"Observed qualified endpoint");
    same(f.full_statements,row.full_statements,"Observed literal complete target interfaces");
    same(f.object,stages[triple[2]].context_after[row.context_object],"Observed module same compiled/replayed/audited object");
    same(f.observed_axioms,stages[triple[2]].observed_axioms,"Observed module audited axiom map");
  }
  if(e.terminal_outcome==="FAILURE"){
    require(attempt.status==="FAILED_NO_ACTUAL196_LAST1_ACCEPTANCE"||attempt.status==="ACTUAL196_LAST1_ONE_COMPLETE_FULL5_ENDPOINT_ACCEPTED","Unknown actual failure-bound attempt state");
    return {...common,status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION",
      full_component_admission:false,attempt_status:attempt.status,failure:attempt.failure,
      completed_stage_statuses:attempt.completed_stage_records,present_fresh_objects:attempt.present_fresh_objects,
      diagnostic_accepted_fresh_modules:attempt.accepted_fresh_modules,
      original_acceptance_present:own(values,"actual196-last1-acceptance.json"),
      raw_export_errors:attempt.raw_export_errors,no_missing_context_or_stream_reconstructed:true,checks,check_count:checks.length};
  }
  require(haveParent&&attempted.length===3&&Object.values(stages).every(r=>r.status==="PASS"),"Incomplete successful actual196 full5 native scope");
  keys(observedCompilers,["before-native","after-native"],"Both exact compiler observations");
  const a=needJSON("actual196-last1-acceptance.json");
  require(a.schema==="p196-actual196-last1-scoped-acceptance-v1"&&a.status==="ACTUAL196_LAST1_ONE_COMPLETE_FULL5_ENDPOINT_ACCEPTED","Literal last1 scoped acceptance");
  sameExecution(a,"Acceptance execution");
  same(a.foundation_authority,fa,"Acceptance exact historical Foundation authority");
  pinned(a.current_input_validation_record,e.host_input_validation_original.record,"Acceptance exact complete current input-validation original");
  same(a.original395_stage03_context,accepted395.originalContext,"Acceptance retains original395 full ten-file epoch");
  same(a.accepted395_authority,parent395,"Acceptance exact admitted395 authority");
  const expectedCounts={fresh_module_count:1,fresh_full_endpoint_count:1,fresh_explicit_arguments:5,
    fresh_primary_explicit_arguments:5,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:1,
    fresh_source_compilations:1,fresh_same_object_replays:1,fresh_full_imported_audits:1,
    retained_parent_objects:3,retained_parent_context_files:8,retained_prefix_recompilations:0,
    retained_prefix_replays:0,retained_prefix_audit_reruns:0,other_parent_project_objects_installed:0,
    final_context_objects:4,final_context_files:11,canonical_ledger_entries_added:0,provider_requests_by_component:0};
  for(const[k,v]of Object.entries(expectedCounts))require(a[k]===v,"Acceptance exact count "+k);
  require(a.canonical_replay_key===null&&a.canonical_ledger_written===false&&a.trace_synthesized===false,"Acceptance no ledger or synthesized trace");
  same(a.parent_context_epoch,baseEpoch,"Acceptance same current accepted eight-file epoch");
  same(a.final_context_records,finalEpoch,"Acceptance same final11 epoch");
  require(Object.keys(finalEpoch).length===11&&Object.keys(finalEpoch).filter(path=>path.endsWith(".olean")).length===4,"Exact final4 objects/11 files");
  for(const path of Object.keys(baseEpoch))same(finalEpoch[path],baseEpoch[path],"Final accepted parent epoch unchanged "+path);
  same(a.whole_current_carrier,parent.current_carrier_record,"Whole current physical carrier same complete epoch");
  same(a.compiler_observations,observedCompilers,"Acceptance actual compiler originals");
  same(a.current_stage_records,attempt.completed_stage_records,"Acceptance/attempt three original stage references");
  keys(a.fresh_modules,targets.map(r=>r.module),"Exactly one new repaired wrapper");
  const newObjectRecords={};
  for(const[ti,row]of targets.entries()){
    const fresh=a.fresh_modules[row.module],auditName=String(3*ti+3).padStart(2,"0")+"-audit";
    require(fresh.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&fresh.canonical_replay_key===null&&fresh.ledger_written===false&&fresh.trace===null,"Fresh module qualification");
    pinned(fresh.source,row.source,"Fresh exact repaired source");
    same(fresh.object,finalEpoch[row.context_object],"Final same compiled/replayed/audited object");
    same(fresh.endpoints,row.endpoints,"Exact fully qualified endpoint");
    same(fresh.full_statements,row.full_statements,"Literal complete full5 type/call/argument order");
    same(fresh.supplemental_statements,row.supplemental_statements,"No supplemental interface");
    require(fresh.full_audit_example_count===1&&fresh.primary_explicit_arguments===5&&fresh.supplemental_explicit_arguments===0&&fresh.source_axiom_query_count===1&&fresh.source_axiom_query_status===row.source_axiom_query_status,"Exact last1 complete full5 caller and source query");
    same(fresh.source_observed_axioms,stages["01-compile"].observed_axioms,"Accepted exact source axiom map");
    same(fresh.observed_axioms,stages[auditName].observed_axioms,"Accepted exact audited axiom map");
    newObjectRecords[row.module]=pin(fresh.object);
  }
  checkCosts(a.native_costs,"Acceptance",true);
  checkCosts(attempt.native_costs,"Final attempt",false);
  require(attempt.status===a.status&&attempt.failure===null&&attempt.last_started_stage==="compiler-after-native"&&attempt.raw_export_errors.length===0,"Successful final attempt/export");
  same(attempt.accepted_fresh_modules,a.fresh_modules,"Final attempt accepted map");
  keys(attempt.present_fresh_objects,targets.map(r=>r.module),"Exactly one observed successful fresh object");
  for(const row of targets)same(attempt.present_fresh_objects[row.module],a.fresh_modules[row.module].object,"Same final object in attempt");
  require(cmp(attempt.native_costs.current_wall_seconds,a.native_costs.current_wall_seconds)>=0&&cmp(attempt.native_costs.current_measured_child_cpu_seconds,a.native_costs.current_measured_child_cpu_seconds)>=0,"Attempt cost observations follow acceptance");
  pass("Actual one-module/full5 acceptance, exact final4/11 and zero admitted395 dependency native reruns");
  return {...common,status:"MATCHED_ACTUAL196_LAST1_ORIGINALS_PENDING_ROOT_HOST_ADMISSION",
    full_component_originals_matched:true,full_host_or_archive_admission:false,
    actual_acceptance_record:rawPin("actual196-last1-acceptance.json"),
    accepted_modules:targets.map(r=>r.module),new_object_records:newObjectRecords,
    full_endpoints:targets.flatMap(r=>r.endpoints),full_statements:targets.flatMap(r=>r.full_statements),
    explicit_arguments:5,native_stages:3,compiler_observation_count:2,
    parent_context_files:8,initial_context_files:10,final_context_files:11,
    parent_objects:3,final_objects:4,canonical_replay_key:null,canonical_ledger_entries_added:0,
    native_costs:a.native_costs,attempt_native_costs:attempt.native_costs,
    final_cpu_measurement:a.native_costs.current_measured_child_cpu_seconds,
    aggregate_native_wall_lexeme:numericLexeme(a.native_costs.current_wall_seconds),
    checks,check_count:checks.length};


}

/* Exact fixed admitted395 authority. Pure byte/source validation; no provider or native operation. */
function readActual196FixedAccepted395Authority(input,U) {
  const require = (v, m) => { if (!v) throw Error(m); };
  const own = (o, k) => Object.prototype.hasOwnProperty.call(o, k);
  const obj = v => v && typeof v === "object" && !Array.isArray(v);
  const same = (a, b, m) => require(U.equalLosslessValues(a, b), m);
  const keys = (a, expected, m) => same(Object.keys(a).sort(), [...expected].sort(), m);
  const checks = [];
  const pass = name => checks.push(name);
  const hex40 = v => typeof v === "string" && /^[0-9a-f]{40}$/.test(v);
  const pin = r => {
    require(obj(r) && Number.isSafeInteger(r.bytes) && r.bytes >= 0 &&
      typeof r.sha256 === "string" && /^[0-9a-f]{64}$/.test(r.sha256), "Invalid byte record");
    const git = r.git_blob || r.computed_git_blob;
    require(hex40(git), "Byte record lacks exact Git identity");
    if (r.git_blob && r.computed_git_blob) require(r.git_blob === r.computed_git_blob, "Conflicting Git aliases");
    return {bytes:r.bytes, sha256:r.sha256, computed_git_blob:git};
  };
  const pinned = (actual, expected, label) => U.assertIdentity(pin(actual), pin(expected), label);
  const safeAbs = (p, label) => require(typeof p === "string" && p.startsWith("/") &&
    !p.endsWith("/") && !p.includes("\\") && p.split("/").slice(1).every(x => x && x !== "." && x !== ".."),
    "Unbound/unsafe absolute " + label);
  const hashText = (body, record, label) => {
    require(typeof body === "string", "Missing original text: " + label);
    U.assertIdentity(U.rawIdentity(U.utf8Encode(body, U.LIMITS.logical_record_bytes)), pin(record), label);
    return U.parseLosslessJSON(body);
  };
  const numericLexeme = x => {
    if (typeof x === "number") {
      require(Number.isSafeInteger(x) && !Object.is(x, -0), "Untagged rounded numeric value");
      return String(x);
    }
    require(obj(x) && typeof x[U.NUMBER_TAG] === "string" && typeof x.source === "string", "Missing lossless number token");
    return x.source;
  };
  const ratio = x => {
    const text = numericLexeme(x);
    require(text.length <= 128, "Timing token exceeds bounded verifier format");
    const m = /^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(text);
    require(m, "Invalid timing token");
    const exponent = Number(m[4] || "0") - (m[3] || "").length;
    require(Number.isSafeInteger(exponent) && Math.abs(exponent) <= 128, "Timing exponent bound");
    let n = BigInt(m[2] + (m[3] || ""));
    if (m[1]) n = -n;
    return exponent >= 0 ? [n * 10n ** BigInt(exponent), 1n] : [n, 10n ** BigInt(-exponent)];
  };
  const cmp = (a, b) => { const x=ratio(a),y=ratio(b),d=x[0]*y[1]-y[0]*x[1]; return d<0n?-1:d>0n?1:0; };
  const between = (x, lo, hi, label, strictLo=false, strictHi=false) =>
    require((strictLo ? cmp(x,lo)>0 : cmp(x,lo)>=0) && (strictHi ? cmp(x,hi)<0 : cmp(x,hi)<=0),
      "Numeric bound: " + label);
  const fingerprint = (r, label, maximum=536870912) => {
    keys(r, ["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"], label+" fingerprint fields");
    pin(r);
    require(r.bytes === r.size && r.bytes <= maximum, label+" size");
    for (const k of ["device","inode","mode","size","mtime_ns","ctime_ns","links"])
      require(/^\d+$/.test(numericLexeme(r[k])), label+" nonnegative exact "+k);
    require(Number.isSafeInteger(r.mode) && (r.mode & 0o170000) === 0o100000, label+" regular mode");
    return r;
  };
  const FIXED={"handoff":{"bytes":42386,"computed_git_blob":"59c3f2e910195facf5fb408c8934f1b0742644a7","sha256":"0fcb3d9d62c9f0b3cdedf9ed235179d4259f1d2abf24191be48d7d47eb188f5e"},"partial":{"bytes":36878,"computed_git_blob":"2ba3a2ccce435217f9ee0adb9286c77a28b735ab","sha256":"3272f20e938d6c25278de322a684978f08e204b21d979d298054fd1214577b6d"},"root":{"bytes":12242,"computed_git_blob":"b6ef1562475604b15296a2a87ff3b8bedb1c5e94","sha256":"5d010869fecb5b9a5e670e6e4640f40852badf3267baf598da92c9a3f02245eb"},"peer":{"bytes":39494,"computed_git_blob":"af23922a20851fa47e3fa306f581cc97a9296c45","sha256":"abfb73a7e6cf2f8bef184dbdc812a537800a58628c2a75ffeec0891fe423d79c"},"attempt":{"bytes":22341,"computed_git_blob":"29fdc4e2f52699c147cb34dc8f9f6d5606bebbdb","sha256":"0b748141ce87dc6743c3cd91b87170362c6b776fbcd78cdbd6a8f99361a7332b"},"stage":{"bytes":12842,"computed_git_blob":"12a0f751bd60210c800c74a6bd5bb51a3fc20384","sha256":"990647afb7b3bd01fd14cc30bc9e232996863366d13e4ff11c2066b798c745d9"}};

  const authored=(w,expected,label)=>{
    require(obj(w)&&typeof w.body==="string","Missing fixed authored record: "+label);
    pinned(w.record,expected,label+" identity");
    U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes)),pin(expected),label+" complete bytes");
    return JSON.parse(w.body);
  };
  const project=records=>Object.fromEntries(Object.entries(records).map(([path,r])=>[path,pin(r)]));
  const handoff=authored(input.fixed_handoff,FIXED.handoff,"Fixed only-actual196 handoff");
  require(handoff.schema==="p196-root179-actual196-last1-after395-handoff-v1"&&handoff.status==="ONE_REPAIRED_FULL5_ENDPOINT_SELECTED_UNCOMPILED","Exact existing source-only full5 handoff");
  require(handoff.module==="P196.Direct196Nongrowth.Actual196NineColumnImageExclusion"&&handoff.targets.length===1,"Only the actual196 wrapper is fresh");
  const row=handoff.targets[0];
  require(pin(row.source).computed_git_blob==="4dc4fec98b0b7776a426afaec55d3047883ed44a"&&pin(row.audit).computed_git_blob==="7bce6088a565365d6685945c2973455cf070bc16","Exact repaired source and unchanged full5 audit");
  require(row.source_native_acceptance===null&&row.selected_source_native_attempts===0,"Selected repaired bytes remain uncompiled");
  same(row.imports,["P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction"],"Immediate accepted generic dependency only");
  require(row.full_statements.length===1&&row.full_statements[0].explicit_arguments===5,"One complete full5 interface");
  same(row.endpoints,["P196.Direct196Nongrowth.Actual196NineColumnImageExclusion.actual196_nine_prefix_excluded"],"Literal actual196 endpoint");
  for(const[key,expected]of [["source",row.source],["audit",row.audit]]){
    pinned(handoff[key].record,expected,"Complete handoff "+key+" pin");
    U.assertIdentity(U.rawIdentity(U.utf8Encode(handoff[key].body,U.LIMITS.logical_record_bytes)),pin(expected),"Complete handoff "+key+" bytes");
  }
  const root=authored(handoff.accepted395_authority,FIXED.root,"Final Root395 admission");
  const peer=authored(input.fixed_parent395_peer,FIXED.peer,"Final independent395 admission");
  const partial=authored(input.fixed_parent395_root_partial,FIXED.partial,"Complete historical Root395 scoped decision");
  require(partial.schema==="p196-root179-actual395-partial-native-admission-v1"&&partial.status==="ROOT_ADMITTED_GENERIC_THREE_ENDPOINTS_ONLY_INDEPENDENT_ACTUAL_PENDING","Historical partial record retains its original peer-pending status");
  pinned(root.root_partial_admission,FIXED.partial,"Final Root adopts the exact historical scoped decision");
  same(partial.execution,root.execution,"Historical scoped decision and final Root execution");
  require(partial.full_component_admission===false&&partial.failed_or_dependent_endpoint_credit===0&&partial.new_Lean_endpoint_credit===3&&partial.new_project_object_credit===1,"Historical scoped decision grants only the completed generic triple");
  same(partial.full_endpoints,root.full_endpoints,"Historical and final Root complete generic endpoints");
  same(partial.full_statements,root.full_statements,"Historical and final Root complete generic statements");
  require(root.schema==="p196-root179-actual395-final-root-adoption-v1"&&root.status==="ROOT_AND_PEER_ADMITTED_GENERIC_TRIPLE_ONLY","Only final scoped Root395 adoption");
  require(peer.schema==="p196-zero-gap-independent-actual395-completed-generic-prefix-review-v1"&&peer.status==="PASS_INDEPENDENT_ACTUAL395_ONE_GENERIC_MODULE_THREE_FULL_ENDPOINTS_ONLY","Only final scoped independent395 review");
  pinned(root.independent_review,FIXED.peer,"Root and independent395 review join");
  pinned(root.root_partial_admission,peer.root_partial_record,"Same saved Root scoped admission");
  same(root.execution,peer.execution,"Exact failed395 execution in both authorities");
  require(root.execution.source_commit==="272c83055083a19e0302ecfdd218ac70cd1200e1"&&root.execution.base_commit==="be86617ba671ac9cda272478a66f5ad9c30fbb6a"&&root.execution.run_id===52152918145&&root.execution.job_id===161267797124&&root.execution.attempt===1&&root.execution.terminal_outcome==="FAILURE","No relabeling of failed whole395 execution");
  require(root.full_batch_admission===false&&peer.full_component_admission===false&&root.failed_wrapper_new_credit===0&&peer.failed_object_admitted===false,"No failed actual196 or whole-batch admission");
  require(root.module==="P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction"&&root.full_endpoint_count===3&&root.explicit_argument_count===10,"Only accepted generic full5+5+0 scope");
  same(peer.accepted_module,root.module,"Root and peer generic module");
  same(peer.full_endpoints,root.full_endpoints,"All three accepted generic endpoints");
  same(peer.full_statements,root.full_statements,"Complete accepted generic public statements");
  for(const[k,pk]of [["source","accepted_source"],["audit","accepted_audit"],["object","accepted_object"]])pinned(root[k],peer[pk],"Root/peer accepted generic "+k);
  const accepted=project(handoff.accepted_context);
  same(project(root.accepted_context),accepted,"Handoff and Root eight accepted byte identities");
  same(project(partial.accepted_context),accepted,"Historical scoped decision preserves the same eight-file byte projection");
  require(partial.accepted_context_files===8&&partial.accepted_context_objects===3,"Historical scoped decision retains exact3/8");
  same(project(peer.accepted_context),accepted,"Peer eight accepted byte identities");
  require(Object.keys(accepted).length===8&&Object.keys(accepted).filter(p=>p.endsWith(".olean")).length===3&&root.accepted_context_files===8&&root.accepted_context_objects===3,"Exactly admitted3 objects8 files");

  pinned(handoff.original_stage03.record,FIXED.stage,"Original completed395 audit record");
  pinned(root.original_stage03_record,FIXED.stage,"Root original completed395 audit");
  pinned(peer.original_stage03_record,FIXED.stage,"Peer original completed395 audit");
  const originalStage03=hashText(handoff.original_stage03.body,handoff.original_stage03.record,"Original395 stage03").value;
  require(originalStage03.status==="PASS"&&originalStage03.kind==="audit"&&originalStage03.module===root.module,"Historical completed generic full audit");
  same(originalStage03.context_before,originalStage03.context_after,"Whole historical stage03 ten-file epoch unchanged");
  const originalContext=originalStage03.context_after;
  require(Object.keys(originalContext).length===10&&Object.keys(originalContext).filter(p=>p.endsWith(".olean")).length===3,"Original395 complete3/10 epoch");
  same(peer.original_completed_context,originalContext,"Peer retains exact original ten-file epoch");
  const excluded=["ImportedAudits/Ancestry03.lean","P196/Direct196Nongrowth/Actual196NineColumnImageExclusion.lean"];
  same([...handoff.excluded_uncompiled_original_paths].sort(),excluded,"Handoff omits only pending old wrapper texts");
  same([...root.excluded_uncompiled_paths].sort(),excluded,"Root omits only pending old wrapper texts");
  same([...peer.excluded_uncompiled_context_paths].sort(),excluded,"Peer omits only pending old wrapper texts");
  same(Object.keys(originalContext).filter(path=>!own(accepted,path)).sort(),excluded,"Exactly two omitted original paths");
  for(const[path,r]of Object.entries(accepted)){
    fingerprint(originalContext[path],"Historical accepted path "+path);
    pinned(originalContext[path],r,"Historical accepted byte projection "+path);
    same(peer.accepted_context_epoch[path],originalContext[path],"Peer historical accepted epoch "+path);
  }
  require(originalContext[excluded[1]].git_blob==="3f403e842587902872ffb61583aad0b5845b1b0e","Failed old wrapper source retained only as original evidence");
  pinned(input.fixed_original395_attempt.record,FIXED.attempt,"Exact retained original395 attempt");
  const attempt=hashText(input.fixed_original395_attempt.body,input.fixed_original395_attempt.record,"Original395 attempt").value;
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(attempt[k],root.execution[k],"Historical395 attempt execution "+k);
  require(attempt.status==="FAILED_NO_FULL_REMAINING2_ACCEPTANCE"&&attempt.last_started_stage==="04-compile"&&attempt.completed_prefix_requires_separate_root_and_peer_admission===true,"Whole395 failed at wrapper compilation");
  same(attempt.completed_stage_records.map(r=>r.name),["01-compile","02-replay","03-audit","04-compile"],"Only four historical attempted stages");
  same(attempt.completed_stage_records.map(r=>r.status),["PASS","PASS","PASS","FAILED"],"Exact historical stage outcomes");
  keys(attempt.accepted_fresh_modules,[root.module],"Only the generic module was accepted in395");
  keys(attempt.present_fresh_objects,[root.module],"Only the generic fresh object was present");
  same(attempt.accepted_fresh_modules[root.module].object,originalContext[root.module.replace(/\./g,"/")+".olean"],"Historical accepted generic object is unchanged");
  same(attempt.present_fresh_objects[root.module],attempt.accepted_fresh_modules[root.module].object,"Original395 present/accepted generic object join");
  same(attempt.prior_native_costs,{attempts:3,wall_seconds:201,cpu_seconds:152},"Original395 prior cumulative charge");
  same(attempt.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Original cumulative1200 caps");
  const costs=attempt.native_costs;
  require(costs.prior_wall_seconds===201&&costs.prior_cpu_seconds===152&&costs.wall_cap_seconds===1200&&costs.cpu_cap_seconds===1200,"Original395 prior-inclusive native cost fields");
  require(numericLexeme(costs.current_wall_seconds)==="29.358157342"&&numericLexeme(costs.current_measured_child_cpu_seconds)==="4.507999","Exact original395 current measured cost lexemes");
  require(cmp(costs.current_wall_seconds,29)>0&&cmp(costs.current_wall_seconds,30)<=0&&cmp(costs.current_measured_child_cpu_seconds,4)>0&&cmp(costs.current_measured_child_cpu_seconds,5)<=0,"Positive conservative395 ceilings30wall5CPU");
  same(peer.previous_conservative_debit,{attempts:3,wall_seconds:201,cpu_seconds:152},"Peer previous charge");
  same(peer.current_conservative_debit,{attempts:1,wall_seconds:30,cpu_seconds:5},"Peer original395 current ceiling charge");
  const prior={attempts:4,wall_seconds:231,cpu_seconds:157},caps={wall_seconds:1200,cpu_seconds:1200},remaining={wall_seconds:969,cpu_seconds:1043};
  same(handoff.prior_native_costs,prior,"Handoff cumulative4/231/157");
  same(root.cumulative_conservative_debit,prior,"Root cumulative4/231/157");
  same(peer.cumulative_conservative_debit,prior,"Peer cumulative4/231/157");
  same(handoff.native_group_caps,caps,"Handoff unchanged1200 group");
  same(handoff.remaining_native_budget,remaining,"Handoff remaining969/1043");
  same(root.remaining_ancestry_native_budget,remaining,"Root remaining969/1043");
  same(peer.remaining_native_budget,remaining,"Peer remaining969/1043");
  require(peer.charged_integers_are_measurements===false&&handoff.full28_native_costs_included===false,"Conservative ancestry charge is separate from full28");
  for(const k of ["dependency_native_runs","generic_e1d7_recompiles","first707537_recompiles","Foundation_recompiles"])require(handoff[k]===0,"No accepted dependency rerun "+k);
  require(handoff.current_carrier===null&&handoff.current_execution===null&&handoff.actual_reader===null,"Handoff invents no future carrier or execution");
  pass("Exact accepted395 authority, original full epoch, selected eight-file projection and cumulative native cost history");
  return {handoff,root,peer,historicalPartial:partial,originalStage03,originalContext,originalAttempt:attempt,acceptedContext:accepted,excludedUncompiledPaths:excluded,prior,caps,remaining,historicalAuthorityRecord:FIXED.root,historicalPeerRecord:FIXED.peer,originalStage03Record:FIXED.stage,originalAttemptRecord:FIXED.attempt,checks,check_count:checks.length};
}

