/* Source-only actual-data verifier template. No I/O, native execution, archive acquisition,
   synthetic receipts, or host-schema inference. The caller must authenticate external_expected
   from the actual future host and its original log before invoking this function. */
function verifyCriticalAncestryRemainingTwoActual(input, U) {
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
require(obj(input)&&input.schema==="p196-critical-ancestry3-remaining2-after391-actual-input-v1","Wrong remaining-two actual input schema");
  require(obj(input.fixed_scope),"Missing fixed remaining-two scope");
  pinned(input.fixed_scope.record,{"bytes":75235,"computed_git_blob":"c14bab37835f9813e4a0f6632fbb636e910024af","sha256":"f95641e5e70c613b3d079a8c8aac08b7bb65a16f2489e3832a0385040097eca3"},"Fixed authority-bound remaining-two scope");
  const scope=hashText(input.fixed_scope.body,input.fixed_scope.record,"Fixed remaining-two scope").value;
  const targets=scope.targets,f=scope.foundation,fa=scope.foundation_authority,parent391=scope.parent391,acceptedFirst=scope.accepted_first;
  require(scope.schema==="p196-critical-ancestry3-remaining2-after391-spec-v1"&&targets.length===2,"Exact remaining-two component");
  same(targets.map(r=>r.module),["P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction","P196.Direct196Nongrowth.Actual196NineColumnImageExclusion"],"Two fresh targets, no accepted-first rerun");
  same(targets.map(r=>r.full_statements.map(s=>s.explicit_arguments)),[[5,5,0],[5]],"Four complete callers including zero-argument numeric endpoint");
  same(targets.map(r=>r.endpoints.length),[3,1],"Three then one complete fresh endpoints");
  same(scope.counts,{"fresh_modules":2,"new_full_endpoints":4,"explicit_arguments":15,"source_compiles":2,"same_object_replays":2,"full_audit_files":2,"native_stages":6,"retained_parent_objects":2,"retained_parent_context_files":5,"new_fixed_source_audit_files":4,"initial_context_objects":2,"initial_context_files":9,"final_context_objects":4,"final_context_files":11,"accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,"infrastructure_compiles":0,"canonical_ledger_entries_added":0,"primary_explicit_arguments":15,"supplemental_explicit_arguments":0,"full_audit_examples":4},"Exact2/5 to2/9 to4/11 and two compile/replay/audit triples");
  same(scope.infrastructure,[],"No new infrastructure");
  same(scope.source_control.logical_module_prior_attempts,[1,0],"One prior failed second-module attempt, no third-module attempt");
  same(scope.source_control.selected_source_native_attempts,[0,0],"Both currently selected fresh sources unattempted");
  require(scope.future_current_execution===null&&scope.future_carrier_authority===null&&scope.future_direct_input_validation===null,"Source scope cannot invent future current data");
  require(f.module==="P196.Foundations.LychrelDigitSums"&&pin(f.source).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&pin(f.object).computed_git_blob==="63f80c5d3211e3835241337b7622593246519fb3","Unchanged accepted Foundation pair");
  require(acceptedFirst.module==="P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor"&&pin(acceptedFirst.source).computed_git_blob==="70753793a21b5387db94a3e9893a549d782b6ec3"&&pin(acceptedFirst.object).computed_git_blob==="596afec2d235f46a41f5f87beb8604f7ee561567","Exact accepted first module/source/object");
  require(parent391.state==="ROOT_AND_PEER_BOUND_ACTUAL391_ACCEPTED_FIRST_ONLY"&&parent391.execution.terminal_conclusion==="failure","Genuine partial391 authority only");
  const authored=(w,expected,label)=>{
    require(obj(w)&&typeof w.body==="string","Missing fixed authored authority: "+label);
    pinned(w.record,expected,label+" selected identity");
    U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes)),pin(w.record),label+" whole original bytes");
    const value=JSON.parse(w.body);require(obj(value),label+" authored object");return value;
  };
  const projection=records=>Object.fromEntries(Object.entries(records).map(([path,r])=>[path,pin(r)]));
  const parentAuthority=authored(input.fixed_parent391_authority,parent391.root_admission_record,"Final Root391 accepted-prefix authority");
  const parentPeer=authored(input.fixed_parent391_peer,parent391.independent_review_record,"Independent391 accepted-prefix review");
  const assertions=(value,rows,label)=>{
    require(Array.isArray(rows)&&rows.length>=3,label+" exact authority assertions");
    for(const assertion of rows){
      require(Array.isArray(assertion.path)&&assertion.path.length>0,label+" nonempty authority path");
      let selected=value;for(const key of assertion.path){require(obj(selected)&&own(selected,key),label+" missing assertion path");selected=selected[key];}
      same(selected,assertion.equals,label+" "+assertion.path.join("."));
    }
  };
  assertions(parentAuthority,parent391.root_authority_assertions,"Root391");
  assertions(parentPeer,parent391.peer_authority_assertions,"Peer391");
  pinned(input.fixed_parent391_authority.record,{"bytes":28614,"computed_git_blob":"b6fe6400cfa719ab471bea1ef00a966f88e44662","sha256":"66291a2f4a45408dcfd8cb37695ebf7f86a157b78c7d42e089fcb8f1a8ed155b"},"Literal final Root391 authority");
  pinned(input.fixed_parent391_peer.record,{"bytes":45081,"computed_git_blob":"cf43740d6192936a207f984d212e359c4e8eba87","sha256":"f238385a8c3320362b4407b3706f5f834caa34435b829a0ab411ad39c1b188f9"},"Literal final independent391 authority");
  pinned(parentAuthority.independent_review_record,input.fixed_parent391_peer.record,"Root/peer391 join");
  same(parentAuthority.execution,parent391.execution,"Whole past391 execution");
  same(parentPeer.execution,Object.fromEntries([...Object.entries(parent391.execution).filter(([k])=>k!=="terminal_conclusion"),["terminal_outcome","FAILURE"]]),"Exact peer391 failed execution without relabeling");
  require(parentAuthority.full_batch_admission===false&&parentPeer.whole_component_admission===false,"No historical full-three acceptance");
  require(parentAuthority.accepted_prefix.module===acceptedFirst.module&&parentAuthority.accepted_prefix.full_endpoints===2&&parentAuthority.accepted_prefix.arguments===12,"Past first full6+6 only");
  same(parentAuthority.accepted_prefix.completed_stages,["01-compile","02-replay","03-audit"],"Original first triple only");
  require(parentAuthority.payload_files===417&&parentAuthority.regular_files===418&&parentAuthority.artifact.id===17990323326,"Current391 artifact authority");
  require(parentAuthority.artifact.bytes===parent391.archive.bytes&&parentAuthority.artifact.sha256===parent391.archive.sha256,"Whole391 exact archive descriptor");
  pinned(parentAuthority.primary_binding_record,parent391.primary_binding_record,"Whole391 original binding identity");
  require(parentAuthority.archive_body_held===false&&parentAuthority.binding_body_held===false&&parentAuthority.historical_nested_archive_extraction_authorized===false,"Past authority does not invent archive bodies or reopen historical carriers");
  same(projection(parentAuthority.native_original_records),projection(parent391.native_original_records),"All31 past native record pins");
  same(projection(parentAuthority.separate_original_records),projection(parent391.separate_original_records),"Both past host record pins");
  require(Object.keys(parent391.native_original_records).length===31&&Object.keys(parent391.separate_original_records).length===2,"Past33 originals distinct from current49+2");
  keys(parent391.accepted_context,[f.context_source,f.context_object,acceptedFirst.context_source,acceptedFirst.context_object,acceptedFirst.context_audit],"Exactly accepted Foundation plus first source/audit/object");
  same(projection(parentAuthority.accepted_context),projection(parent391.accepted_context),"Root exact accepted five identities");
  same(projection(parentPeer.accepted_context),projection(parent391.accepted_context),"Peer exact accepted five identities");
  for(const [path,expected]of Object.entries(scope.foundation_context))pinned(parent391.accepted_context[path],expected,"Unchanged Foundation authority "+path);
  for(const [path,expected]of [[acceptedFirst.context_source,acceptedFirst.source],[acceptedFirst.context_audit,acceptedFirst.audit],[acceptedFirst.context_object,acceptedFirst.object]])pinned(parent391.accepted_context[path],expected,"Unchanged accepted-first authority "+path);
  same(parentAuthority.excluded_uncompiled_context_paths,parent391.excluded_uncompiled_context_paths,"Four explicitly excluded pending texts");
  pinned(parentAuthority.original_stage03_original.record,parent391.native_original_records["stage-results/03-audit.json"],"Exact original391 stage03 pin");
  const original391Stage03=hashText(parentAuthority.original_stage03_original.body,parentAuthority.original_stage03_original.record,"Original391 stage03 whole bytes").value;
  require(original391Stage03.status==="PASS"&&original391Stage03.module===acceptedFirst.module&&original391Stage03.kind==="audit","Past accepted first full audit");
  same(original391Stage03.context_before,original391Stage03.context_after,"Past stage03 full nine-file epoch unchanged");
  const original391Context=original391Stage03.context_after;
  require(Object.keys(original391Context).length===9&&Object.keys(original391Context).filter(p=>p.endsWith(".olean")).length===2,"Original391 full2/9 epoch preserved");
  same(Object.keys(original391Context).filter(p=>!own(parent391.accepted_context,p)).sort(),[...parent391.excluded_uncompiled_context_paths].sort(),"Exactly four omitted uncompiled source/audit paths");
  for(const[path,expected]of Object.entries(parent391.accepted_context)){fingerprint(original391Context[path],"Original391 accepted path "+path);pinned(original391Context[path],expected,"Original391 selected bytes "+path);}
  same(parentPeer.original_stage03_context,original391Context,"Independent391 lossless original full epoch");
  pinned(parentAuthority.runtime_zip_record,parent391.exact_runtime_zip_record,"Exact current391 R95 archive");
  require(parent391.exact_runtime_zip_record.sha256===scope.runtime.zip_sha256&&parent391.exact_runtime_zip_record.bytes<=scope.runtime.zip_max_bytes,"Only exact approved R95 runtime");
  for(const[ti,row]of targets.entries()){
    const fixed=scope.fixed_input_files.find(x=>x.path===row.source.path);
    require(fixed,"Missing fixed fresh source");pinned(fixed,row.source,"Fixed fresh source");
    require(row.module!==f.module&&row.module!==acceptedFirst.module,"Accepted modules excluded from new stages");
    same(row.imports,[ti===0?acceptedFirst.module:targets[ti-1].module],"Exact immediate accepted/new predecessor import");
    same(row.source_axiom_endpoints,row.endpoints,"All fresh source endpoints queried");
    same(row.audit_axiom_endpoints,row.endpoints,"All imported audit endpoints queried");
    require(row.audit_examples===row.endpoints.length&&row.supplemental_explicit_arguments===0&&row.supplemental_statements.length===0,"All full primary callers only");
    require(row.prior_native_attempts===[1,0][ti]&&row.source_native_acceptance===null,"Logical failed-attempt provenance and no selected-source acceptance");
  }
  same(scope.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Unchanged allowed standard axioms");
  pass("Final391 Root/peer bind only the exact accepted first full6+6 and Foundation five-file projection, distinct from the failed whole batch");
  const prior=scope.prior_native_costs,budget=scope.native_group_caps;
  same(budget,{wall_seconds:1200,cpu_seconds:1200},"Unchanged cumulative group caps");
  same(prior,{attempts:3,wall_seconds:201,cpu_seconds:152},"Exact conservative cumulative391 charge");
  require(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1&&scope.limits.default_stack_unchanged===true,"Unchanged strict runtime limits");
  const availableGroupWall=budget.wall_seconds-prior.wall_seconds,availableGroupCPU=budget.cpu_seconds-prior.cpu_seconds;
  require(availableGroupWall===999&&availableGroupCPU===1048,"No cumulative budget reset");
  const original391Attempt=hashText(input.fixed_original391_attempt.body,input.fixed_original391_attempt.record,"Whole original391 attempt").value;
  pinned(input.fixed_original391_attempt.record,parent391.native_original_records["attempt-result.json"],"Exact past391 attempt record");
  require(original391Attempt.status==="FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"&&original391Attempt.last_started_stage==="04-compile","Past391 failed second compilation");
  keys(original391Attempt.accepted_fresh_modules,[acceptedFirst.module],"Only the original first module was accepted in391");
  keys(original391Attempt.present_fresh_objects,[acceptedFirst.module],"Only the first object survived original391");
  same(original391Attempt.accepted_fresh_modules[acceptedFirst.module].object,original391Context[acceptedFirst.context_object],"Original391 acceptance same first object epoch");
  same(original391Attempt.present_fresh_objects[acceptedFirst.module],original391Context[acceptedFirst.context_object],"Original391 attempt preserves accepted first object epoch");
  same(original391Attempt.prior_native_history,scope.retry_history,"Historical378 provenance retained literally");
  same(original391Attempt.current_retry_native_history,scope.retry_history385,"Historical385 provenance retained literally");
  same(original391Attempt.prior_native_costs,{attempts:2,wall_seconds:171,cpu_seconds:144},"Past391 previous cumulative charge");
  const oldCost=original391Attempt.native_costs;
  require(numericLexeme(oldCost.current_wall_seconds)==="29.500465899999995"&&numericLexeme(oldCost.current_measured_child_cpu_seconds)==="7.043462","Exact original391 measured decimal tokens");
  require(cmp(oldCost.current_wall_seconds,29)>0&&cmp(oldCost.current_wall_seconds,30)<=0&&cmp(oldCost.current_measured_child_cpu_seconds,7)>0&&cmp(oldCost.current_measured_child_cpu_seconds,8)<=0,"Exact positive conservative391 ceilings");
  same(parentAuthority.previous_charged_native_costs,original391Attempt.prior_native_costs,"Root retained prior charges");
  same(parentAuthority.current_conservative_charge,{attempts:1,wall_seconds:30,cpu_seconds:8},"Root current391 ceilings");
  same(parentAuthority.charged_prior_native_costs,prior,"Root cumulative prior3/201/152");
  same(parentPeer.cumulative_conservative_debit,prior,"Independent cumulative prior3/201/152");
  same(parentAuthority.remaining_native_budget,{wall_seconds:999,cpu_seconds:1048},"Root exact remaining native budget");
  require(parentAuthority.charged_integers_are_measurements===false,"Conservative charges are not measured durations");
  const history391=scope.retry_history391;
  same(history391.execution,parent391.execution,"Additive actual391 retry provenance");
  pinned(history391.root_authority_record,input.fixed_parent391_authority.record,"Additive exact Root391 authority");
  pinned(history391.independent_review_record,input.fixed_parent391_peer.record,"Additive exact peer391 authority");
  pinned(history391.original_attempt_record,input.fixed_original391_attempt.record,"Additive exact original attempt");
  same(history391.measured_cost_lexemes,parentAuthority.measured_current_cost_lexemes,"Original measurement lexemes retained");
  same(history391.previous_charge,parentAuthority.previous_charged_native_costs,"Additive previous debit");
  same(history391.current_charge,parentAuthority.current_conservative_charge,"Additive current debit");
  same(history391.cumulative_charge,prior,"Additive exact cumulative debit");
  same(history391.remaining_budget,parentAuthority.remaining_native_budget,"Additive remaining budget");
  require(history391.charged_integers_are_measurements===false&&history391.method==="EXACT_POSITIVE_DECIMAL_CEILING"&&history391.retained_first_new_native_runs===0&&history391.failed_second_object_installed===false,"No historical first rerun or failed-object installation");
  const checkPriorReceipt=(r,label)=>{
    same(r.native_group_caps,budget,label+" exact cumulative caps");
    same(r.prior_native_costs,prior,label+" exact conservative prior");
    same(r.prior_native_history,scope.retry_history,label+" original378 history");
    same(r.current_retry_native_history,scope.retry_history385,label+" original385 history");
    same(r.continuation391_native_history,history391,label+" distinct391 continuation history");
  };
  const checkCosts=(r,label,atAcceptance)=>{
    keys(r,["prior_wall_seconds","prior_cpu_seconds","current_wall_seconds","current_measured_child_cpu_seconds","wall_cap_seconds","cpu_cap_seconds"],label+" actual cost fields");
    require(r.prior_wall_seconds===201&&r.prior_cpu_seconds===152&&r.wall_cap_seconds===1200&&r.cpu_cap_seconds===1200,label+" prior-inclusive caps");
    require(cmp(r.current_wall_seconds,0)>=0&&cmp(r.current_measured_child_cpu_seconds,0)>=0,label+" nonnegative measured costs");
    if(atAcceptance){between(r.current_wall_seconds,0,availableGroupWall,label+" acceptance wall within1200",false,true);between(r.current_measured_child_cpu_seconds,0,availableGroupCPU,label+" child CPU within1200",false,true);}
  };
  pass("Historical378 and385 remain literal; exact391 measurements add conservative30/8 once to3/201/152");
require(obj(input.fixed_binding_template),"Missing exact inactive remaining-two template");
  pinned(input.fixed_binding_template.record,{"bytes":1511,"computed_git_blob":"d0152e66c3b04e12fdb9066e9932a5b406f586b5","sha256":"e3eae41358356cbcfe2407c200fd574fdc6d2c953ea74fd03960ecff65272c3b"},"Fixed remaining-two inactive template");
  const inactive=hashText(input.fixed_binding_template.body,input.fixed_binding_template.record,"Fixed remaining-two template").value;
  require(inactive.state==="INACTIVE_SOURCE_ONLY_GENUINE391_ACCEPTED_PREFIX_BOUND_NO_CURRENT_EXECUTION","Literal inactive source state");
  const e=input.external_expected;
  require(obj(e),"Missing mandatory externally authenticated current host/execution/input authority");
  keys(e,["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","host_input_validation_original","current_carrier_expected","materialization_paths","raw_file_records"],"Exact22 external current slots");
  for(const k of ["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record"])pin(e[k]);
  for(const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])require(hex40(e[k]),"Unbound external "+k);
  for(const k of ["run_id","job_id"])require(Number.isSafeInteger(e[k])&&e[k]>0,"Unbound external "+k);
  require(e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Unbound current attempt/terminal outcome");
  require(e.run_id!==parent391.execution.run_id&&e.job_id!==parent391.execution.job_id&&e.source_commit!==parent391.execution.source_commit,"Original391 cannot be current remaining-two execution");
  for(const k of ["workflow_name","job_name","os_defpath"])require(typeof e[k]==="string"&&e[k].length>0,"Unbound external "+k);
  safeAbs(e.runner_temp,"runner_temp");
  require(obj(e.component_binding_original)&&obj(e.host_input_validation_original),"Both genuine current binding and input-validation originals required");
  const binding=hashText(e.component_binding_original.body,e.component_binding_original.record,"Original current component binding").value;
  const validation=hashText(e.host_input_validation_original.body,e.host_input_validation_original.record,"Original current391 input-validation receipt").value;
  const execution=["source_commit","base_commit","run_id","job_id","attempt"];
  const currentExecution=Object.fromEntries(execution.map(k=>[k,e[k]]));
  for(const k of [...execution,"workflow_name","job_name"])same(binding[k],e[k],"Current binding/external "+k);
  require(binding.schema==="p196-critical-ancestry3-remaining2-after391-run-binding-v1"&&binding.state==="ROOT_BOUND_AUTHENTICATED_CURRENT391_ACCEPTED_PREFIX_FOR_REMAINING_TWO"&&binding.supplier_mode==="RESTORE_TWO_CURRENT391_OBJECTS_BUILD_TWO_NEW","Inactive or wrong remaining-two binding");
  require(binding.provider_requests_by_component===0&&binding.accepted_dependency_native_runs===0&&binding.current_native_prior_attempts===3,"No provider or accepted-dependency native work; cumulative three prior attempts");
  same(binding.root_input_review,e.host_source_review,"Root current host-source review");
  same(binding.current_host_source_review,e.host_source_review,"Same reviewed current host source");
  pinned(binding.controller_record,{"bytes":27458,"computed_git_blob":"af8118189fc6fa5d61b9c6a8d3321217af5eba09","sha256":"fe21aaaa501199b7b767f624476cbd0833a06cb6e201bfa5b2f3e95fdc2cc54c"},"Exact selected remaining-two controller");
  pinned(binding.scope_record,input.fixed_scope.record,"Exact selected remaining-two scope");
  pinned(binding.root_parent_admission_record,parent391.root_admission_record,"Exact Root391 authority in current binding");
  pinned(binding.independent_parent_review_record,parent391.independent_review_record,"Exact peer391 authority in current binding");
  keys(binding,Object.keys(inactive),"Exact24 native binding fields");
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
  require(!binding.whole_current_carrier_custody.startsWith(e.runner_temp+"/"+scope.paths.work_directory+"/"),"Whole391 carrier cannot be inside mutable native work");
  pinned(binding.current_carrier_record,e.current_carrier_expected,"Externally authenticated current391 whole carrier");
  require(e.current_carrier_expected.bytes===parent391.archive.bytes&&e.current_carrier_expected.sha256===parent391.archive.sha256,"Only exact original391 primary allowed");
  require(binding.current_carrier_record.bytes>0&&binding.current_carrier_record.bytes<=scope.limits.carrier_max_bytes,"Finite whole391 carrier bound");
  pinned(e.host_input_validation_original.record,binding.host_input_validation_record,"Whole separate exported input validation equals native binding");
  require(pin(e.host_input_validation_original.record).bytes>0&&pin(e.host_input_validation_original.record).bytes<=scope.limits.small_input_bytes,"Bounded complete current input receipt");
  require(validation.schema==="p196-critical-ancestry3-current391-input-validation-v1"&&validation.status==="WHOLE391_AUTHENTICATED_ACCEPTED_FIRST_CONTEXT_2_OBJECTS_5_FILES_SELECTED","Literal direct391 input-validation schema/status");
  require(obj(validation.current_execution),"Missing current input-validation execution");
  for(const k of execution)same(validation.current_execution[k],e[k],"Current receipt/external execution "+k);
  same(validation.parent_execution,parent391.execution,"Current input receipt retains original failed391 execution separately");
  pinned(validation.current_carrier_record,binding.current_carrier_record,"Validation/current whole391 carrier identity");
  pinned(validation.primary_binding_record,parent391.primary_binding_record,"Validation/original391 primary inventory");
  pinned(validation.original_stage03_record,parent391.native_original_records["stage-results/03-audit.json"],"Validation/original391 completed stage03 identity");
  same(validation.original_stage03_context,original391Context,"Validation preserves complete original nine-file epoch");
  same(projection(validation.accepted_context),projection(parent391.accepted_context),"Validation selects only five admitted byte identities");
  same([...validation.excluded_uncompiled_context_paths].sort(),[...parent391.excluded_uncompiled_context_paths].sort(),"Validation excludes only four pending texts");
  same(projection(validation.native_original_records),projection(parent391.native_original_records),"Validation retains all31 historical native original pins");
  same(projection(validation.separate_original_records),projection(parent391.separate_original_records),"Validation retains both historical binding/copy originals separately");
  pinned(validation.root_admission_record,parent391.root_admission_record,"Current validation/Root391");
  pinned(validation.independent_review_record,parent391.independent_review_record,"Current validation/peer391");
  pinned(validation.exact_runtime_zip_record,parent391.exact_runtime_zip_record,"Only exact current391 R95 runtime ZIP");
  require(obj(validation.runtime_materialization)&&validation.runtime_materialization.manifest_sha256===scope.runtime.manifest_sha256&&validation.runtime_materialization.regular_file_count===scope.runtime.regular_file_count,"Exact approved R95 materialization");
  require(validation.all_original_members_authenticated===true&&validation.failed_stage04_context_after_is_null===true&&validation.failed_stage04_process_is_null===true,"Complete originals and genuine failed-stage NULL boundaries");
  for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","provider_requests_by_native_component"])require(validation[k]===0,"Direct391 no-rerun/no-extraction "+k);
  pass("Current binding and separate input-validation original join actual execution and exact admitted391 context; outer archive authentication remains external");
  const stageRows=[],names=["compiler-before-native"];
  for(let i=0;i<targets.length;i++)for(let k=0;k<3;k++){
    const number=3*i+k+1,kind=["compile","replay","audit"][k],name=String(number).padStart(2,"0")+"-"+kind;
    stageRows.push({number,kind,name,row:targets[i],target_index:i});names.push(name);
  }
  names.push("compiler-after-native");
  const stageNames=stageRows.map(s=>s.name),byStage=Object.fromEntries(stageRows.map(s=>[s.name,s]));
  const expectedSuccess=["accepted391-parent-validation.json"];
  for(const n of names){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedSuccess.push("stages/"+n+"/"+tail);
    if(n.startsWith("compiler-"))expectedSuccess.push(n+".json");
    else expectedSuccess.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
  }
  expectedSuccess.push("critical-ancestry3-remaining2-acceptance.json","attempt-result.json");
  require(expectedSuccess.length===49&&new Set(expectedSuccess).size===49,"Exact49 remaining-two original member set");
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
  require(Object.keys(raw).length<=49,"Remaining-two native raw file bound");
  if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0,"Successful output lacks exact49 raw originals: "+missingSuccess.join(","));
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
    keys(out,row.endpoints,"Exactly the qualified ancestry3 target endpoints");
    for (const list of Object.values(out)) require(list.every(x=>scope.allowed_axioms.includes(x)),"Disallowed axiom");
    return out;
  }

  const attempted=stageNames.filter(n=>own(values,"stage-results/"+n+".json"));
  same(attempted,stageNames.slice(0,attempted.length),"Only the actual contiguous native prefix");
  const attempt=needJSON("attempt-result.json");
  require(attempt.schema==="p196-critical-ancestry3-remaining2-attempt-v1","Attempt schema");
  sameExecution(attempt,"Attempt execution");
  checkPriorReceipt(attempt,"Attempt");
  if (own(values,"critical-ancestry3-remaining2-acceptance.json"))
    checkPriorReceipt(needJSON("critical-ancestry3-remaining2-acceptance.json"),"Acceptance");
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
  if (observedCompilers["after-native"]) require(attempted.length===6 && Object.values(stages).every(r=>r.status==="PASS"),"After-native compiler without all six passing native stages");
  if(observedCompilers["before-native"]&&observedCompilers["after-native"])same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity,"Unchanged exact compiler executable epoch");
  let previousAggregate=null;
  for (const name of names) if (observedProcesses[name]) {
    const value=observedProcesses[name].aggregate_wall_seconds;
    if (previousAggregate!==null) require(cmp(value,previousAggregate)>=0,"Nonmonotone original process sequence");
    previousAggregate=value;
  }
const haveParent=own(values,"accepted391-parent-validation.json");
  let parent=null,baseEpoch=null,finalEpoch=null;
  if(haveParent){
    parent=values["accepted391-parent-validation.json"];
    require(parent.schema==="p196-critical-ancestry3-accepted391-parent-validation-v1"&&parent.status==="AUTHENTICATED_ORIGINAL391_FIRST_TRIPLE_RESTORED_TWO_OBJECTS_FIVE_FILES","Literal admitted391 parent validation");
    keys(parent,["schema","status","parent_execution","root_admission_record","independent_review_record","current_input_validation_record","original_stage03_record","original_stage03_context","accepted_context_identity","restored_parent_context_epoch","restored_parent_object_epoch","excluded_uncompiled_context_paths","original_native_records","original_separate_records","original391_batch_outcome","failed_stage04_process_is_null","failed_stage04_context_after_is_null","accepted_first_object_preserved","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","provider_requests_by_component","canonical_ledger_written","initial_context_records","new_source_audit_files","current_carrier_record"],"Exact27 parent-validation fields");
    same(parent.parent_execution,parent391.execution,"Parent validation preserves original391 execution");
    pinned(parent.root_admission_record,parent391.root_admission_record,"Parent validation final Root391");
    pinned(parent.independent_review_record,parent391.independent_review_record,"Parent validation final peer391");
    pinned(parent.current_input_validation_record,e.host_input_validation_original.record,"Native validation joins whole separate host input-validation original");
    pinned(parent.original_stage03_record,parent391.native_original_records["stage-results/03-audit.json"],"Native parent validation exact original391 completed audit");
    same(parent.original_stage03_context,original391Context,"Native parent validation retains full historical nine-file epoch");
    same(projection(parent.accepted_context_identity),projection(parent391.accepted_context),"Native exact five admitted byte identities");
    same(parent.excluded_uncompiled_context_paths,parent391.excluded_uncompiled_context_paths,"Same four excluded pending source/audit texts");
    same(projection(parent.original_native_records),projection(parent391.native_original_records),"Native validation retains all31 past native pins");
    same(projection(parent.original_separate_records),projection(parent391.separate_original_records),"Native validation retains both past host pins");
    require(parent.original391_batch_outcome==="FAILURE"&&parent.failed_stage04_process_is_null===true&&parent.failed_stage04_context_after_is_null===true&&parent.accepted_first_object_preserved===true,"Past391 failure and first-object qualification retained");
    for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","provider_requests_by_component"])require(parent[k]===0,"Parent validation zero operation "+k);
    require(parent.canonical_ledger_written===false&&parent.new_source_audit_files===4,"No ledger and exactly four new fixed source/audit files");
    fingerprint(parent.current_carrier_record,"Whole current391 carrier",scope.limits.carrier_max_bytes);
    pinned(parent.current_carrier_record,binding.current_carrier_record,"Native whole391 current identity");
    baseEpoch=parent.restored_parent_context_epoch;
    keys(baseEpoch,Object.keys(parent391.accepted_context),"Exactly five restored accepted paths");
    require(Object.keys(baseEpoch).length===5&&Object.keys(baseEpoch).filter(p=>p.endsWith(".olean")).length===2,"Full current2/5 parent epoch");
    for(const[path,expected]of Object.entries(parent391.accepted_context)){fingerprint(baseEpoch[path],"Restored accepted path "+path);pinned(baseEpoch[path],expected,"Restored exact accepted bytes "+path);}
    keys(parent.restored_parent_object_epoch,[f.module,acceptedFirst.module],"Exactly two restored accepted objects");
    same(parent.restored_parent_object_epoch[f.module],baseEpoch[f.context_object],"Foundation module/path same current epoch");
    same(parent.restored_parent_object_epoch[acceptedFirst.module],baseEpoch[acceptedFirst.context_object],"Accepted first module/path same current epoch");
    keys(parent.initial_context_records,[...Object.keys(baseEpoch),...targets.flatMap(r=>[r.context_source,r.context_audit])],"Exact initial2/9 source/audit context");
    for(const path of Object.keys(baseEpoch))same(parent.initial_context_records[path],baseEpoch[path],"Initial unchanged accepted epoch "+path);
    for(const row of targets){fingerprint(parent.initial_context_records[row.context_source],"Initial new source");fingerprint(parent.initial_context_records[row.context_audit],"Initial full audit");pinned(parent.initial_context_records[row.context_source],row.source,"Exact selected fresh source");pinned(parent.initial_context_records[row.context_audit],row.audit,"Literal complete imported audit");}
    pass("Only the accepted Foundation and first triple five files are restored; complete historical nine-file epoch remains separately authenticated");
  }
  if(attempted.length){
    require(baseEpoch,"Native stage without original accepted391 parent validation");
    const initial=stages["01-compile"].context_before;
    keys(initial,[...Object.keys(baseEpoch),...targets.flatMap(r=>[r.context_source,r.context_audit])],"Exact initial2/9 context");
    for(const path of Object.keys(baseEpoch))same(initial[path],baseEpoch[path],"Same restored parent epoch "+path);
    for(const row of targets){
      fingerprint(initial[row.context_source],"New source");fingerprint(initial[row.context_audit],"Full audit");
      pinned(initial[row.context_source],row.source,"Exact new source initial");pinned(initial[row.context_audit],row.audit,"Exact complete audit initial");
    }
    same(parent.initial_context_records,initial,"Original accepted391 validation and first stage initial epoch");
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
    pass("Initial2/9, sequential3/10 then4/11 with immutable accepted Foundation/first module and same-object replay/audit");
  }
  const numericTokens={};
  for (const [name,a] of Object.entries(analyses)) numericTokens[name]={
    record:pin(e.raw_file_records[name]),tokens:a.number_tokens
  };
const common={
    schema:"p196-critical-ancestry3-remaining2-after391-original-data-verification-v1",
    scope:"TWO_NEW_NATIVE_TRIPLES_AGAINST_EXTERNALLY_AUTHENTICATED_CURRENT391_INPUT",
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
    parent391_authority_record:pin(input.fixed_parent391_authority.record),
    parent391_independent_record:pin(input.fixed_parent391_peer.record),
    parent391_execution:parent391.execution,
    historical391_original_stage03_record:pin(parent391.native_original_records["stage-results/03-audit.json"]),
    historical391_full_nine_file_context:original391Context,
    accepted_parent_context:projection(parent391.accepted_context),
    historical391_raw_records:projection(parent391.native_original_records),
    historical391_separate_records:projection(parent391.separate_original_records),
    accepted_first_module:acceptedFirst.module,
    accepted_first_object_record:pin(acceptedFirst.object),
    accepted_first_full_endpoints_retained_without_rerun:acceptedFirst.endpoints,
    accepted_first_new_native_runs:0,
    accepted_dependency_native_runs:0,
    current_carrier_expected:pin(e.current_carrier_expected),
    current_physical_carrier_artifact:parent391.archive,
    historical_archive_extractions:0,
    prior_native_costs:prior,native_group_caps:budget,
    current_native_group_budget_after_prior:{wall_seconds:availableGroupWall,cpu_seconds:availableGroupCPU},
    prior_native_history:scope.retry_history,
    current_retry_native_history:scope.retry_history385,
    continuation391_native_history:scope.retry_history391,
    prior_charge_is_conservative_ceiling:true,prior_cpu_debit_is_measurement:false,final_cpu_measurement:null,
    old_proof_suites_executed:0,native_processes_executed_by_verifier:0,
    no_future_originals_synthesized:true,
    checks,check_count:checks.length
  };
  require(obj(attempt.accepted_fresh_modules)&&obj(attempt.present_fresh_objects),"Explicit partial/accepted maps required");
  const targetByModule=Object.fromEntries(targets.map(r=>[r.module,r]));
  for(const m of Object.keys(attempt.present_fresh_objects)){
    require(own(targetByModule,m),"Only the two fresh target objects may be listed");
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
    require(attempt.status==="FAILED_NO_FULL_REMAINING2_ACCEPTANCE"||attempt.status==="ANCESTRY_REMAINING2_TWO_MODULES_FOUR_FULL_ENDPOINTS15_ACCEPTED","Unknown actual failure-bound attempt state");
    return {...common,status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION",
      full_component_admission:false,attempt_status:attempt.status,failure:attempt.failure,
      completed_stage_statuses:attempt.completed_stage_records,present_fresh_objects:attempt.present_fresh_objects,
      diagnostic_accepted_fresh_modules:attempt.accepted_fresh_modules,
      original_acceptance_present:own(values,"critical-ancestry3-remaining2-acceptance.json"),
      raw_export_errors:attempt.raw_export_errors,no_missing_context_or_stream_reconstructed:true};
  }
  require(haveParent&&attempted.length===6&&Object.values(stages).every(r=>r.status==="PASS"),"Incomplete successful two-module native scope");
  keys(observedCompilers,["before-native","after-native"],"Both exact compiler observations");
  const a=needJSON("critical-ancestry3-remaining2-acceptance.json");
  require(a.schema==="p196-critical-ancestry3-remaining2-scoped-acceptance-v1"&&a.status==="ANCESTRY_REMAINING2_TWO_MODULES_FOUR_FULL_ENDPOINTS15_ACCEPTED","Literal remaining-two scoped acceptance");
  sameExecution(a,"Acceptance execution");
  same(a.foundation_authority,fa,"Acceptance exact historical Foundation authority");
  pinned(a.current_input_validation_record,e.host_input_validation_original.record,"Acceptance exact whole current input-validation original");
  same(a.original391_stage03_context,original391Context,"Acceptance retains original391 full nine-file epoch");
  same(a.accepted391_authority,parent391,"Acceptance exact admitted391 authority");
  const expectedCounts={fresh_module_count:2,fresh_full_endpoint_count:4,fresh_explicit_arguments:15,
    fresh_primary_explicit_arguments:15,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:4,
    fresh_source_compilations:2,fresh_same_object_replays:2,fresh_full_imported_audits:2,
    retained_parent_objects:2,retained_parent_context_files:5,retained_prefix_recompilations:0,
    retained_prefix_replays:0,retained_prefix_audit_reruns:0,other_parent_project_objects_installed:0,
    final_context_objects:4,final_context_files:11,canonical_ledger_entries_added:0,provider_requests_by_component:0};
  for(const[k,v]of Object.entries(expectedCounts))require(a[k]===v,"Acceptance exact count "+k);
  require(a.canonical_replay_key===null&&a.canonical_ledger_written===false&&a.trace_synthesized===false,"Acceptance no ledger or synthesized trace");
  same(a.parent_context_epoch,baseEpoch,"Acceptance same current accepted five-file epoch");
  same(a.final_context_records,finalEpoch,"Acceptance same final11 epoch");
  require(Object.keys(finalEpoch).length===11&&Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===4,"Exact final4 objects/11 files");
  same(a.whole_current_carrier,parent.current_carrier_record,"Whole current391 carrier same complete epoch");
  same(a.compiler_observations,observedCompilers,"Acceptance actual compiler originals");
  same(a.current_stage_records,attempt.completed_stage_records,"Acceptance/attempt six original stage references");
  keys(a.fresh_modules,targets.map(r=>r.module),"Exactly two new accepted consumers");
  const newObjectRecords={};
  for(const[ti,row]of targets.entries()){
    const fresh=a.fresh_modules[row.module],auditName=String(3*ti+3).padStart(2,"0")+"-audit";
    require(fresh.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&fresh.canonical_replay_key===null&&fresh.ledger_written===false&&fresh.trace===null,"Fresh module qualification");
    pinned(fresh.source,row.source,"Fresh exact source");
    same(fresh.object,finalEpoch[row.context_object],"Final same compiled/replayed/audited object");
    same(fresh.endpoints,row.endpoints,"Exact fully qualified endpoints");
    same(fresh.full_statements,row.full_statements,"Literal complete5/5/0/5 type/call/argument order");
    same(fresh.supplemental_statements,row.supplemental_statements,"No supplemental interfaces");
    require(fresh.full_audit_example_count===row.audit_examples&&fresh.primary_explicit_arguments===row.primary_explicit_arguments&&fresh.supplemental_explicit_arguments===0&&fresh.source_axiom_query_count===row.source_axiom_endpoints.length&&fresh.source_axiom_query_status===row.source_axiom_query_status,"Exact ancestry3 complete callers and all source queries");
    same(fresh.source_observed_axioms,stages[String(3*ti+1).padStart(2,"0")+"-compile"].observed_axioms,"Accepted exact source axiom map");
    same(fresh.observed_axioms,stages[auditName].observed_axioms,"Accepted exact audited axiom map");
    newObjectRecords[row.module]=pin(fresh.object);
  }
  checkCosts(a.native_costs,"Acceptance",true);
  checkCosts(attempt.native_costs,"Final attempt",false);
  require(attempt.status===a.status&&attempt.failure===null&&attempt.last_started_stage==="compiler-after-native"&&attempt.raw_export_errors.length===0,"Successful final attempt/export");
  same(attempt.accepted_fresh_modules,a.fresh_modules,"Final attempt accepted map");
  keys(attempt.present_fresh_objects,targets.map(r=>r.module),"Exactly two observed successful objects");
  for(const row of targets)same(attempt.present_fresh_objects[row.module],a.fresh_modules[row.module].object,"Same final object in attempt");
  require(cmp(attempt.native_costs.current_wall_seconds,a.native_costs.current_wall_seconds)>=0&&cmp(attempt.native_costs.current_measured_child_cpu_seconds,a.native_costs.current_measured_child_cpu_seconds)>=0,"Attempt cost observations follow acceptance");
  pass("Actual two-module/four full endpoints15 acceptance, exact final11 and zero accepted-first native reruns");
  return {...common,checks,check_count:checks.length,status:"MATCHED_CRITICAL_ANCESTRY_REMAINING2_ORIGINALS_PENDING_ROOT_HOST_ADMISSION",
    full_component_originals_matched:true,full_host_or_archive_admission:false,
    actual_acceptance_record:rawPin("critical-ancestry3-remaining2-acceptance.json"),
    accepted_modules:targets.map(r=>r.module),new_object_records:newObjectRecords,
    full_endpoints:targets.flatMap(r=>r.endpoints),full_statements:targets.flatMap(r=>r.full_statements),
    explicit_arguments:15,native_stages:6,compiler_observation_count:2,
    parent_context_files:5,initial_context_files:9,final_context_files:11,
    parent_objects:2,final_objects:4,canonical_replay_key:null,canonical_ledger_entries_added:0,
    native_costs:a.native_costs,attempt_native_costs:attempt.native_costs,
    final_cpu_measurement:a.native_costs.current_measured_child_cpu_seconds,
    aggregate_native_wall_lexeme:numericLexeme(a.native_costs.current_wall_seconds)};


}
