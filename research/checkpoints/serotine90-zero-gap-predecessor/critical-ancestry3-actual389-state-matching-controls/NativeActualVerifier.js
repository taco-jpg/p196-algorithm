/* Source-only actual-data verifier template. No I/O, native execution, archive acquisition,
   synthetic receipts, or host-schema inference. The caller must authenticate external_expected
   from the actual future host and its original log before invoking this function. */
function verifyCriticalAncestry3Recovery385Actual(input, U) {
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
  require(obj(input) && input.schema === "p196-critical-ancestry3-recovery385-actual-input-v1", "Wrong ancestry3 actual input schema");
  require(obj(input.fixed_scope), "Missing fixed ancestry3 scope");
  pinned(input.fixed_scope.record,{"bytes":56772,"computed_git_blob":"a52234ceac304b6dfc28ec571af82e3aad8d379b","sha256":"07dd4c492fc1d96a2fa605869ccf04f7aaa34e48cc7dadbbbdd8a44ccac1dac8"},"frozen repaired ancestry3 scope");
  const scope=hashText(input.fixed_scope.body,input.fixed_scope.record,"fixed ancestry3 scope").value;
  const targets=scope.targets,f=scope.foundation,fa=scope.foundation_authority;
  require(scope.schema==="p196-critical-ancestry3-strict-foundation-spec-v1"&&targets.length===3&&scope.counts.fresh_modules===3&&scope.counts.new_full_endpoints===6&&scope.counts.explicit_arguments===27&&scope.counts.native_stages===9,"Exact three-module six-endpoint ancestry3 scope");
  same(targets.map(r=>r.full_statements.map(s=>s.explicit_arguments)),[[6,6],[5,5,0],[5]],"Complete six callers including the zero-argument numeric endpoint");
  same(targets.map(r=>r.module),["P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor","P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction","P196.Direct196Nongrowth.Actual196NineColumnImageExclusion"],"Exact sequential ancestry dependency order");
  same(targets.map(r=>r.endpoints.length),[2,3,1],"Two then three then one complete endpoints");
  require(scope.counts.retained_parent_objects===1&&scope.counts.retained_parent_context_files===2&&scope.counts.initial_context_objects===1&&scope.counts.initial_context_files===8&&scope.counts.final_context_objects===4&&scope.counts.final_context_files===11,"Exact1/2 then1/8 then4/11 strict context");
  same(scope.infrastructure,[],"No new infrastructure module");
  same(Object.keys(scope.foundation_context).sort(),[f.context_source,f.context_object].sort(),"Exactly the accepted Foundation source/object pair");
  require(f.module==="P196.Foundations.LychrelDigitSums"&&f.context_source==="P196/Foundations/LychrelDigitSums.lean"&&f.context_object==="P196/Foundations/LychrelDigitSums.olean","Literal sole accepted module paths");
  require(pin(f.source).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&pin(f.object).computed_git_blob==="63f80c5d3211e3835241337b7622593246519fb3","Literal accepted R95 Foundation pair");
  for(const[ti,row]of targets.entries()){
    const fixed=scope.fixed_input_files.find(x=>x.path===row.source.path);
    require(fixed,"Missing fixed selected source");pinned(fixed,row.source,"Fixed/selected source identity");
    require(row.module!==f.module,"Accepted Foundation cannot be a fresh target");
    same(row.imports,[ti===0?f.module:targets[ti-1].module],"Exact direct predecessor import");
    same(row.source_axiom_endpoints,row.endpoints,"Every source endpoint is queried");
    same(row.audit_axiom_endpoints,row.endpoints,"Every imported audit endpoint is queried");
    require(row.audit_examples===row.endpoints.length&&row.supplemental_explicit_arguments===0&&row.supplemental_statements.length===0,"Exact complete primary calls without supplemental examples");
    require(row.prior_native_attempts===[2,0,0][ti]&&row.source_native_acceptance===null,"Two failed first-module attempts; no invented selected-source acceptance");
  }
  const authored=(w,expected,label)=>{
    require(obj(w)&&typeof w.body==="string","Missing fixed authored authority: "+label);
    pinned(w.record,expected,label+" selected identity");
    U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes)),pin(w.record),label+" whole original bytes");
    const value=JSON.parse(w.body);require(obj(value),label+" authored object");return value;
  };
  const authority=authored(input.fixed_foundation_authority,fa.record,"Foundation copy-only authority");
  const historicalRoot=authored(input.fixed_admitted25_root,fa.root_admission_record,"historical admitted25 Root");
  const historicalPeer=authored(input.fixed_admitted25_peer,fa.independent_review_record,"historical admitted25 peer");
  require(authority.schema==="p196-root179-critical-ancestry3-foundation-authority-v1"&&authority.status==="EXISTING_ACCEPTED_R95_FOUNDATION_SOURCE_OBJECT_BINDING_NO_CURRENT_COPY","Literal historical Foundation authority");
  same(authority.module,f.module,"Historical sole module");pinned(authority.source,f.source,"Historical Foundation source");pinned(authority.object,f.object,"Historical Foundation object");
  same(authority.admitted_parent,fa.admitted_parent,"Historical accepted25 execution");
  same(authority.runtime,scope.runtime,"Same accepted R95 runtime");
  same(authority.compact_record,fa.compact_record,"Literal exact compact source identity");
  require(authority.current_carrier===null&&authority.current_copy_receipt===null&&authority.current_native_execution===null&&fa.current_copy_receipt===null,"Historical source authority does not invent the current copy");
  require(historicalRoot.schema==="p196-root179-original317-scoped-native-admission-v1"&&historicalRoot.status==="ROOT_SCOPED_NATIVE_ACCEPTANCE"&&historicalPeer.schema==="p196-original317-independent-native-review-v1"&&historicalPeer.status==="PASS_SCOPED_NATIVE4_FULL5_69","Literal historical Root/peer authority schemas");
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt"]){same(historicalRoot[k],fa.admitted_parent[k],"Historical Root execution "+k);same(historicalPeer.original_execution[k],fa.admitted_parent[k],"Historical peer execution "+k);}
  require(Object.keys(historicalRoot.retained_context).length===60&&Object.keys(historicalPeer.final60_context).length===60&&Object.keys(historicalPeer.final25_objects).length===25,"Complete historical authority retained as history");
  for(const[path,expected]of Object.entries(scope.foundation_context)){pinned(historicalRoot.retained_context[path],expected,"Historical Root Foundation bytes "+path);pinned(historicalPeer.final60_context[path],expected,"Historical peer Foundation bytes "+path);}
  pinned(historicalPeer.final25_objects[f.module],f.object,"Historical same Foundation object");
  require(historicalRoot.canonical_ledger_written===false,"No canonical ledger transfer");
  pass("Exact accepted R95 Foundation source/object authority only; the other24 objects and historical epochs are not restored");
  const prior=scope.prior_native_costs,budget=scope.native_group_caps;
  same(budget,{wall_seconds:1200,cpu_seconds:1200},"Ancestry3 cumulative group caps");
  same(prior,{attempts:2,wall_seconds:171,cpu_seconds:144},"Conservative cumulative charges from genuine failed378 and failed385");
  const prior378={attempts:1,wall_seconds:154,cpu_seconds:141};
  require(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800,"Unchanged recorded nominal aggregate limits");
  const availableGroupWall=budget.wall_seconds-prior.wall_seconds,availableGroupCPU=budget.cpu_seconds-prior.cpu_seconds;
  const failureAuthority=authored(input.fixed_prior_failure_authority,{"bytes":23273,"computed_git_blob":"b901a450ee3c69af6663bf69816abe8f1a882f0f","sha256":"4650ba540e41f8eb5faaa73654bf6b1e59a5d10aecfe28c3dda259a0621f4610"},"genuine failed378 recovery authority");
  const failureRoot=authored(input.fixed_prior_failure_root,{"bytes":22768,"computed_git_blob":"c662b3cccf87f877080ff78a0b4c9fcaa10ee962","sha256":"fc484d7698b0c70c11aeb8d0dcf4cf355d2d07eaef890c4324ae69d9457cfeab"},"genuine failed378 final Root diagnostic");
  const failurePeer=authored(input.fixed_prior_failure_peer,{"bytes":13573,"computed_git_blob":"4a6b1c8829efc53f38fe5251bb3c200544932b1b","sha256":"abf89ee3a390fb7628c1eee4684a36680484d2095cd664237f1879952bd0b627"},"genuine failed378 independent412 diagnostic");
  require(failureAuthority.state==="ROOT_REVIEWED_FAILED_378_CUSTODY_NO_NATIVE_ADMISSION"&&failureRoot.status==="ROOT_AND_INDEPENDENT412_REVIEWED_EXACT_OOM_NO_NEW_ADMISSION"&&failurePeer.status==="INDEPENDENT412_PASS_GENUINE_FIRST_COMPILE_OOM_NO_ADMISSION","Fixed failure records grant no new admission");
  pinned(failureAuthority.root_failure_review_record,input.fixed_prior_failure_root.record,"Exact prior Root diagnostic");
  pinned(failureAuthority.independent_failure_review_record,input.fixed_prior_failure_peer.record,"Exact prior peer diagnostic");
  same(failureAuthority.charged_prior_native_costs,prior378,"Historical378 conservative charges remain literal");
  same(failureAuthority.native_group_caps,budget,"Same cumulative native group");
  const previousAttempt=hashText(failureAuthority.originals.attempt.body,failureAuthority.originals.attempt.record,"original failed378 attempt").value;
  require(numericLexeme(previousAttempt.native_costs.current_wall_seconds)==="153.95206555099998"&&numericLexeme(previousAttempt.native_costs.current_measured_child_cpu_seconds)==="140.23218999999997","Original failed-attempt decimal tokens");
  require(cmp(previousAttempt.native_costs.current_wall_seconds,153)>0&&cmp(previousAttempt.native_costs.current_wall_seconds,154)<=0&&cmp(previousAttempt.native_costs.current_measured_child_cpu_seconds,140)>0&&cmp(previousAttempt.native_costs.current_measured_child_cpu_seconds,141)<=0,"Integer charges are exact conservative ceilings");
  pass("Genuine failed378 authority and independent412 bind the cumulative retry debit");
  const retry385Authority=authored(input.fixed_recovery385_authority,{"bytes":69682,"computed_git_blob":"2185c8c4624c0083b922b849e1c0d425774fa139","sha256":"56ff9daf210811f76452bddc2a5cd7262221a9432a8d114f94921570e8e7ba4e"},"genuine failed385 native/custody authority");
  require(retry385Authority.schema==="p196-critical-ancestry3-recovery385-root-authority-v1"&&retry385Authority.state==="ROOT_REVIEWED_FAILED_385_CUSTODY_NO_NATIVE_ADMISSION","Exact final385 failure authority");
  const retry385Root=authored(retry385Authority.originals.root_failure_review,retry385Authority.root_failure_review_record,"genuine Root385 diagnostic");
  const retry385Peer=authored(retry385Authority.originals.independent_failure_review,retry385Authority.independent_failure_review_record,"genuine independent385 diagnostic");
  require(retry385Root.status==="GENUINE_FIRST_MODULE_OMEGA_FAILURE_NO_NEW_ADMISSION"&&retry385Peer.status==="INDEPENDENT_VALIDATED_ACTUAL385_FIRST_COMPILE_FAILURE_CUSTODY_ONLY_NO_NEW_ADMISSION","Both prior385 authorities reject new proof credit");
  same(retry385Root.execution,retry385Authority.execution,"Root385 actual execution");
  same(retry385Peer.execution,retry385Authority.execution,"Peer385 actual execution");
  require(retry385Authority.failed_source==="b2ed91291823b22dc8068c14bb5c4e02bb35d2ec"&&retry385Authority.failed_stage==="01-compile","Exact genuine prior failed source and stage");
  same(retry385Authority.previous_charged_native_costs,prior378,"Previous378 charge retained once");
  same(retry385Authority.current_charged_native_costs,{attempts:1,wall_seconds:17,cpu_seconds:3},"Exact385 positive-decimal ceilings");
  same(retry385Authority.charged_prior_native_costs,prior,"New cumulative native charges");
  same(retry385Authority.native_group_caps,budget,"Same1200 native cap");
  same(retry385Authority.remaining_native_budget,{wall_seconds:1029,cpu_seconds:1056},"Exact remaining native allowances");
  pinned(retry385Authority.retained378_authority_record,input.fixed_prior_failure_authority.record,"Old378 authority remains separately bound");
  const failed385Attempt=hashText(retry385Authority.originals.attempt_result.body,retry385Authority.originals.attempt_result.record,"genuine385 whole native attempt").value;
  pinned(retry385Authority.originals.attempt_result.record,retry385Authority.native_original_records["attempt-result.json"],"Original385 attempt record join");
  require(failed385Attempt.status==="FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"&&failed385Attempt.last_started_stage==="01-compile","Prior385 failed first compilation");
  same(failed385Attempt.accepted_fresh_modules,{},"Prior385 accepted no module");
  same(failed385Attempt.present_fresh_objects,{},"Prior385 produced no accepted or partial object");
  same(failed385Attempt.prior_native_costs,prior378,"Prior385 inherited the original378 charge");
  require(numericLexeme(failed385Attempt.native_costs.current_wall_seconds)==="16.754325733"&&numericLexeme(failed385Attempt.native_costs.current_measured_child_cpu_seconds)==="2.8510519999999997","Genuine385 measurement tokens are unchanged");
  require(cmp(failed385Attempt.native_costs.current_wall_seconds,16)>0&&cmp(failed385Attempt.native_costs.current_wall_seconds,17)<=0&&cmp(failed385Attempt.native_costs.current_measured_child_cpu_seconds,2)>0&&cmp(failed385Attempt.native_costs.current_measured_child_cpu_seconds,3)<=0,"Current385 charges are exact conservative ceilings");
  require(prior.attempts===prior378.attempts+1&&prior.wall_seconds===prior378.wall_seconds+17&&prior.cpu_seconds===prior378.cpu_seconds+3,"No cost or attempt reset");
  require(retry385Authority.native_admission===false&&retry385Authority.new_proof_credit===0&&retry385Authority.new_project_object_credit===0,"Historical385 grants no native acceptance");
  require(obj(scope.retry_history385),"Missing additive native retry385 history");
  pinned(scope.retry_history385.authority_record,input.fixed_recovery385_authority.record,"Scope selects exact final385 authority");
  pinned(scope.retry_history385.root_review_record,retry385Authority.root_failure_review_record,"Scope selects exact original385 Root review");
  pinned(scope.retry_history385.peer_review_record,retry385Authority.independent_failure_review_record,"Scope selects exact original385 independent review");
  same(scope.retry_history385.previous_history,scope.retry_history,"Whole old378 history retained literally");
  same(scope.retry_history385.execution,retry385Authority.execution,"Native history binds genuine385 execution");
  same(scope.retry_history385.measured_cost_lexemes,retry385Authority.measured_cost_lexemes,"Native history preserves exact385 measurement tokens");
  same(scope.retry_history385.previous_charged_native_costs,prior378,"Native history retains old378 charge once");
  same(scope.retry_history385.current_charged_native_costs,retry385Authority.current_charged_native_costs,"Native history retains current385 ceiling charge");
  same(scope.retry_history385.charged_prior_native_costs,prior,"Native history exact cumulative charge");
  same(scope.retry_history385.remaining_native_budget,retry385Authority.remaining_native_budget,"Native history exact remaining allowance");
  require(scope.retry_history385.selected_source_native_acceptance===null&&scope.retry_history385.old_failed_objects_installed===false,"New selected source remains unadmitted and failed objects stay excluded");
  pass("Genuine failed385 original costs and Root/peer bind cumulative2/171/144 without resetting378");
  const checkPriorReceipt=(r,label)=>{
    same(r.native_group_caps,budget,label+" exact ancestry3 group caps");
    same(r.prior_native_costs,prior,label+" exact conservative previous attempt debit");
    same(r.prior_native_history,scope.retry_history,label+" exact retained failed378 history");
    same(r.current_retry_native_history,scope.retry_history385,label+" additive genuine385 retry history");
  };
  const checkCosts=(r,label,atAcceptance)=>{
    keys(r,["prior_wall_seconds","prior_cpu_seconds","current_wall_seconds","current_measured_child_cpu_seconds","wall_cap_seconds","cpu_cap_seconds"],label+" actual cost fields");
    require(r.prior_wall_seconds===171&&r.prior_cpu_seconds===144&&r.wall_cap_seconds===1200&&r.cpu_cap_seconds===1200,label+" exact prior/caps");
    require(cmp(r.current_wall_seconds,0)>=0&&cmp(r.current_measured_child_cpu_seconds,0)>=0,label+" nonnegative genuine measured costs");
    if(atAcceptance){between(r.current_wall_seconds,0,availableGroupWall,label+" acceptance wall within1200",false,true);between(r.current_measured_child_cpu_seconds,0,availableGroupCPU,label+" measured child CPU within1200",false,true);}
  };
  require(obj(input.fixed_binding_template),"Missing exact inactive ancestry3 template");
  pinned(input.fixed_binding_template.record,{"bytes":1273,"computed_git_blob":"4e60750cb4f79e913748699daa80479d6efc93b2","sha256":"a63087ac432c6d1694f25c152fc94be9d2658cb486b88ee000bd554cf82d7484"},"Fixed repaired ancestry3 inactive template");
  const inactive=hashText(input.fixed_binding_template.body,input.fixed_binding_template.record,"Fixed native template").value;
  const retained382Spec=authored(input.fixed_recovery382_host_spec,{"bytes":72093,"computed_git_blob":"5870895794fe8d7ee87c2cf4cfafd06f0b2844c4","sha256":"f1b85494b7453ac4eb81af25a0bdcf642a1ab8f1bfd4d3460b5362209f319bfa"},"historical recovery382 host spec");
  const retained382Authority=authored(input.fixed_recovery382_authority,{"bytes":43141,"computed_git_blob":"1f36b0b7f3e91886736463ee4543e095d1b9e8ef","sha256":"4fb297a6aac07dae25f585405119bc756c68ff6ff01b8201ec246c4eb452df83"},"historical failed382 custody authority");
  const recoverySpec=authored(input.fixed_recovery385_host_spec,{"bytes":107456,"computed_git_blob":"8d547cee32be8085cacaac0bd487c0607027f446","sha256":"5347a0f5838d3b2e16222b256c7be261a8c682ba43c6dc2980ee98495957418b"},"fixed recovery385 host spec");
  const recoveryAuthority=retry385Authority;
  require(recoverySpec.schema==="p196-critical-ancestry3-recovery385-host-spec-v1"&&recoverySpec.root_authority_source_pending===false,"Bound literal recovery385 producer");
  const custodyParent=recoverySpec.parent,virtual382=recoverySpec.retained382,virtual378=recoverySpec.retained378,virtual376=recoverySpec.retained_companion;
  pinned(recoverySpec.component.controller,{"bytes":47807,"computed_git_blob":"376eda641705c9bbc5036f77544311f4a6c11a68","sha256":"2bf4e35fcedd5a7f1deaa2af99e3a9826d5851fb80c991d48504cfbca0a8a592"},"Repaired native source through recovery385");
  pinned(recoverySpec.component.scope,input.fixed_scope.record,"Exact repaired native scope");
  pinned(recoverySpec.component.inactive_binding,input.fixed_binding_template.record,"Exact repaired native inactive binding");
  same(recoverySpec.native_limits,scope.limits,"Same native limit table");
  same(recoverySpec.native_group_caps,budget,"Same cumulative1200 group");
  same(recoverySpec.native_prior_debits,prior,"Exact cumulative2/171/144 native prior");
  same(recoverySpec.runtime,scope.runtime,"Same R95 runtime");
  pinned(input.fixed_recovery385_authority.record,custodyParent.root_recovery_authority_record,"Producer selects whole385 failure authority");
  const failed385Execution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,custodyParent[k]]));
  failed385Execution.terminal_outcome="FAILURE";
  same(recoveryAuthority.execution,failed385Execution,"Exact original385 failed native execution");
  same(recoveryAuthority.artifact,{...custodyParent.artifact,name:custodyParent.artifact_name},"Exact physical385 archive authority");
  pinned(recoveryAuthority.primary_binding_record,custodyParent.primary_binding_record,"Original385 primary binding");
  pinned(recoveryAuthority.root_failure_review_record,custodyParent.root_failure_review_record,"Root385 failure authority");
  pinned(recoveryAuthority.independent_failure_review_record,custodyParent.independent_failure_review_record,"Independent385 failure authority");
  pinned(recoveryAuthority.retained382_authority,input.fixed_recovery382_authority.record,"Retained382 authority remains literal");
  require(recoveryAuthority.retained382_artifact_id===virtual382.artifact.id&&recoveryAuthority.retained382_record.bytes===virtual382.artifact.bytes&&recoveryAuthority.retained382_record.sha256===virtual382.artifact.sha256,"Virtual382 exact artifact descriptor");
  same(recoveryAuthority.retained382_member,recoverySpec.current_parent_producer.whole_retained382_member,"Exact retained382 member role");
  require(recoveryAuthority.current_primary_body_held===false&&recoveryAuthority.primary_binding_body_held===false&&recoveryAuthority.host_result_body_held===false,"Historical385 source authority does not invent output bodies");
  require(retained382Authority.schema==="p196-critical-ancestry3-recovery382-root-authority-v1"&&retained382Authority.state==="ROOT_REVIEWED_FAILED_382_CUSTODY_NO_NEW_NATIVE_ATTEMPT","Retained382 remains custody-only");
  pinned(input.fixed_recovery382_authority.record,virtual382.root_recovery_authority_record,"Virtual382 source authority");
  const failed382Execution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,virtual382[k]]));
  failed382Execution.terminal_outcome="FAILURE";
  same(retained382Authority.execution,failed382Execution,"Retained382 exact execution");
  same(retained382Authority.artifact,{...virtual382.artifact,name:virtual382.artifact_name},"Retained382 archive authority");
  pinned(retained382Authority.primary_binding_record,virtual382.primary_binding_record,"Retained382 original primary binding");
  same(retained382Authority.retained378_artifact,virtual378.artifact,"Retained378 exact virtual artifact");
  pinned(retained382Authority.retained378_binding_record,virtual378.primary_binding_record,"Retained378 original binding");
  same(retained382Authority.retained378_member,recoverySpec.retained382_producer.whole_retained378_member,"Exact retained378 nested member role");
  same(retained382Authority.prior_native_costs,prior378,"Pre-native382 did not reset or add a native charge");
  same(retained382Spec.parent.artifact,virtual382.artifact,"Literal historical382 spec parent identity");
  require(retained382Authority.new_native_attempts===0&&retained382Authority.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"&&retained382Authority.native_admission===false,"Pre-native382 source deduction remains distinct from genuine385 native failure");
  pass("Physical385 and virtual382/378/376 preserve exact failure custody and separate native charges");
  const e=input.external_expected;
  require(obj(e),"Missing mandatory external host/execution/copy authority");
  for(const k of ["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record"])pin(e[k]);
  pinned(e.host_controller_record,{"bytes":177206,"computed_git_blob":"53e42c027008371ea6428dce71867be309f89df0","sha256":"37ea7d1bb52da640ece4d5f8581516edff27621b59704f98f5480553c45e8b21"},"Exact reviewed recovery385 outer producer");
  for(const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])require(hex40(e[k]),"Unbound external "+k);
  for(const k of ["run_id","job_id"])require(Number.isSafeInteger(e[k])&&e[k]>0,"Unbound external "+k);
  require(e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Unbound attempt/terminal outcome");
  require(e.run_id!==fa.admitted_parent.run_id&&e.job_id!==fa.admitted_parent.job_id&&e.source_commit!==fa.admitted_parent.source_commit,"Historical accepted originals cannot be current ancestry3 output");
  for(const k of ["workflow_name","job_name","os_defpath"])require(typeof e[k]==="string"&&e[k].length>0,"Unbound external "+k);
  require(e.source_commit!==custodyParent.source_commit&&e.run_id!==custodyParent.run_id&&e.job_id!==custodyParent.job_id,"Original failed385 cannot be the new native execution");
  same(e.workflow_name,recoverySpec.workflow.name,"Recovery385 current workflow");
  same(e.job_name,recoverySpec.workflow.job_key,"Recovery385 current native job key");
  safeAbs(e.runner_temp,"runner_temp");
  require(obj(e.component_binding_original)&&obj(e.foundation_copy_original),"Missing both genuine binding/copy original wrappers");
  const binding=hashText(e.component_binding_original.body,e.component_binding_original.record,"original current component binding").value;
  const copy=hashText(e.foundation_copy_original.body,e.foundation_copy_original.record,"original current Foundation copy").value;
  const execution=["source_commit","base_commit","run_id","job_id","attempt"];
  for(const k of [...execution,"workflow_name","job_name"])same(binding[k],e[k],"External/current binding "+k);
  for(const k of execution)same(copy[k],e[k],"External/current copy "+k);
  require(binding.schema==="p196-critical-ancestry3-run-binding-v1"&&binding.state==="ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_ANCESTRY3"&&binding.supplier_mode==="COPY_ONE_FOUNDATION_BUILD_ANCESTRY3","Inactive or wrong strict ancestry3 binding");
  require(binding.provider_requests_by_component===0&&binding.accepted_dependency_native_runs===0&&binding.current_native_prior_attempts===2,"No provider or accepted-dependency native work; two recorded prior failures");
  same(binding.root_input_review,e.host_source_review,"Same actual Root host source review");
  same(binding.current_host_source_review,e.host_source_review,"Same reviewed current host source");
  pinned(binding.controller_record,{"bytes":47807,"computed_git_blob":"376eda641705c9bbc5036f77544311f4a6c11a68","sha256":"2bf4e35fcedd5a7f1deaa2af99e3a9826d5851fb80c991d48504cfbca0a8a592"},"Selected repaired ancestry3 controller");
  pinned(binding.scope_record,input.fixed_scope.record,"Bound ancestry3 scope");
  same(binding.foundation_authority,fa.record,"Historical Foundation authority unchanged");
  keys(binding,Object.keys(inactive),"Exact fixed ancestry3 binding fields");
  const dynamic=new Set(Object.keys(inactive).filter(k=>inactive[k]===null));dynamic.add("state");
  for(const k of Object.keys(inactive))if(!dynamic.has(k))same(binding[k],inactive[k],"Literal inactive-template field "+k);
  require(obj(e.materialization_paths),"Missing exact externally authenticated materialization paths");
  keys(e.materialization_paths,["input_root","runtime_root","whole_current_carrier_custody"],"Exact three external materialization paths");
  for(const k of Object.keys(e.materialization_paths)){
    safeAbs(e.materialization_paths[k],k);same(binding[k],e.materialization_paths[k],"Genuine current materialization "+k);
    require(binding[k].startsWith(e.runner_temp+"/"),"Materialization outside owned runner storage "+k);
  }
  require(new Set(Object.values(e.materialization_paths)).size===3,"Distinct input/runtime/whole custody paths");
  pinned(binding.current_carrier_record,e.current_carrier_expected,"Externally authenticated physical whole385 primary");
  require(e.current_carrier_expected.bytes===custodyParent.artifact.bytes&&e.current_carrier_expected.sha256===custodyParent.artifact.sha256,"Current copy consumes only the new385 primary descriptor");
  same(binding.whole_current_carrier_custody,e.runner_temp+"/"+recoverySpec.paths.output_directory+"/"+recoverySpec.paths.archive,"Exact physical whole385 custody path");
  require(binding.current_carrier_record.bytes>0&&binding.current_carrier_record.bytes<=scope.limits.carrier_max_bytes,"Finite current carrier bound");
  pinned(e.foundation_copy_original.record,binding.foundation_copy_receipt_record,"Whole separate exported copy equals native binding");
  require(pin(e.foundation_copy_original.record).bytes>0&&pin(e.foundation_copy_original.record).bytes<=scope.limits.foundation_copy_receipt_bytes,"Bounded complete current copy original");
  require(copy.schema==="p196-critical-ancestry3-foundation-copy-v1"&&copy.status==="AUTHENTICATED_CURRENT_CARRIER_EXACT_FOUNDATION_SOURCE_OBJECT_COPY","Literal current Foundation copy receipt");
  for(const k of ["root_input_review","current_host_source_review"])same(copy[k],binding[k],"Copy/current reviewed source "+k);
  pinned(copy.current_carrier_record,binding.current_carrier_record,"Copy/current carrier exact identity");
  pinned(copy.compact_record,fa.compact_record,"Copy uses exact compact320 identity without an old endpoint request");
  same(copy.foundation_authority,fa.record,"Copy historical Foundation authority");
  same(copy.copied_files,scope.foundation_context,"Exactly two historical Foundation byte identities copied");
  require(copy.runtime_manifest_sha256===scope.runtime.manifest_sha256&&copy.current_carrier_fully_authenticated===true&&copy.compact_fully_authenticated===true,"Reported full carrier/compact and exact R95 runtime");
  require(copy.project_objects_installed===1&&copy.project_files_installed===2&&copy.other_parent_project_objects_installed===0,"Only one Foundation pair installed");
  for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests"])require(copy[k]===0,"Copy-only zero operation "+k);
  require(copy.current_native_prior_attempts===2,"Copy retains both historical failed ancestry attempts");
  require(copy.native_acceptance_claimed===false,"Copy reader supplies no new native acceptance");
  keys(copy,["schema","status","source_commit","base_commit","run_id","job_id","attempt","root_input_review","current_host_source_review","current_carrier_record","compact_record","foundation_authority","copied_files","runtime_manifest_sha256","runtime_manifest_record","runtime_archive_record","runtime_companion_authority_record","current_recovery_authority_record","current_primary_binding_record","retained378_record","retained378_primary_binding_record","retained378_recovery_authority_record","retained378_virtual","retained_companion_record","retained_companion_virtual","companion_manifest_record","original_producer_primary_binding_record","current_carrier_fully_authenticated","compact_fully_authenticated","project_objects_installed","project_files_installed","other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","current_native_prior_attempts","native_acceptance_claimed","retained382_record","retained382_primary_binding_record","retained382_recovery_authority_record","retained382_virtual"],"Literal recovery385 Foundation-copy fields");
  pinned(copy.current_recovery_authority_record,input.fixed_recovery385_authority.record,"Copy binds current385 native/custody authority");
  pinned(copy.current_primary_binding_record,custodyParent.primary_binding_record,"Copy binds original385 primary inventory");
  pinned(copy.retained382_record,recoveryAuthority.retained382_record,"Exact virtual retained382 archive");
  require(copy.retained382_record.bytes===virtual382.artifact.bytes&&copy.retained382_record.sha256===virtual382.artifact.sha256&&copy.retained382_virtual===true,"Closed382 is exact virtual provenance");
  pinned(copy.retained382_primary_binding_record,virtual382.primary_binding_record,"Exact retained382 original binding");
  pinned(copy.retained382_recovery_authority_record,input.fixed_recovery382_authority.record,"Exact retained382 custody-only authority");
  pin(copy.retained378_record);
  require(copy.retained378_record.bytes===virtual378.artifact.bytes&&copy.retained378_record.sha256===virtual378.artifact.sha256&&copy.retained378_virtual===true,"Authenticated retained378 is virtual provenance");
  pinned(copy.retained378_primary_binding_record,virtual378.primary_binding_record,"Exact virtual378 primary binding");
  pinned(copy.retained378_recovery_authority_record,input.fixed_prior_failure_authority.record,"Charged native378 authority remains fixed");
  pinned(copy.retained_companion_record,recoverySpec.retained378_producer.whole_companion_record,"Exact retained376 companion identity");
  require(copy.retained_companion_virtual===true,"Closed376 remains virtual");
  pinned(copy.runtime_companion_authority_record,virtual376.root_runtime_authority_record,"Literal376 runtime authority");
  pinned(copy.companion_manifest_record,virtual376.manifest_record,"Literal376 companion manifest");
  pinned(copy.original_producer_primary_binding_record,virtual376.primary_binding_record,"Literal376 original primary binding");
  pinned(copy.runtime_archive_record,recoverySpec.retained378_producer.runtime_archive_record,"Exact retained R95 ZIP");
  pin(copy.runtime_manifest_record);
  require(copy.runtime_manifest_record.sha256===scope.runtime.manifest_sha256,"Reported exact R95 manifest identity");
  pass("Copy joins physical385 and virtual382/378/376 originals with exact cumulative2/171/144 and no old endpoint credit");
  pass("Mandatory external host provenance, one materialized component binding and exact separate Foundation copy original");
  const stageRows=[],names=["compiler-before-native"];
  for(let i=0;i<targets.length;i++)for(let k=0;k<3;k++){
    const number=3*i+k+1,kind=["compile","replay","audit"][k],name=String(number).padStart(2,"0")+"-"+kind;
    stageRows.push({number,kind,name,row:targets[i],target_index:i});names.push(name);
  }
  names.push("compiler-after-native");
  const stageNames=stageRows.map(s=>s.name),byStage=Object.fromEntries(stageRows.map(s=>[s.name,s]));
  const expectedSuccess=["critical-ancestry3-foundation-validation.json"];
  for(const n of names){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedSuccess.push("stages/"+n+"/"+tail);
    if(n.startsWith("compiler-"))expectedSuccess.push(n+".json");
    else expectedSuccess.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
  }
  expectedSuccess.push("critical-ancestry3-acceptance.json","attempt-result.json");
  require(expectedSuccess.length===67&&new Set(expectedSuccess).size===67,"Exact67 ancestry3 original member set");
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
  require(Object.keys(raw).length<=67,"Ancestry3 native raw file bound");
  if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0,"Successful output lacks exact67 raw originals: "+missingSuccess.join(","));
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
  require(attempt.schema==="p196-critical-ancestry3-attempt-v1","Attempt schema");
  sameExecution(attempt,"Attempt execution");
  checkPriorReceipt(attempt,"Attempt");
  if (own(values,"critical-ancestry3-acceptance.json"))
    checkPriorReceipt(needJSON("critical-ancestry3-acceptance.json"),"Acceptance");
  checkCosts(attempt.native_costs,"Attempt",false);
  require(attempt.retained_prefix_native_runs===0 && attempt.provider_requests_by_component===0 &&
    attempt.canonical_ledger_written===false && attempt.partial_object_presence_is_not_acceptance===true &&
    Array.isArray(attempt.completed_stage_records) && Array.isArray(attempt.raw_export_errors),"Attempt zero-credit/custody fields");
  require(attempt.completed_stage_records.length===attempted.length,"Attempt/raw stage count");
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
    }
    const ref=attempt.completed_stage_records[i];
    require(ref.name===name&&ref.module===module&&ref.kind===kind&&ref.classification==="NEW_SOURCE"&&ref.status===r.status,"Actual attempt/stage reference "+name);
    pinned(ref.record,rawPin("stage-results/"+name+".json"),"Whole original stage reference "+name);
    stages[name]=r;
  }
  pass("Exact attempted prefix, full-interface counts, qualified source/audit prints and zero-ledger fields");
  if (attempted.length) require(observedCompilers["before-native"],"Native prefix lacks strict before-native compiler record");
  if (observedCompilers["after-native"]) require(attempted.length===9 && Object.values(stages).every(r=>r.status==="PASS"),"After-native compiler without all nine passing native stages");
  if(observedCompilers["before-native"]&&observedCompilers["after-native"])same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity,"Unchanged exact compiler executable epoch");
  let previousAggregate=null;
  for (const name of names) if (observedProcesses[name]) {
    const value=observedProcesses[name].aggregate_wall_seconds;
    if (previousAggregate!==null) require(cmp(value,previousAggregate)>=0,"Nonmonotone original process sequence");
    previousAggregate=value;
  }
  const haveParent=own(values,"critical-ancestry3-foundation-validation.json");
  let parent=null,baseEpoch=null,finalEpoch=null;
  if(haveParent){
    parent=values["critical-ancestry3-foundation-validation.json"];
    require(parent.schema==="p196-critical-ancestry3-foundation-validation-v1"&&parent.status==="EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY","Strict copied Foundation validation");
    same(parent.foundation,f,"Exact selected Foundation source/object table");
    same(parent.foundation_authority,fa,"Historical Foundation authority is unchanged");
    pinned(parent.current_copy_receipt_record,e.foundation_copy_original.record,"Native validation joins whole separate original Foundation copy");
    fingerprint(parent.current_carrier_record,"Whole current companion",scope.limits.carrier_max_bytes);
    pinned(parent.current_carrier_record,binding.current_carrier_record,"Native whole carrier exact current identity");
    require(parent.retained_objects===1&&parent.retained_context_files===2&&parent.new_source_audit_files===6&&parent.other_parent_project_objects_installed===0&&parent.accepted_dependency_compiles===0&&parent.accepted_dependency_replays===0&&parent.accepted_dependency_audits===0&&parent.provider_requests_by_component===0&&parent.canonical_ledger_written===false&&parent.trace_synthesized===false,"Strict1/2 restoration with no accepted native rerun");
    baseEpoch=parent.parent_context_epoch;
    keys(baseEpoch,Object.keys(scope.foundation_context),"Exactly two restored Foundation paths");
    require(Object.keys(baseEpoch).length===2,"Full current Foundation1/2 epoch");
    for(const[path,expected]of Object.entries(scope.foundation_context)){fingerprint(baseEpoch[path],path);pinned(baseEpoch[path],expected,"Restored Foundation bytes "+path);}
    keys(parent.parent_object_epoch,[f.module],"Exactly one restored accepted object");
    same(parent.parent_object_epoch[f.module],baseEpoch[f.context_object],"Foundation module/path same current epoch");
    keys(parent.initial_context_records,[...Object.keys(baseEpoch),...targets.flatMap(r=>[r.context_source,r.context_audit])],"Exact original initial1/8 source/audit context");
    for(const path of Object.keys(baseEpoch))same(parent.initial_context_records[path],baseEpoch[path],"Initial same Foundation epoch "+path);
    for(const row of targets){fingerprint(parent.initial_context_records[row.context_source],"Initial source");fingerprint(parent.initial_context_records[row.context_audit],"Initial audit");pinned(parent.initial_context_records[row.context_source],row.source,"Literal new source");pinned(parent.initial_context_records[row.context_audit],row.audit,"Literal full audit");}
    pass("Only the accepted Foundation pair is restored into its current epoch; historical60 remains outside native context");
  }
  if(attempted.length){
    require(baseEpoch,"Native stage without original copied Foundation validation");
    const initial=stages["01-compile"].context_before;
    keys(initial,[...Object.keys(baseEpoch),...targets.flatMap(r=>[r.context_source,r.context_audit])],"Exact initial1/8 context");
    for(const path of Object.keys(baseEpoch))same(initial[path],baseEpoch[path],"Same restored parent epoch "+path);
    for(const row of targets){
      fingerprint(initial[row.context_source],"New source");fingerprint(initial[row.context_audit],"Full audit");
      pinned(initial[row.context_source],row.source,"Exact new source initial");pinned(initial[row.context_audit],row.audit,"Exact complete audit initial");
    }
    same(parent.initial_context_records,initial,"Original Foundation validation and first stage initial epoch");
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
    pass("Initial1/8, sequential2/9 then3/10 then4/11 with immutable Foundation and same-object replay/audit");
  }
  const numericTokens={};
  for (const [name,a] of Object.entries(analyses)) numericTokens[name]={
    record:pin(e.raw_file_records[name]),tokens:a.number_tokens
  };
  const common={
    schema:"p196-critical-ancestry3-recovery385-original-data-verification-v1",
    scope:"COMPONENT_NATIVE_ORIGINALS_AGAINST_EXTERNAL_HOST_AUTHORITY",
    host_custody_or_archive_authenticated_by_this_verifier:false,
    binary_payloads_acquired_or_authenticated_by_this_verifier:false,
    execution:Object.fromEntries(execution.map(k=>[k,e[k]])),
    host_controller_record:pin(e.host_controller_record),
    host_run_binding_record:pin(e.host_run_binding_record),
    host_source_review:e.host_source_review,host_actual_output_review:e.host_actual_output_review,
    original_log_record:pin(e.original_job_log_record),decoder_record:pin(e.decoder_record),
    binding_decoder_record:pin(e.binding_decoder_record),component_binding_original_record:pin(e.component_binding_original.record),foundation_copy_original_record:pin(e.foundation_copy_original.record),
    raw_file_count:Object.keys(raw).length,raw_records:Object.fromEntries(Object.entries(e.raw_file_records).map(([k,v])=>[k,pin(v)])),
    successful_output_missing_members:missingSuccess,
    attempted_native_stages:attempted,compiler_observations:Object.keys(observedCompilers),
    all_original_number_tokens:numericTokens,
    foundation_authority:fa,current_carrier_expected:pin(e.current_carrier_expected),copied_foundation_files:scope.foundation_context,
    historical25_context_restored:false,other24_parent_objects_imported:0,prior_native_costs:prior,native_group_caps:budget,
    current_native_group_budget_after_prior:{wall_seconds:availableGroupWall,cpu_seconds:availableGroupCPU},
    prior_failure_authority_record:pin(input.fixed_prior_failure_authority.record),prior_failure_root_record:pin(input.fixed_prior_failure_root.record),prior_failure_peer_record:pin(input.fixed_prior_failure_peer.record),prior_charge_is_conservative_ceiling:true,prior_cpu_debit_is_measurement:false,final_cpu_measurement:null,
    recovery382_host_spec_record:pin(input.fixed_recovery382_host_spec.record),recovery382_authority_record:pin(input.fixed_recovery382_authority.record),
    recovery385_host_spec_record:pin(input.fixed_recovery385_host_spec.record),recovery385_authority_record:pin(input.fixed_recovery385_authority.record),
    genuine_failed385_execution:failed385Execution,failed385_current_measured_cost_lexemes:retry385Authority.measured_cost_lexemes,
    failed385_current_conservative_debit:retry385Authority.current_charged_native_costs,
    retained382_record:pin(copy.retained382_record),retained382_virtual:true,
    custody_only_failed382_execution:failed382Execution,current_physical_carrier_artifact:custodyParent.artifact,
    failed382_native_attempts_basis:"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER",failed382_native_process_count_measured:null,
    failed382_extra_native_charge_applied:false,retained378_record:pin(copy.retained378_record),retained378_virtual:true,
    retained376_companion_record:pin(copy.retained_companion_record),retained376_virtual:true,
    old_proof_suites_executed:0,native_processes_executed_by_verifier:0,
    checks,check_count:checks.length
  };
  require(obj(attempt.accepted_fresh_modules)&&obj(attempt.present_fresh_objects),"Explicit partial/accepted maps required");
  const targetByModule=Object.fromEntries(targets.map(r=>[r.module,r]));
  for(const m of Object.keys(attempt.present_fresh_objects)){
    require(own(targetByModule,m),"Only the three current target objects may be listed");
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
    require(attempt.status==="FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"||attempt.status==="ANCESTRY3_THREE_MODULES_SIX_FULL_ENDPOINTS27_ACCEPTED","Unknown actual failure-bound attempt state");
    return {...common,status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION",
      full_component_admission:false,attempt_status:attempt.status,failure:attempt.failure,
      completed_stage_statuses:attempt.completed_stage_records,present_fresh_objects:attempt.present_fresh_objects,
      diagnostic_accepted_fresh_modules:attempt.accepted_fresh_modules,
      original_acceptance_present:own(values,"critical-ancestry3-acceptance.json"),
      raw_export_errors:attempt.raw_export_errors,no_missing_context_or_stream_reconstructed:true};
  }
  require(haveParent&&attempted.length===9&&Object.values(stages).every(r=>r.status==="PASS"),"Incomplete successful three-module native scope");
  keys(observedCompilers,["before-native","after-native"],"Both exact compiler observations");
  const a=needJSON("critical-ancestry3-acceptance.json");
  require(a.schema==="p196-critical-ancestry3-scoped-acceptance-v1"&&a.status==="ANCESTRY3_THREE_MODULES_SIX_FULL_ENDPOINTS27_ACCEPTED","Literal ancestry3 scoped acceptance");
  sameExecution(a,"Acceptance execution");
  same(a.foundation_authority,fa,"Acceptance exact historical Foundation authority");
  pinned(a.current_copy_receipt_record,e.foundation_copy_original.record,"Acceptance exact whole current copy original");
  const expectedCounts={fresh_module_count:3,fresh_full_endpoint_count:6,fresh_explicit_arguments:27,
    fresh_primary_explicit_arguments:27,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:6,
    fresh_source_compilations:3,fresh_same_object_replays:3,fresh_full_imported_audits:3,
    retained_parent_objects:1,retained_parent_context_files:2,retained_prefix_recompilations:0,
    retained_prefix_replays:0,retained_prefix_audit_reruns:0,other_parent_project_objects_installed:0,
    final_context_objects:4,final_context_files:11,canonical_ledger_entries_added:0,provider_requests_by_component:0};
  for(const[k,v]of Object.entries(expectedCounts))require(a[k]===v,"Acceptance exact count "+k);
  require(a.canonical_replay_key===null&&a.canonical_ledger_written===false&&a.trace_synthesized===false,"Acceptance no ledger or synthesized trace");
  same(a.parent_context_epoch,baseEpoch,"Acceptance same current Foundation pair epoch");
  same(a.final_context_records,finalEpoch,"Acceptance same final11 epoch");
  require(Object.keys(finalEpoch).length===11&&Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===4,"Exact final4 objects/11 files");
  same(a.whole_current_carrier,parent.current_carrier_record,"Whole current companion same complete epoch");
  same(a.compiler_observations,observedCompilers,"Acceptance actual compiler originals");
  same(a.current_stage_records,attempt.completed_stage_records,"Acceptance/attempt nine original stage references");
  keys(a.fresh_modules,targets.map(r=>r.module),"Exactly three new accepted consumers");
  const newObjectRecords={};
  for(const[ti,row]of targets.entries()){
    const fresh=a.fresh_modules[row.module],auditName=String(3*ti+3).padStart(2,"0")+"-audit";
    require(fresh.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&fresh.canonical_replay_key===null&&fresh.ledger_written===false&&fresh.trace===null,"Fresh module qualification");
    pinned(fresh.source,row.source,"Fresh exact source");
    same(fresh.object,finalEpoch[row.context_object],"Final same compiled/replayed/audited object");
    same(fresh.endpoints,row.endpoints,"Exact fully qualified endpoints");
    same(fresh.full_statements,row.full_statements,"Literal complete6/6/5/5/0/5 type/call/argument order");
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
  keys(attempt.present_fresh_objects,targets.map(r=>r.module),"Exactly three observed successful objects");
  for(const row of targets)same(attempt.present_fresh_objects[row.module],a.fresh_modules[row.module].object,"Same final object in attempt");
  require(cmp(attempt.native_costs.current_wall_seconds,a.native_costs.current_wall_seconds)>=0&&cmp(attempt.native_costs.current_measured_child_cpu_seconds,a.native_costs.current_measured_child_cpu_seconds)>=0,"Attempt cost observations follow acceptance");
  pass("Actual three-module/six full endpoints27 acceptance, exact final11 and zero accepted native reruns");
  return {...common,checks,check_count:checks.length,status:"MATCHED_CRITICAL_ANCESTRY3_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION",
    full_component_originals_matched:true,full_host_or_archive_admission:false,
    actual_acceptance_record:rawPin("critical-ancestry3-acceptance.json"),
    accepted_modules:targets.map(r=>r.module),new_object_records:newObjectRecords,
    full_endpoints:targets.flatMap(r=>r.endpoints),full_statements:targets.flatMap(r=>r.full_statements),
    explicit_arguments:27,native_stages:9,compiler_observation_count:2,
    parent_context_files:2,initial_context_files:8,final_context_files:11,
    parent_objects:1,final_objects:4,canonical_replay_key:null,canonical_ledger_entries_added:0,
    native_costs:a.native_costs,attempt_native_costs:attempt.native_costs,
    final_cpu_measurement:a.native_costs.current_measured_child_cpu_seconds,
    aggregate_native_wall_lexeme:numericLexeme(a.native_costs.current_wall_seconds)};


}
