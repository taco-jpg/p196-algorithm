function buildCriticalRecovery378NativeControls(input,U) {
 const checks=[]; const need=(x,m)=>{if(!x)throw Error("Recovery378 controls: "+m);checks.push(m);};
 const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const raw=(w,pin,label)=>{need(w&&typeof w.body==="string",label+" complete body");const r=U.rawIdentity(U.utf8Encode(w.body,33554432));U.assertIdentity(r,norm(w.record),label);if(pin)need(r.computed_git_blob===pin,label+" literal selection");return w.body;};
 const json=(w,pin,label)=>JSON.parse(raw(w,pin,label));
 const donor=raw(input.donor_verifier,"66bcbd42ae96d944edc79f02e3f726e00729099d","donor native67");
 const template=json(input.donor_template,"777427411ddad6039cc3fd50e9f43d673c9bc80a","donor NULL input");
 const oldScope=json(template.fixed_scope,"e0a1225ace0de40d1951a16058f9a1fc9fba61eb","donor scope");
 const scope=json(input.scope,null,"repaired scope"),inactive=json(input.inactive,null,"repaired inactive binding");
 raw(input.controller,null,"repaired controller");
 const authority=json(input.prior_authority,"b901a450ee3c69af6663bf69816abe8f1a882f0f","genuine recovery authority");
 const root=json(input.prior_root,"c662b3cccf87f877080ff78a0b4c9fcaa10ee962","final Root failure");
 const peer=json(input.prior_peer,"4a6b1c8829efc53f38fe5251bb3c200544932b1b","independent412 failure");
 for(const k of ["schema","counts","limits","foundation","foundation_context"])
   need(U.equalLosslessValues(scope[k],oldScope[k]),"unchanged mathematical boundary "+k);
 need(scope.targets.length===3&&scope.targets.every((r,i)=>r.module===oldScope.targets[i].module&&
   U.equalLosslessValues(r.full_statements,oldScope.targets[i].full_statements)&&
   U.equalLosslessValues(r.endpoints,oldScope.targets[i].endpoints)&&
   U.equalLosslessValues(r.audit,oldScope.targets[i].audit)&&
   r.prior_native_attempts===[1,0,0][i]&&r.source_native_acceptance===null),"same full types/audits; honest history");
 need(U.equalLosslessValues(scope.prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141}),"exact charged prior");
 need(scope.native_group_caps.wall_seconds===1200&&scope.native_group_caps.cpu_seconds===1200,"same cumulative caps");
 need(inactive.current_native_prior_attempts===1,"binding prior1");
 need(root.accepted_after===306&&peer.accepted_counter_after===306&&peer.mathematical_admission===false,"no prior proof credit");
 const attempt=U.parseLosslessJSON(authority.originals.attempt.body).value;
 const lexeme=x=>{if(typeof x==="number"){need(Number.isSafeInteger(x),"untagged safe integer");return String(x);}need(x&&typeof x[U.NUMBER_TAG]==="string"&&typeof x.source==="string","lossless decimal token");return x.source;};
 const wall=lexeme(attempt.native_costs.current_wall_seconds),cpu=lexeme(attempt.native_costs.current_measured_child_cpu_seconds);
 const ceil=s=>{need(/^\d+(?:\.\d+)?$/.test(s),"positive decimal");const a=s.split(".");return Number(BigInt(a[0])+(a[1]&&/[1-9]/.test(a[1])?1n:0n));};
 need(wall==="153.95206555099998"&&cpu==="140.23218999999997"&&ceil(wall)===154&&ceil(cpu)===141,"exact original decimal ceiling");
 let source=donor; const positions=[];
 const replace=(before,after,label)=>{const at=source.indexOf(before);need(at>=0&&source.indexOf(before,at+before.length)<0,label+" one literal position");
   const prior=source;source=source.slice(0,at)+after+source.slice(at+before.length);
   positions.push({label,offset:at,before,after,input_record:U.rawIdentity(U.utf8Encode(prior,33554432)),output_record:U.rawIdentity(U.utf8Encode(source,33554432))});};
 const pin=r=>JSON.stringify({bytes:r.bytes,git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});

 replace("function verifyCriticalAncestry3Actual(input, U) {","function verifyCriticalAncestry3Recovery378Actual(input, U) {","versioned entry");
 replace('input.schema === "p196-critical-ancestry3-actual-input-v1"','input.schema === "p196-critical-ancestry3-recovery378-actual-input-v1"',"versioned input");
 replace('{bytes:41703,git_blob:"e0a1225ace0de40d1951a16058f9a1fc9fba61eb",sha256:"c266626d0e426d63751b72437c4c2642cbf7bc2ea875284013513fdf158fb613"}',pin(input.scope.record),"repaired scope");
 replace('row.prior_native_attempts===0&&row.source_native_acceptance===null,"No invented prior target native acceptance"',
   'row.prior_native_attempts===[1,0,0][ti]&&row.source_native_acceptance===null,"One failed first-module attempt; no invented selected-source acceptance"',"target history");
 replace('same(prior,{attempts:0,wall_seconds:0,cpu_seconds:0},"No prior ancestry3 native attempt or debit");',
   'same(prior,{attempts:1,wall_seconds:154,cpu_seconds:141},"Conservative charged prior from genuine failed378 attempt");',"cumulative debit");
 replace('label+" exact zero previous attempt debit"','label+" exact conservative previous attempt debit"',"receipt label");
 replace('r.prior_wall_seconds===0&&r.prior_cpu_seconds===0&&r.wall_cap_seconds===1200&&r.cpu_cap_seconds===1200',
   'r.prior_wall_seconds===154&&r.prior_cpu_seconds===141&&r.wall_cap_seconds===1200&&r.cpu_cap_seconds===1200',"actual costs");
 replace('{bytes:1255,git_blob:"d21657b1df0faacb9db44839eab82a5d9d1cbaa3",sha256:"34c0ba4ba022d074bfb12982dffc6eee8bcb0e8716f7976124c4f203da2c3a29"}',pin(input.inactive.record),"inactive pin");
 replace('binding.provider_requests_by_component===0&&binding.accepted_dependency_native_runs===0&&binding.current_native_prior_attempts===0,"No provider, accepted-dependency native work or prior current attempt"',
   'binding.provider_requests_by_component===0&&binding.accepted_dependency_native_runs===0&&binding.current_native_prior_attempts===1,"No provider or accepted-dependency native work; one recorded prior failure"',"binding history");
 replace('{bytes:31712,git_blob:"b9b2bc84d84000076dd5ae0182e6e7ce0e767464",sha256:"ef9b2d2aa17ae34453dc0e8270fea0517b8cbaeadcc391aff16e4638fb1816bc"}',pin(input.controller.record),"controller pin");
 replace('for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","current_native_prior_attempts"])require(copy[k]===0,"Copy-only zero operation "+k);',
   'for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests"])require(copy[k]===0,"Copy-only zero operation "+k);\n  require(copy.current_native_prior_attempts===1,"Copy retains one historical failed ancestry attempt");',"copy history");
 replace('"Externally authenticated actual runtime companion"','"Externally authenticated whole new recovery378 primary"',"whole physical carrier");
 replace('same(r.prior_native_costs,prior,label+" exact conservative previous attempt debit");',
   'same(r.prior_native_costs,prior,label+" exact conservative previous attempt debit");\n    same(r.prior_native_history,scope.retry_history,label+" exact retained failed378 history");',"complete prior history receipt");
 const authorityBlock=[
   '  const failureAuthority=authored(input.fixed_prior_failure_authority,'+JSON.stringify(norm(input.prior_authority.record))+',"genuine failed378 recovery authority");',
   '  const failureRoot=authored(input.fixed_prior_failure_root,'+JSON.stringify(norm(input.prior_root.record))+',"genuine failed378 final Root diagnostic");',
   '  const failurePeer=authored(input.fixed_prior_failure_peer,'+JSON.stringify(norm(input.prior_peer.record))+',"genuine failed378 independent412 diagnostic");',
   '  require(failureAuthority.state==="ROOT_REVIEWED_FAILED_378_CUSTODY_NO_NATIVE_ADMISSION"&&failureRoot.status==="ROOT_AND_INDEPENDENT412_REVIEWED_EXACT_OOM_NO_NEW_ADMISSION"&&failurePeer.status==="INDEPENDENT412_PASS_GENUINE_FIRST_COMPILE_OOM_NO_ADMISSION","Fixed failure records grant no new admission");',
   '  pinned(failureAuthority.root_failure_review_record,input.fixed_prior_failure_root.record,"Exact prior Root diagnostic");',
   '  pinned(failureAuthority.independent_failure_review_record,input.fixed_prior_failure_peer.record,"Exact prior peer diagnostic");',
   '  same(failureAuthority.charged_prior_native_costs,prior,"Same conservative charges");',
   '  same(failureAuthority.native_group_caps,budget,"Same cumulative native group");',
   '  const previousAttempt=hashText(failureAuthority.originals.attempt.body,failureAuthority.originals.attempt.record,"original failed378 attempt").value;',
   '  require(numericLexeme(previousAttempt.native_costs.current_wall_seconds)==="153.95206555099998"&&numericLexeme(previousAttempt.native_costs.current_measured_child_cpu_seconds)==="140.23218999999997","Original failed-attempt decimal tokens");',
   '  require(cmp(previousAttempt.native_costs.current_wall_seconds,153)>0&&cmp(previousAttempt.native_costs.current_wall_seconds,154)<=0&&cmp(previousAttempt.native_costs.current_measured_child_cpu_seconds,140)>0&&cmp(previousAttempt.native_costs.current_measured_child_cpu_seconds,141)<=0,"Integer charges are exact conservative ceilings");',
   '  pass("Genuine failed378 authority and independent412 bind the cumulative retry debit");'
 ].join("\n")+"\n";
 replace('  const availableGroupWall=budget.wall_seconds-prior.wall_seconds,availableGroupCPU=budget.cpu_seconds-prior.cpu_seconds;\n',
   '  const availableGroupWall=budget.wall_seconds-prior.wall_seconds,availableGroupCPU=budget.cpu_seconds-prior.cpu_seconds;\n'+authorityBlock,"genuine historical cost authority");
 replace('prior_cpu_debit_is_measurement:false,final_cpu_measurement:null,',
   'prior_failure_authority_record:pin(input.fixed_prior_failure_authority.record),prior_failure_root_record:pin(input.fixed_prior_failure_root.record),prior_failure_peer_record:pin(input.fixed_prior_failure_peer.record),prior_charge_is_conservative_ceiling:true,prior_cpu_debit_is_measurement:false,final_cpu_measurement:null,',"returned historical authority");

 need((source.match(/native_processes_executed_by_verifier:0/g)||[]).length===1,"no reader native process");
 const record=U.rawIdentity(U.utf8Encode(source,33554432)); const next=JSON.parse(input.donor_template.body);
 next.schema="p196-critical-ancestry3-recovery378-actual-input-v1";
 next.status="SOURCE_ONLY_REPAIRED_SCOPE_PRIOR_FAILURE_BOUND_CURRENT_EXECUTION_NULL";
 next.fixed_scope={record:norm(input.scope.record),body:input.scope.body};
 next.fixed_binding_template={record:norm(input.inactive.record),body:input.inactive.body};
 next.fixed_prior_failure_authority={record:norm(input.prior_authority.record),body:input.prior_authority.body};
 next.fixed_prior_failure_root={record:norm(input.prior_root.record),body:input.prior_root.body};
 next.fixed_prior_failure_peer={record:norm(input.prior_peer.record),body:input.prior_peer.body};
 next.source_verifier=record;next.source_entry="verifyCriticalAncestry3Recovery378Actual(input,U)";
 need(Object.keys(next.external_expected).length===22&&Object.values(next.external_expected).every(v=>v===null),"all22 future fields NULL");
 need(Object.keys(next.raw_files).length===0,"no current originals fabricated");
 next.qualification={...next.qualification,recovery_prior_authority:norm(input.prior_authority.record),
   charged_prior:{attempts:1,wall_seconds:154,cpu_seconds:141},remaining_native_budget:{wall_seconds:1046,cpu_seconds:1059},
   original_native_verifier_reused:"66bcbd42ae96d944edc79f02e3f726e00729099d",
   actual_verifier_invocations:0,current_native_actions:0,current_provider_original_requests:0,
   recovery_qualification:"Exact source-only adaptation preserves full mathematical interfaces and audits. Cumulative charged prior comes from genuine378 failure. Future current carrier is the whole new primary; no current evidence or acceptance is invented."};
 const body=JSON.stringify(next,null,2)+"\n",templateRecord=U.rawIdentity(U.utf8Encode(body,33554432));
 return{schema:"p196-root179-recovery378-native-controls-construction-v1",status:"COMPLETE_SOURCE_CONSTRUCTION_NO_ACTUAL_INVOCATION",
   checks,check_count:checks.length,verifier:{record,body:source},template:{record:templateRecord,body},
   full_inverse:{verifier:{before:input.donor_verifier,after:{record,body:source},stages:positions},
     template:{before:input.donor_template,after:{record:templateRecord,body}}},
   actual_verifier_invocations:0,old_verifier_invocations:0,decoder_invocations:0,provider_requests:0,native_actions:0};
}
