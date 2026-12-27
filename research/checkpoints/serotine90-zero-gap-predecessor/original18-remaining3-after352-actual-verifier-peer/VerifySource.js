function reviewRemainingThreeActualVerifierSource(input,U){
 const checks=[];const check=(id,ok,detail)=>{checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error("remaining3 output source peer: "+id);};
 const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
 const eq=(a,b)=>stable(a)===stable(b);
 const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob});
 const id=s=>{const r=U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));return{bytes:r.bytes,sha256:r.sha256,git_blob:r.computed_git_blob};};
 const inv=input.complete_inverse,pool=inv.source_pool;
 const text=sha=>{if(!pool[sha])throw Error("missing full source "+sha);return pool[sha].body;};
 const newSha="94b84f5b76c5e43b653a4d0c45723ee695cc0bb1",oldSha="3d32219b7e1bb1f535627e1ec3695b259409baa0";
 const v=text(newSha),old=text(oldSha),template=JSON.parse(text("9e345e5f034a6fc1218e52d55b6a46bd3ec1216c")),contract=JSON.parse(text("c5682f52411e53b3b03d3202470d32b27d58a26b"));
 const c=input.producer.controller.body,h=input.producer.accepted352_helper.body,engine=input.producer.engine.body,exporter=input.producer.exporter.body;
 const scope=U.parseLosslessJSON(template.fixed_scope.body).value,targets=scope.targets;
 function block(t,a,z){const p=t.indexOf(a),q=t.indexOf(z,p+a.length);if(p<0||q<0)throw Error("missing source block "+a);return t.slice(p,q);}
 function contains(label,source,patterns){for(let i=0;i<patterns.length;i++)check(label+" "+i,source.includes(patterns[i]));}
 check("peer input schema",input.schema==="p196-remaining3-actual-verifier-independent-source-input-v1");
 check("no actual or fixture invocation",Object.values(input.operations).every(n=>n===0));
 check("producer authorship explicit",input.authorship_disclosure.includes("reviewer authored the native remaining3"));
 check("whole exact source inverse",eq(id(JSON.stringify(inv,null,2)+"\n"),pin(input.reviewed_source.inverse)));
 for(const[sha,row]of Object.entries(pool))check("complete source body "+sha,eq(id(row.body),pin(row.record))&&pin(row.record).git_blob===sha);
 for(const[k,row]of Object.entries(input.producer))check("literal producer body "+k,eq(id(row.body),pin(row.record)));
 check("literal utility body",eq(id(input.utility.body),pin(input.utility.record))&&pin(input.utility.record).git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 check("selected actual source unchanged",eq(id(v),pin(input.reviewed_source.verifier))&&input.reviewed_source.verifier.git_blob===newSha);
 check("selected NULL template unchanged",eq(id(text("9e345e5f034a6fc1218e52d55b6a46bd3ec1216c")),pin(input.reviewed_source.template)));
 check("selected contract unchanged",eq(id(text("c5682f52411e53b3b03d3202470d32b27d58a26b")),pin(input.reviewed_source.contract)));
 check("inverse3 pairs64 stages69 spans",inv.pairs.length===3&&inv.counts.pairs===3&&inv.counts.stages===64&&inv.counts.positions===69&&inv.pairs.reduce((n,p)=>n+p.stages.length,0)===64&&inv.pairs.reduce((n,p)=>n+p.stages.reduce((m,s)=>m+s.positions.length,0),0)===69);
 for(const[pn,pair]of inv.pairs.entries()){
  let current=text(pair.before_ref);
  for(const[sn,s]of pair.stages.entries()){
   const a=s.old_ref?text(s.old_ref):s.old,b=s.new_ref?text(s.new_ref):s.new;
   check("forward before identity "+pn+"."+sn,eq(id(current),pin(s.before)));
   let end=-1;
   for(const pos of s.positions){check("forward span "+pn+"."+sn+"."+pos,pos>=end&&current.slice(pos,pos+a.length)===a);end=pos+a.length;}
   for(const pos of [...s.positions].reverse())current=current.slice(0,pos)+b+current.slice(pos+a.length);
   check("forward after identity "+pn+"."+sn,eq(id(current),pin(s.after)));
  }
  check("whole forward source "+pn,current===text(pair.after_ref));
  for(let sn=pair.stages.length-1;sn>=0;sn--){
   const s=pair.stages[sn],a=s.old_ref?text(s.old_ref):s.old,b=s.new_ref?text(s.new_ref):s.new;
   const positions=s.positions.map((p,i)=>p+i*(b.length-a.length));
   for(const pos of [...positions].reverse()){check("reverse span "+pn+"."+sn+"."+pos,current.slice(pos,pos+b.length)===b);current=current.slice(0,pos)+a+current.slice(pos+b.length);}
   check("reverse before identity "+pn+"."+sn,eq(id(current),pin(s.before)));
  }
  check("whole reverse source "+pn,current===text(pair.before_ref));
 }
 check("original byte number fingerprint primitives reused",block(v,"  const require =","  require(obj(input)")===block(old,"  const require =","  require(obj(input)"));
 check("actual function not a fixture",v.startsWith("/* SOURCE-ONLY actual-output verifier")&&v.includes("function verifyOriginal18RemainingThreeActual(input,U)"));
 check("actual source contains no I/O or native invocation",!/\b(?:fetch|spawn|execSync|spawnSync|XMLHttpRequest|importScripts)\s*\(|require\s*\(\s*["'](?:node:)?(?:fs|child_process)/.test(v));
 check("complete fixed scope bytes",eq(id(template.fixed_scope.body),pin(template.fixed_scope.record))&&pin(template.fixed_scope.record).git_blob==="4ef858ad7e38f75c9e71d2b817b686a5e106c863");
 check("complete fixed supplier bytes",eq(id(template.fixed_supplier_manifest.body),pin(template.fixed_supplier_manifest.record))&&pin(template.fixed_supplier_manifest.record).git_blob==="246e23132c769c7be2b167f93e0d6a1d95a8d810");
 const authorIndex=JSON.parse(input.source_author_index.body),authorChecks=JSON.parse(input.author_source_checks.body);
 check("whole sole author index",eq(id(input.source_author_index.body),pin(input.source_author_index.record))&&pin(input.source_author_index.record).git_blob==="a65c869b965454e44b5ad5b02b4a6f63739a4341");
 check("whole retained author397 result",eq(id(input.author_source_checks.body),pin(input.author_source_checks.record))&&authorChecks.check_count===397&&input.author_source_checks.reused_without_invocation===true);
 check("sole author selected source joins",eq(pin(authorIndex.selected.verifier),pin(input.reviewed_source.verifier))&&eq(pin(authorIndex.selected.input_template),pin(input.reviewed_source.template))&&eq(pin(authorIndex.selected.output_contract),pin(input.reviewed_source.contract))&&eq(pin(authorIndex.selected.full_inverse),pin(input.reviewed_source.inverse)));
 check("sole author current slots unbound",authorIndex.future_current_expected_fields===19&&authorIndex.future_current_fields_all_null===true&&authorIndex.actual_verifier_invocations===0&&authorIndex.synthetic_current_fixtures===0);
 check("template19 external NULL",Object.keys(template.external_expected).length===19&&Object.values(template.external_expected).every(x=>x===null)&&Object.keys(template.raw_files).length===0);
 check("no current fixture schema",template.schema==="p196-original18-remaining3-actual-input-v1"&&template.status==="INACTIVE_SOURCE_ONLY_NO_CURRENT_OUTPUT_OR_EXPECTED_EXECUTION");
 check("contract externals match template",eq([...contract.actual_verifier.mandatory_external_expected_fields].sort(),Object.keys(template.external_expected).sort())&&contract.actual_verifier.all_future_externals_null===true);
 check("current3 full5/60",targets.length===3&&eq(targets.map(t=>t.full_statements.map(s=>s.explicit_arguments)),[[0,6,18],[18],[18]])&&scope.counts.native_stages===9);
 check("literal parent source controller and helper",pin(contract.producer.controller).git_blob==="8a297eb8dfb2d31b494dde9c86924941198cf49c"&&pin(contract.producer.prefix_helper).git_blob==="1c1171386699bb2f427e71365b547ccc6aebfc35");
 const seenModules=new Set(),rows=[],members=[];
 for(let ti=0;ti<targets.length;ti++){
  const row=targets[ti];check("fresh module unique "+ti,!seenModules.has(row.module)&&!Object.hasOwn(scope.accepted352.objects,row.module)&&row.module!==scope.accepted340.module);seenModules.add(row.module);
  for(let k=0;k<3;k++){
   const number=3*ti+k+1,kind=["compile","replay","audit"][k],name=String(number).padStart(2,"0")+"-"+kind;
   rows.push({number,kind,name,row});
   for(const tail of["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+name+"/"+tail);
   members.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  }
 }
 for(const phase of["before-native","after-native"]){for(const tail of["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/compiler-"+phase+"/"+tail);members.push("compiler-"+phase+".json");}
 members.push("compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","accepted31-prefix352-validation.json","original18-remaining3-acceptance.json","attempt-result.json");
 check("exact70 derived native set",members.length===70&&new Set(members).size===70&&eq([...members].sort(),contract.native_success.required_members));
 check("native70 decomposition",contract.native_success.stage_bundle_originals===54&&contract.native_success.compiler_bundle_originals===10&&contract.native_success.nonstage_originals===6&&contract.native_success.native_original_members===70);
 check("contract9 stage rows",contract.native_success.stage_rows.length===9);
 for(let i=0;i<9;i++){
  const a=rows[i],b=contract.native_success.stage_rows[i];
  check("literal serial target row "+a.name,b.number===a.number&&b.kind===a.kind&&b.name===a.name&&b.module===a.row.module&&eq(b.full_statements,a.kind==="audit"?a.row.full_statements:null)&&eq(b.full_endpoints,a.kind==="audit"?a.row.endpoints:null)&&b.explicit_arguments===(a.kind==="audit"?a.row.full_statements.reduce((n,s)=>n+s.explicit_arguments,0):null));
 }
 const bind=contract.separate_current_host_bindings;
 check("two bindings external to native70",eq(bind.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"])&&bind.prefix==="REMAINING3_HOST_BINDING"&&bind.first_transfer_id===8700000000&&bind.maximum_files===2&&bind.native_raw_members_added===0);
 check("bounded binding bytes and chunks",bind.per_file_bytes===1048576&&bind.total_original_bytes===2097152&&bind.console_bytes===4194304&&bind.chunk_raw_bytes===12288&&bind.chunk_base64_bytes===16384&&bind.wall_seconds===20&&bind.missing_originals_synthesized===0);
 contains("raw exact membership gate",v,[
  'require(expectedSuccess.length===70&&new Set(expectedSuccess).size===70',
  'keys(input.raw_files,Object.keys(e.raw_file_records)',
  'require(expectedSuccess.includes(name)',
  'pinned(item.record,e.raw_file_records[name]',
  'require(p.bytes <= max',
  'require(!own(item,"parts"),"Ambiguous original transport")',
  'require(part.offset===offset',
  'piece.length<=32768',
  'require(offset===p.bytes',
  'U.assertIdentity(U.rawIdentity(bytes),p',
  'const a=U.parseLosslessJSON(U.utf8Decode(bytes))',
  'if(e.terminal_outcome==="SUCCESS")require(missingSuccess.length===0'
 ]);
 check("literal stage-bundle exporter",exporter.includes('for tail in ("started.json", "process-result.json", "stdout.bin", "stderr.bin")')&&exporter.includes('self.required("stage-inputs/" + name + ".json")')&&exporter.includes('self.required("stage-results/" + name + ".json")'));
 for(const member of["compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","accepted31-prefix352-validation.json","original18-remaining3-acceptance.json","attempt-result.json"])check("producer explicit native receipt "+member,c.includes('self.export("required", "'+member+'")'));
 contains("external authority required",v,[
  'for(const k of ["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record"])pin(e[k])',
  'for(const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])require(hex40(e[k])',
  'e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome)',
  'for(const old of [old340.execution,old352.execution])require(e.run_id!==old.run_id&&e.job_id!==old.job_id&&e.source_commit!==old.source_commit',
  'require(obj(e.root_component_binding)&&obj(e.effective_component_binding)',
  'hashText(e.root_component_binding.body,e.root_component_binding.record',
  'hashText(e.effective_component_binding.body,e.effective_component_binding.record',
  'root.state==="ROOT_BOUND_COMPACT25_EXISTING_SUPPLIERS_ACCEPTED352_FOR_THREE_FRESH"',
  'root.supplier_mode==="RESTORE_ACCEPTED25_MERGE_EXISTING3_RESTORE340_RESTORE352_BUILD_THREE_NEW"',
  '"8a297eb8dfb2d31b494dde9c86924941198cf49c"',
  'keys(binding,Object.keys(root)',
  'if(!["input_root","runtime_root","whole_current_carrier_custody"].includes(k))same(root[k],binding[k]',
  'keys(boundSecond.relative_paths,Object.keys(old352.objects)',
  'compact.source_compiles_claimed===0&&compact.new_mathematical_credit===0'
 ]);
 check("producer current cwd literal",c.includes('g.WORK_NAME = "p196-original18-remaining3-after352"')&&v.includes('const cwd=e.runner_temp+"/p196-original18-remaining3-after352/context"'));
 check("context dirs from exact scope",v.includes('binding.input_root===e.runner_temp+"/"+scope.paths.input_directory')&&v.includes('binding.runtime_root===e.runner_temp+"/"+scope.paths.runtime_directory'));
 contains("strict commands and process boundaries",v,[
  'const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]',
  '[lean,...flags,"--root="+cwd,"-o",s.row.context_object,s.row.context_source]',
  '[checker,"-v",s.row.module]',
  '[lean,...flags,"--root="+cwd,s.row.context_audit]',
  'same(start.command,commands[name]',
  'start.cwd===cwd && start.source_commit===e.source_commit',
  'env.LEAN_PATH===cwd && env.LEAN_SYSROOT===runtime+"/runtime/toolchain"',
  'env.LEAN_NUM_THREADS==="1" && env.KERNEL_REPLAY_JOBS==="1" && env.KERNEL_REPLAY_BATCH_SIZE==="1"',
  'start.cpu_affinity.length===1',
  'start.virtual_memory_bytes===8589934592 && start.default_stack_unchanged===true',
  'same(p[k],start[k]',
  'pinned(p[k],rawPin(prefix+tail)',
  'p.status==="PASS" && p.returncode===0 && p.timed_out===false',
  'p.warning_seen===false',
  'p.raw_streams_complete===true',
  'p.residual_group_after_leader_exit===false && p.cleanup_error===null'
 ]);
 contains("compiler/current controls",v,[
  'c.version===scope.runtime.expected_version&&c.stderr_used_for_version===false',
  'same(c.process,p',
  'U.utf8Decode(raw["stages/"+name+"/stdout.bin"]).trim()===scope.runtime.expected_version',
  'c.lean_identity.sha256===scope.runtime.lean_sha256',
  'keys(observedCompilers,["before-native","after-native"]',
  'if(observedCompilers["after-native"])require(attempted.length===9&&Object.values(stages).every(r=>r.status==="PASS")',
  'same(a.compiler_observations,observedCompilers'
 ]);
 contains("nine exact serial stages",v,[
  'same(attempted,stageNames.slice(0,attempted.length)',
  'attempt.completed_stage_records.length===attempted.length',
  'r.module===module&&r.kind===kind&&r.classification==="NEW_SOURCE"',
  'same(r.command,commands[name]',
  'si.full_interface_count===(kind==="audit"?row.endpoints.length:null)',
  'same(si.context_before,r.context_before',
  'keys(r.direct_dependency_objects,row.imports',
  'pinned(si.source,row.source',
  'pinned(r.context_before[row.context_audit],row.audit',
  'same(r.process,p',
  'r.process!==null&&r.context_after!==null&&r.error===null',
  'i===attempted.length-1',
  'pinned(ref.record,rawPin("stage-results/"+name+".json")',
  'same(r.context_before,epoch'
 ]);
 contains("strict current axioms with no historical override",v,[
  'require(found.length===expected.length&&new Set(found.map(x=>x.endpoint)).size===found.length',
  'same(found.map(x=>x.endpoint).sort(),[...expected].sort()',
  'x.list.every(v=>scope.allowed_axioms.includes(v))',
  'else require(r.observed_axioms===null',
  'same(stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms,r.observed_axioms'
 ]);
 check("current print parser has no Fifteen override",!block(v,"  function printed(","  function checkPriorReceipt(").includes("occurrences")&&!block(v,"  function printed(","  function checkPriorReceipt(").includes("stage===6"));
 check("exact historical340 full bodies",Object.keys(template.historical_accepted340_originals).length===7);
 for(const[name,item]of Object.entries(template.historical_accepted340_originals))check("historical340 bytes "+name,eq(id(item.body),pin(item.record))&&eq(pin(item.record),pin(scope.accepted340.originals[name])));
 check("exact historical35252+2 bodies",Object.keys(template.historical_accepted352_originals).length===54&&Object.keys(template.historical_accepted352_originals).filter(n=>!n.startsWith("host-bindings/")).length===52);
 for(const[name,item]of Object.entries(template.historical_accepted352_originals))check("historical352 bytes "+name,eq(id(item.body),pin(item.record))&&eq(pin(item.record),pin(scope.accepted352.originals[name])));
 for(const[name,item]of Object.entries(template.historical_accepted352_authority))check("authored scoped352 authority bytes "+name,eq(id(item.body),pin(item.record))&&eq(pin(item.record),pin(scope.accepted352.authority[name])));
 contains("authored wrappers and raw lossless split",v,[
  'if(name==="root"||name==="peer")',
  'historical[name]=JSON.parse(item.body)',
  'historical[name]=hashText(item.body,item.record',
  'if(name.endsWith(".json"))original352[name]=U.parseLosslessJSON(item.body).value',
  'const value=JSON.parse(item.body)',
  'same(oldFailed.context_before,oldStage06.context_after',
  'oldFailed.context_after===null&&oldFailed.process===null',
  '!own(original352,"compiler-after-native.json")&&!own(original352,"original18-remaining5-acceptance.json")',
  'historicalFifteen.stage===6',
  'historicalFifteen.occurrences===2',
  'historicalFifteen.full_endpoints===1'
 ]);
 const epochs=contract.current_context;
 check("complete declared restoration epochs",eq(epochs.base25,{objects:25,files:60})&&eq(epochs.existing_suppliers,{objects:28,files:71})&&eq(epochs.accepted340,{objects:29,files:74})&&eq(epochs.accepted352,{objects:31,files:80})&&eq(epochs.initial,{objects:31,files:86})&&eq(epochs.final,{objects:34,files:89}));
 contains("full epoch and restoration correspondence",v,[
  'keys(epoch,Object.keys(expected)',
  'fingerprint(epoch[path]',
  'pinned(epoch[path],p',
  'same(objects[m],epoch[m.replace(/\\./g,"/")+".olean"]',
  'base.schema==="p196-original18-six-base-parent-validation-v1"',
  'same(base.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger',
  'checkEpoch(baseEpoch,scope.parent_context',
  'checkEpoch(mergedEpoch,scope.merged_parent_context',
  'same(supplierValidation.supplier_provenance,expectedProvenance',
  'same(prefixValidation.current_carrier,boundFirst',
  'checkEpoch(prefix340Epoch,old340.restored_context',
  'same(prefix352Validation.current_carrier,boundSecond',
  'same(prefix352Validation.original_full86_record,old352.originals["stage-results/06-audit.json"]',
  'checkEpoch(parentEpoch,old352.restored_context',
  'prefix352Validation.failed_stage07_object_installed===false',
  'keys(initial,[...Object.keys(parentEpoch),...added]',
  'same(initial[p],parentEpoch[p]',
  'require(!own(epoch,path)',
  'keys(after,[...Object.keys(epoch),path]',
  'same(after[p],epoch[p]',
  'else same(r.context_after,epoch',
  'same(a.final_context_records,finalEpoch'
 ]);
 check("whole prior charge exact",eq(scope.retry_budget.aggregate_debit,{wall_seconds:662,cpu_seconds:605})&&eq(contract.budget.prior_cumulative_debit,{wall_seconds:662,cpu_seconds:605})&&eq(contract.budget.available_before_current_costs,{wall_seconds:538,cpu_seconds:595}));
 check("whole prior exact decimal strings",scope.retry_history.exact_observed_decimal_literals.current_measured_child_cpu_seconds==="402.38713199999995"&&scope.retry_history.exact_observed_decimal_literals.cumulative_charged_cpu_seconds==="604.387132"&&scope.retry_history.exact_observed_decimal_literals.cumulative_charged_wall_seconds==="661.508569941");
 contains("lossless exact prior charge and cumulative current fields",v,[
  'numericLexeme(oldCosts[field])===literal',
  '(n+d-1n)/d===BigInt(debit)',
  'same(oldCosts.conservative_prior_debit,{wall_seconds:221,cpu_seconds:202}',
  'same(r.prior_original352_cost_validation,priorValidationExpected',
  'c.schema==="p196-original18-remaining3-original352-cumulative-cost-v1"',
  'same(c.conservative_prior_debit,budget.aggregate_debit',
  'same(c.unchanged_aggregate_caps,budget.original_aggregate_caps',
  'c.prior_completed_child_cpu_is_measured===true',
  'c.older329_completed_cpu_seconds===null',
  'c.prior_debit_is_measurement===false',
  'a===debit+b',
  'between(c.cumulative_charged_wall_seconds,0,1200',
  'between(c.cumulative_charged_cpu_seconds,0,1200',
  'cmp(c.current_attempt_wall_seconds,r.aggregate_native_wall_seconds)>=0'
 ]);
 contains("literal producer cumulative field join",c,[
  '"prior_original352_cost_validation": self.prior_cost_validation',
  '"retry_cumulative_costs": self.retry_cost_record()',
  '"schema": "p196-original18-remaining3-original352-cumulative-cost-v1"',
  '"prior_completed_child_cpu_is_measured": True',
  '"older329_completed_cpu_seconds": None',
  '"cumulative_charged_wall_seconds": debit["wall_seconds"] + current_wall',
  '"cumulative_charged_cpu_seconds": debit["cpu_seconds"] + current_cpu',
  'wall -= debit["wall_seconds"]',
  'cpu -= debit["cpu_seconds"]'
 ]);
 contains("literal prior helper report join",h,[
  '"schema": "p196-original18-remaining3-actual352-prior-validation-v1"',
  '"status": "SCOPED_TWO_FULL18_ACCEPTED_FAILED_STAGE07_EXCLUDED"',
  '"original_context_files": 86, "selected_context_files": 80, "selected_objects": 31',
  '"failed_stage_context_after": None, "failed_stage_object_installed": False',
  '"cumulative_debit_is_exact_measurement": False',
  '"schema": "p196-original18-remaining3-actual352-restoration-v1"',
  '"status": "EXACT31_ACCEPTED_OBJECTS_AND80_CONTEXT_FILES_RESTORED"'
 ]);
 contains("success count and retained-authority joins",v,[
  'a.status==="THREE_REMAINING_MODULES_FIVE_FULL_ENDPOINTS60_ACCEPTED"',
  'const counts={fresh_module_count:3,fresh_full_endpoint_count:5,fresh_explicit_arguments:60',
  'retained_parent_objects:31,retained_parent_context_files:80',
  'infrastructure_new_mathematical_credit:0,final_context_objects:34,final_context_files:89',
  'pinned(a.accepted352_validation_record,rawPin("accepted31-prefix352-validation.json")',
  'same(a.parent_object_epoch,prefix352Validation.current_object_epoch',
  'same(a.current_stage_records,attempt.completed_stage_records',
  'keys(a.fresh_modules,targets.map(r=>r.module)',
  'same(attempt.accepted_fresh_modules,a.fresh_modules',
  'endpoints.length===5&&fullStatements.reduce((n,s)=>n+s.explicit_arguments,0)===60',
  'attempt.last_started_stage==="compiler-after-native"&&attempt.raw_export_errors.length===0'
 ]);
 contains("failure never full admission",v,[
  'if(e.terminal_outcome==="FAILURE")',
  'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"',
  'full_component_admission:false',
  'diagnostic_accepted_fresh_modules:attempt.accepted_fresh_modules',
  'no_missing_context_or_stream_reconstructed:true',
  'status:"MATCHED_REMAINING3_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"',
  'full_host_or_archive_admission:false',
  'host_custody_or_archive_authenticated_by_this_verifier:false',
  'binary_payloads_acquired_or_authenticated_by_this_verifier:false',
  'old_proof_suites_executed:0,native_processes_executed_by_verifier:0'
 ]);
 check("contract source-only operations",Object.values(contract.operations).every(x=>x===0));
 check("no current actual output in template",template.unresolved_host_boundary.some(x=>x.includes("No current or synthetic success fixture")));
 return{schema:"p196-remaining3-actual-verifier-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_REMAINING3_ACTUAL_VERIFIER",check_count:checks.length,failed_checks:0,checks,selected:input.reviewed_source,scope:{native_originals:70,separate_bindings:2,new_modules:3,endpoints:5,arguments:60,stages:9,parent_objects:31,parent_files:80,initial_files:86,final_objects:34,final_files:89,prior_wall:662,prior_cpu:605,group_cap:1200},inverse:{pairs:3,stages:64,positions:69},authorship_disclosure:input.authorship_disclosure,operations:input.operations,current_execution:null,current_actual_verifier_result:null,qualification:"The actual-output verifier was read, not invoked. This executable review authenticates source bodies, complete inverse and producer/consumer joins only. Host/custody authority and genuine current70+2 originals remain external preconditions; no current fixture or native result is manufactured."};
}
