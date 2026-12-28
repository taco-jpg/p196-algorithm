function verifySixRowsFutureCutPreparation(files,H) {
 const checks=[],need=(name,p)=>checks.push({name,pass:!!p}),parse=n=>JSON.parse(files[n]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=H.fingerprint;
 const plan=parse('PLANNED_OBJECT_OVERLAY.json'),old=parse('history/C03DB_EXACT_OBJECT_OVERLAY.json'),native=parse('history/C03DB_LEAN_VERIFICATION.json'),component=parse('history/C03DB_COMPONENT_REPORT.json'),delta=parse('WRAPPER_DELTA.json'),authority=parse('attempt_01/NATIVE_SLOT_AUTHORITY.json'),runtime=parse('RUNTIME_BINDINGS.json'),iface=parse('PUBLIC_INTERFACES.json'),scope=parse('OUTAGE_AND_PREPARATION_SCOPE.json'),global=parse('suppliers/GlobalCuts/LEAN_VERIFICATION.json'),first=parse('suppliers/GlobalCuts/reference/FirstExit_LEAN_VERIFICATION.json'),gd=parse('suppliers/GlobalCuts/DEPENDENCY_OBJECTS.json');
 const wrapper=files['attempt_01/verify_three_stages.py'],base=files['history/C03DB_CHECKED_WRAPPER.py.txt'],rows=plan.module_path_and_whole_byte_bindings;
 need('exact current source',eq(pin(files['NormalSixteenSixRowsFutureCut.lean']),{bytes:26626,sha256:'07a5788c2db2c4b070f7a0369cb4f1bf035e0dfa2926a36766383d470bf0e5c8',git_blob_sha1:'69cd0407f009a04db34e774f3fb81d7dff25a021',mode:'100644'}));
 need('exact full expanded audit',eq(pin(files['NormalSixteenSixRowsFutureCutAudit.lean']),{bytes:32608,sha256:'cbcda19631e4eeb84a695c9d1e347e4657e22d07f41e5a5352f5b33b676e20d4',git_blob_sha1:'ad01c008ff7b5b7860c3796209539fb51c24a0ab',mode:'100644'}));
 need('51 actual arguments',iface.actual51_arguments.length===51);
 need('zero new actual premises',iface.additional_actual_premises===0);
 need('no full six-state closure',iface.full_six_state_closure===false);
 need('conditional reflected C1 retained',iface.appended_conclusion.includes('39 = 0 →')&&iface.appended_conclusion.includes('- 40) = 1)'));
 const endpoints=['frame_terminal_room','frame_reflected_b_zero','frame_future_cuts','same_u26_nine_one_nine_six_rows_future_cut'];
 for(const name of endpoints){
  need('source print '+name,files['NormalSixteenSixRowsFutureCut.lean'].split('#print axioms '+name+'\n').length===2);
  need('audit print '+name,files['NormalSixteenSixRowsFutureCutAudit.lean'].split('#print axioms literal_'+name+'\n').length===2);
 }
 need('exact wrapper endpoint list',wrapper.includes("endpoints=['frame_terminal_room','frame_reflected_b_zero','frame_future_cuts','same_u26_nine_one_nine_six_rows_future_cut']"));
 need('whole wrapper current pin',eq(pin(wrapper),delta.current));
 need('whole wrapper baseline pin',Object.entries(pin(base)).every(([k,v])=>delta.baseline[k]===v));
 let inverse=wrapper;
 for(let n=delta.operations.length-1;n>=0;n--){const op=delta.operations[n],count=inverse.split(op.after).length-1;need('unique inverse '+n,count===1);if(count===1)inverse=inverse.replace(op.after,op.before);}
 need('whole inverse exact',inverse===base);
 need('ten delta groups',delta.operations.length===10);
 need('all native stage code unchanged',wrapper.slice(wrapper.indexOf('def save():'))===base.slice(base.indexOf('def save():')));
 const literals=['rc=proc.wait(timeout=60)','resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))','resource.setrlimit(resource.RLIMIT_CPU,(60,60))','resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))','assert 2 in allowed_affinity;cpu=2','os.sched_setaffinity(0,{cpu})','block=f.read(1048576)',"'child_cpu_delta':{k:cpu_after[k]-cpu_before[k] for k in cpu_before}","row['phase_timestamps']=phases"];
 for(const literal of literals)need('preserved control '+literal,wrapper.includes(literal));
 for(const [name,r]of[['parent',native],['global',global],['first',first]])need('saved three-stage pass '+name,r.status.startsWith('PASS_COMPILE_OFFICIAL_REPLAY_')&&r.stages.length===3&&r.stages.every(s=>s.returncode===0&&!s.timed_out));
 need('55 exact inputs',rows.length===55&&new Set(rows.map(r=>r.relative_path)).size===55);
 need('54 project plus Foundation',rows.filter(r=>r.role==='pinned_input').length===54&&rows.filter(r=>r.role==='pinned_foundation').length===1);
 need('matching declared counts',plan.pinned_project_input_count===54&&plan.total_objects===55&&plan.separate_foundation_count===1);
 need('52 saved parent input rows',old.module_path_and_whole_byte_bindings.length===52);
 for(const previous of old.module_path_and_whole_byte_bindings){const r=rows.find(r=>r.module===previous.module);need('exact parent input '+previous.module,!!r&&r.relative_path===previous.relative_path&&r.original_path===previous.overlay_path&&r.role===previous.role&&eq(r.expected_binding,previous.expected_binding));}
 for(const [name,expected]of[['NormalSixteenUpperFourSixteenExclusion',component.object],['FutureNineFirstExit',first.object],['FutureNineGlobalCuts',global.object]]){const r=rows.find(r=>r.module===name);need('added checked object '+name,!!r&&eq(r.expected_binding,expected)&&r.role==='pinned_input');}
 for(const [path,sha]of Object.entries(gd)){const r=rows.find(r=>r.relative_path===path.split('/').pop());need('global transitive dependency '+path,!!r&&r.expected_binding.sha256===sha);}
 need('six global joins',Object.keys(gd).length===6&&plan.global_cut_transitive_joins.length===6);
 need('complete input byte sum',plan.input_bytes===rows.reduce((n,r)=>n+r.expected_binding.bytes,0));
 need('all physical identities explicitly pending',rows.every(r=>r.current_physical_verification===null&&!('original_inode'in r)&&!('binding'in r)));
 for(const r of plan.source_and_audit_copies)need('planned copy '+r.original_path,eq(r.binding,pin(files[r.original_path.split('/').pop()])));
 need('plan exact wrapper selector',wrapper.includes("'"+pin(files['PLANNED_OBJECT_OVERLAY.json']).sha256+"'"));
 need('current source and readback selectors',wrapper.includes(plan.source_commit)&&wrapper.includes(plan.source_readback));
 for(const key of ['compiler','checker'])need('runtime binding '+key,Object.entries(native.runtime[key]).every(([k,v])=>runtime[key][k]===v));
 need('Foundation exact across suppliers',eq(rows.find(r=>r.role==='pinned_foundation').expected_binding,native.foundation)&&eq(global.foundation,native.foundation)&&eq(first.foundation,native.foundation));
 need('runtime equivalence qualified',runtime.whole5145_runtime_equivalence===false&&plan.whole5145_runtime_equivalence===false);
 need('disabled authority',authority.authorized===false&&authority.task===null&&authority.restoration_verified===false&&authority.root_review_complete===false);
 need('authority source audit plan exact',eq(authority.source,pin(files['NormalSixteenSixRowsFutureCut.lean']))&&eq(authority.audit,pin(files['NormalSixteenSixRowsFutureCutAudit.lean']))&&eq(authority.overlay,pin(files['PLANNED_OBJECT_OVERLAY.json'])));
 need('authority input counts and CPU',authority.project_inputs===54&&authority.separate_foundation===1&&authority.total_inputs===55&&authority.cpu===2&&authority.one_attempt_only===true);
 for(const literal of ["authority['restoration_verified'] is True","authority['root_review_complete'] is True","authority['task']['status']=='active'","authority['task']['expiresAt']>time.time_ns()//1000000","authority['root_review_binding'] is not None","authority['physical_restoration_receipt']==binding(overlay/'PHYSICAL_OVERLAY_READBACK.json')"])need('current guard '+literal,wrapper.includes(literal));
 need('no current Python or native execution',scope.python_parser_run===false&&scope.materializer_run===false&&scope.current_native_processes===0&&scope.new_object===null&&delta.python_ast_validation===null);
 need('offline status and zero session',scope.host_observation.status==='OFFLINE'&&scope.host_observation.no_shell_or_native_session_started===true);
 need('no materialization assertion',plan.current_overlay_materialized===false&&plan.physical_rows_verified===null);
 const materializer=files['MATERIALIZE_EXACT_OVERLAY.py'];
 need('materializer no native execution',!materializer.includes('subprocess')&&!materializer.includes('Popen')&&!materializer.includes('os.system'));
 need('fresh materialization paths and report',materializer.includes("assert not (root / 'objects').exists()")&&materializer.includes("PHYSICAL_OVERLAY_READBACK.json').open('x')"));
 need('materializer whole stream checks',materializer.includes('f.read(1048576)')&&materializer.includes("pin(row['original_path']) == row['expected_binding'] == pin(row['overlay_path'])"));
 need('materializer authority stays disabled',materializer.includes("assert authority['authorized'] is False")&&materializer.includes("'authority_still_disabled': True"));
 const failed=checks.filter(r=>!r.pass);
 return {schema:1,status:failed.length?'FAIL_DISABLED_PREPARATION_DATA':'PASS_DISABLED_PREPARATION_DATA',entry:'verifySixRowsFutureCutPreparation',check_count:checks.length,failed_count:failed.length,checks,native_processes:0,python_execution:0,physical_materialization:0,old_source_or_native_suites_rerun:0};
}
