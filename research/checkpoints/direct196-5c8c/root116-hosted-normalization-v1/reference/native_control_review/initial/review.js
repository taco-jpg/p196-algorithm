function reviewNativeAdaptation(input, pin) {
 const checks=[],findings=[];
 const check=(ok,name,detail=null)=>{checks.push({name,passed:!!ok,detail});if(!ok)findings.push({name,detail});};
 const canon=x=>x&&typeof x==='object'?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const B=input.bodies,raw=p=>{if(typeof B[p]!=='string')throw Error('Missing exact input '+p);return B[p];},J=p=>JSON.parse(raw(p));
 const M=JSON.parse(input.capsule),C=J('controls/config.json'),P=J('input/providers.json');
 const oldC=J('reference/original_review/config.json'),partialC=J('reference/partial_batch/controls/config.json');
 const norm=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.blob});
 const pinEq=(s,p)=>{const r=pin(s);return r.bytes===p.bytes&&r.sha256===p.sha256&&r.blob===(p.git_blob||p.blob);};
 const safe=p=>typeof p==='string'&&!p.startsWith('/')&&!p.split('/').some(x=>x==='..'||x==='.'||!x);
 check(pin(input.capsule).blob==='3aa70e01505ca8303035a97ede97023220c3834d','exact subject capsule');
 check(M.status==='COMPLETE_CONTROL_INPUTS_HOST_PREPARATION_PENDING','no host-preflight claim');
 check(M.files.length===147&&new Set(M.files.map(r=>r.relative_path)).size===147&&new Set(M.files.map(r=>r.git_blob)).size===107,'147 unique paths /107 whole physical bodies');
 for(const row of M.files){
  check(safe(row.relative_path)&&row.git_mode==='100644','safe regular capsule path '+row.relative_path);
  check(pinEq(raw(row.relative_path),row),'complete bytes/SHA256/Git '+row.relative_path);
  check(row.archive_path===(row.relative_path.endsWith('.lean')?row.relative_path+'.txt':row.relative_path),'archival Lean transport name '+row.relative_path);
 }
 const rows=new Map(M.files.map(r=>[r.relative_path,r]));
 check(!rows.has('controls/manifest.json')&&!M.files.some(r=>/^stage\/(attempts|accepted|completion)/.test(r.relative_path)),'no invented new native manifest/outcome/acceptance');
 check(eq(M.counts,{accepted_providers:124,graph_nodes:126,new_targets:2,full_theorem_assertions:5,predicate_bodies:0,axiom_endpoints:5,required_new_actions:8}),'fixed125? exact124/126 full5/zero predicates/eight gates');
 const names=['P196.Direct196Overflow.BTwoEightNineFourthBound','P196.Direct196Overflow.BOneFiveTenFourthLowerBound'];
 check(eq(C.targets.map(t=>t.module),names)&&eq(C.fixed_order,names)&&eq(C.targets.map(t=>t.short),['289','1510']),'only the two reviewed normalization retries, fixed order');
 check(C.execution_owner==='/root/lean_environment'&&C.control_author==='/root/lean_environment'&&C.native_invocation_owner==='/root/lean_environment','authorized execution/control owner');
 check(eq(C.source_peer_authors,['/root'])&&Object.values(C.source_authors).every(x=>x==='/root/issue_frontier'),'distinct mathematical source and review roles');
 check(eq(C.limits,{seconds_per_action:1200,address_space_bytes:8589934592,threads:1})&&eq(C.limits,P.limits)&&eq(C.limits,partialC.limits),'unchanged1200s/8GiB/one-thread limits');
 check(eq(C.runtime,P.runtime)&&eq(C.runtime,partialC.runtime)&&C.runtime.compiler_sha256==='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'&&C.runtime.checker_sha256==='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9','same original compiler/checker/toolchain');
 check(eq(C.allowed_axioms,['propext','Classical.choice','Quot.sound'])&&eq(C.allowed_axioms,P.allowed_axioms),'allowed axioms literal');
 check(eq(C.historical_boundaries,partialC.historical_boundaries)&&eq(C.retained_acceptances,partialC.retained_acceptances),'inherited three-gate and retained-native qualifications literal');
 check(C.historical_boundaries.original_historical_gate_count===3&&C.historical_boundaries.historical_wall_seconds===1210&&!C.historical_boundaries.new_fourth_historical_gate_imputed&&!C.historical_boundaries.canonical_adoption_imputed,'no fourth historical gate or canonical upgrade');
 check(C.accepted_proof_replays===0&&C.provider_authority.accepted_dependency_rebuilds===0&&C.provider_authority.accepted_dependency_replays===0&&M.accepted687_replays===0,'zero accepted-provider work');
 check(C.local_recovery.hosted_activation==='HELD'&&C.local_recovery.unknown8810==='HOST_LOSS_UNKNOWN_NOT_ACCESSED','hosted held and8810 unknown retained');
 check(!C.targets.some(t=>/214126|BTwoFourteenTwelveSixReturn|BTenFifteenZeroFourth|BSixEightSevenFourthBound/.test(t.module)),'accepted214126/10150/687 excluded from invocation');
 for(const x of [...C.authority_inputs,...C.source_packet_maps,...C.source_packet_payloads,...C.source_peers,...C.source_peer_payloads,C.source_graph_plan,C.original_whole_review.config,C.original_whole_review.helper]){
  check(rows.has(x.relative_path)&&pinEq(raw(x.relative_path),x),'complete config reference '+x.relative_path);
 }
 const pm=J('peers/2891510/path_map.json'),result=J('peers/2891510/actual_checks.json'),assess=J('peers/2891510/assessments.json');
 check(pm.passed===846&&pm.failed===0&&result.passed===846&&result.failed===0&&result.checks.length===846&&result.checks.every(x=>x.pass===true),'retained actual846/0 source peer, not rerun');
 check(assess.length===18&&pm.assessments===18&&pm.reviewer==='/root'&&pm.source_author==='/root/issue_frontier','retained18 assessments and distinct roles');
 check(pm.initial_checker_diagnostic.passed===844&&pm.initial_checker_diagnostic.failed===2&&pm.initial_checker_diagnostic.candidate_changed===false,'original checker-only diagnostic preserved');
 for(const row of pm.files)check(pinEq(raw('reference/original_review/peers/2891510/'+row.relative_path),row),'old helper complete peer payload '+row.relative_path);
 check(pin(raw('reference/original_review/source_peer_original.py')).blob==='cef6478c4be81abcc10d610af7614c7e0fcab895','literal historical source-peer helper');
 check(Object.keys(P.providers).length===124&&P.topological_order.length===124&&new Set(P.topological_order).size===124,'exact124 provider table/order');
 const graph={},seen=new Set();let providerEdges=0;
 for(const n of P.topological_order){const r=P.providers[n];check(!!r&&r.imports.every(d=>seen.has(d)||d==='Lean'||d==='Std'),'provider topological imports '+n);seen.add(n);graph[n]=r.imports;providerEdges+=r.imports.filter(d=>d!=='Lean'&&d!=='Std').length;}
 check(providerEdges===192,'192 inherited project import edges');
 for(let i=0;i<C.targets.length;i++){
  const t=C.targets[i],ot=oldC.targets[i],r=C.repair_authorities[i],p=J(t.source_plan_path),op=J(C.original_whole_review.root+'/'+ot.source_plan_path);
  const src=raw(t.source_path),aud=raw(t.audit_path),osrc=raw(C.original_whole_review.root+'/'+ot.source_path),oaud=raw(C.original_whole_review.root+'/'+ot.audit_path);
  check(pinEq(src,t.source)&&pinEq(aud,t.audit)&&pinEq(raw(t.source_plan_path),t.plan),'selected complete source/audit/plan '+t.short);
  check(eq(p.providers,P.providers)&&eq(p.providers,op.providers),'literal all124 provider records '+t.short);
  for(const key of ['graph','topological_order','accepted_provider_count','pending_provider_count','node_count','standard_runtime_roots'])check(eq(p[key],op[key]),'unchanged frozen plan '+t.short+'/'+key);
  check(p.accepted_provider_count===124&&p.pending_provider_count===0&&p.node_count===125,'independent exact124/125 '+t.short);
  check(p.target.status==='SOURCE_ONLY_REPAIR_UNCOMPILED','selected status still uncompiled '+t.short);
  for(const k of ['module','audit','imports','theorem_endpoints','definition_endpoints'])check(eq(p.target[k],op.target[k]),'literal public/type contract '+t.short+'/'+k);
  check(aud===oaud,'whole audit bytes unchanged '+t.short);
  const packet=J(r.map.relative_path);
  check(pinEq(raw(r.map.relative_path),r.map)&&eq(norm(packet.source),norm(t.source))&&eq(norm(packet.audit),norm(t.audit))&&eq(norm(packet.dependency_plan),norm(t.plan)),'repair map exact selected tuple '+t.short);
  for(const row of packet.files)check(safe(row.relative_path)&&pinEq(raw(r.root+'/'+row.relative_path),row),'repair complete payload '+t.short+'/'+row.relative_path);
  const repair=J(r.root+'/'+packet.repair.relative_path);let forward=osrc,inverse=src;
  for(const e of repair.edits){check(forward.split(e.old).length===2,'unique forward edit '+t.short);forward=forward.replace(e.old,e.new);}
  for(const e of [...repair.edits].reverse()){check(inverse.split(e.new).length===2,'unique inverse edit '+t.short);inverse=inverse.replace(e.new,e.old);}
  check(forward===src&&inverse===osrc,'whole source forward/inverse '+t.short);
  check(pin(src).bytes-pin(osrc).bytes===[65,28][i]&&repair.byte_delta===[65,28][i],'exact measured65/28byte repair '+t.short);
  const delta=J(r.root_delta.relative_path),count=[13,11][i];
  check(pinEq(raw(r.root_delta.relative_path),r.root_delta)&&delta.passed===count&&delta.failed===0&&delta.checks.length===count&&delta.checks.every(c=>c.pass===true),'actual distinct narrow delta '+t.short);
  check(delta.reviewer==='/root'&&(delta.source_author||delta.author)==='/root/issue_frontier'&&delta.status==='SOURCE_REPAIR_REVIEWED_NATIVE_PENDING'&&delta.native_actions===0,'delta roles/status '+t.short);
  check(delta.original_complete_mathematical_peer==='2fd272d6f33bdd8853897f16f96465e4ff29781d','delta retained whole source peer '+t.short);
  check((delta.new_source||delta.source)===t.source.git_blob&&(delta.old_source||delta.original_source)===ot.source.git_blob&&(delta.new_plan||delta.plan)===t.plan.git_blob,'distinct review exact selected source/plan '+t.short);
  const failure=J(r.failed_outcome.relative_path);
  check(pinEq(raw(r.failed_outcome.relative_path),r.failed_outcome)&&pinEq(raw(r.failed_log.relative_path),r.failed_log),'whole original failure/log '+t.short);
  check(failure.status==='FAILED_PRESERVED'&&failure.module===t.module&&eq(norm(failure.source),norm(ot.source))&&eq(norm(failure.audit),norm(ot.audit)),'failure source/status honesty '+t.short);
  check(failure.actions.length===1&&failure.actions[0].name==='strict-build'&&failure.actions[0].status==='failed'&&failure.actions[0].exit_code===1&&!failure.actions[0].wall_timeout&&failure.actions[0].log_sha256===r.failed_log.sha256,'original failed strict only '+t.short);
  const contracts=p.target.theorem_endpoints;
  check(contracts.length===[3,2][i]&&t.full_theorem_assertions===[3,2][i]&&t.definition_signatures===0&&t.definition_body_assertions===0&&p.target.definition_endpoints.length===0,'full3/2 zero definitions '+t.short);
  for(const q of contracts){
   check(src.includes('theorem '+q.name.split('.').pop()+q.raw_type+' := by'),'complete selected type '+q.name);
   check(aud.includes('example'+q.raw_type+' :=\n  _root_.'+q.name+' '+q.callers.join(' ')),'complete full imported audit '+q.name);
  }
  const eps=s=>[...s.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]);
  check(eq(eps(src),t.endpoints)&&eq(eps(aud),t.endpoints)&&eq(contracts.map(q=>q.name),t.endpoints),'exact endpoint inventory '+t.short);
  check(eq([...src.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),t.imports)&&eq(t.imports,p.target.imports),'literal source imports '+t.short);
  check(!p.providers[names[1-i]]&&!p.providers[t.module]&&!p.graph[names[1-i]],'no cross-target accepted assumption '+t.short);
  graph[t.module]=t.imports;
 }
 const union=J('input/source_graph_plan.json');check(eq(J('input/dependency_graph.json'),graph)&&eq(union.graph,graph),'complete exact union graph');
 check(eq(union.provider_order,P.topological_order)&&eq(union.target_order,names)&&union.provider_count===124&&union.node_count===126,'exact126 topological union metadata');
 const reached=new Set(),roots=new Set();function visit(n){if(n==='Lean'||n==='Std'){roots.add(n);return;}if(reached.has(n))return;reached.add(n);for(const d of graph[n]||[])visit(d);}
 names.forEach(visit);check(reached.size===126&&eq([...reached].sort(),Object.keys(graph).sort())&&eq([...roots].sort(),['Lean','Std']),'minimal full union, no missing or unused providers');
 function compareLines(a,b,expected){const aa=raw(a).split('\n'),bb=raw(b).split('\n');const changed=aa.flatMap((x,i)=>x===bb[i]?[]:[i+1]);check(aa.length===bb.length&&eq(changed,expected),'exact whole line delta '+b,{old:a,changed});return changed;}
 compareLines('reference/runner.original.py','controls/run_pair.py',[2,73,110,118]);
 compareLines('reference/common.original.py','controls/common.py',[1,14,35,39]);
 compareLines('reference/partial_batch/controls/provider_authority.py','controls/provider_authority.py',[17]);
 compareLines('reference/partial_batch/controls/scope_authority.py','controls/scope_authority.py',[1,4,5,6,38,39,42]);
 compareLines('reference/partial_batch/prepare_ram.py','prepare_ram.py',[32,33]);
 compareLines('reference/partial_batch/preflight.py','preflight.py',[16,23,24]);
 compareLines('reference/partial_batch/seal_controls.py','seal_controls.py',[11,13]);
 compareLines('reference/partial_batch/controls/ram_guard.py','controls/ram_guard.py',[4]);
 const runner=raw('controls/run_pair.py'),oldrunner=raw('reference/runner.original.py'),common=raw('controls/common.py');
 const block=s=>s.slice(s.indexOf("     text=action('strict-build'"),s.indexOf('    except BaseException'));
 check(block(runner)===block(oldrunner),'entire literal four-action/axiom/object-registration block');
 check(common.slice(common.indexOf('def check_inputs('))===raw('reference/common.original.py').slice(raw('reference/common.original.py').indexOf('def check_inputs('))),'entire literal shared check_inputs');
 check(common.includes("sha(W/'controls/config.json')=='"+pin(raw('controls/config.json')).sha256+"'"),'hardcoded exact config hash');
 check(runner.includes('for index in range(2):')&&!runner.includes('for index in range(3):'),'no accepted687 execution');
 check(runner.includes("'-DwarningAsError=true'")&&runner.includes("wall=1200")&&runner.includes("LEAN_NUM_THREADS='1'")&&runner.includes("LEAN_PATH=str(R/'lib')"),'strict warning/resource/single-stage contract');
 check(runner.includes("manifest_path.read_bytes()).hexdigest()==sys.argv[1]")&&runner.includes("for path,wanted in frozen.items():assert sha(path)==wanted"),'manifest argument and repeated frozen-byte guards');
 check(runner.includes("assert not ap.exists() and not (E/'attempts').exists()")&&runner.includes("fcntl.flock(global_lock,fcntl.LOCK_EX)"),'fresh attempt refusal and shared native lane');
 check(runner.includes("assert pin(obj)==receipt['object']")&&runner.includes("for e in providers.values():assert pin(Path(e['local_object']['path']))==e['local_object']"),'same object and provider preservation');
 check(runner.includes("receipt['actions'].append(a);save();assert a['status']=='passed'")&&runner.includes("status='FAILED_PRESERVED'")&&runner.includes("verify_completed();check_inputs(completed)"),'failure preservation and sequential completed evidence');
 check(pin(raw('controls/reference_gate_utility.py')).blob==='deed45c8ca9bcf6ae7815250c20e8e7b1945c673'&&pin(raw('controls/reference_gate_utility.py')).sha256===C.utility.sha256,'unchanged original gate utility');
 const prep=raw('prepare_and_seal.py'),ram=raw('prepare_ram.py'),seal=raw('seal_controls.py');
 check(prep.includes("{6}")&&prep.includes("'prepare_ram.py','preflight.py','seal_controls.py'")&&!prep.includes('run_pair.py'),'pure CPU6 entrypoint has no native runner');
 check(ram.includes('assert not R.exists()')&&ram.includes("R.mkdir(mode=0o700)")&&ram.includes("assert pin(d.read_bytes())==normal(p)")&&ram.includes('shutil.disk_usage'),'fresh exact RAM staging with pin checks');
 check(seal.includes("ready['status']=='PASS_NO_NATIVE'")&&seal.includes("not (W/'controls/manifest.json').exists()")&&seal.includes("not (W/'stage/attempts').exists()"),'seal requires actual successful pure preflight and fresh context');
 check(raw('preflight.py').includes('ast.parse(p.read_text())')&&raw('preflight.py').includes("status='FAILED_PRESERVED_NO_NATIVE'"),'host Python syntax and actual readiness remain an explicit later gate');
 const cpu=J('input/hosted_cpu.json');
 check(C.preparation_cpu===6&&cpu.selected_cpu===7&&cpu.actual_route==='LOCAL_RESTORED_HOST_NOT_GITHUB_ACTIONS','local affinity data not represented as hosted readiness');
 const provenance=J('input/prior_partial_status.json');
 check(provenance.accepted687_replays===0&&provenance.unknown8810==='HOST_LOSS_UNKNOWN'&&provenance.original_fixed3_terminal_exit===1,'partial old context and unknown8810 remain explicit');
 const cc=J('cloud_checks.json');
 check(cc.failed===0,'author cloud static results retained as author evidence only');
 return {schema:'p196.root116.two-normalization-control-review.v1',status:findings.length?'STATIC_REVIEW_FINDINGS':'STATIC_CONTROL_REVIEW_PASS_HOST_PREFLIGHT_PENDING',passed:checks.filter(x=>x.passed).length,failed:findings.length,checks,findings,source_mathematical_reviews_executed:0,python_executions:0,native_actions:0,provider_rebuilds:0,provider_replays:0,host_probes:0,refs_mutated:0,workflow_dispatches:0};
}
