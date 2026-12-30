function review(I) {
 const H=new Function(I.hash_code)(), F=I.files, rows=[];
 const ok=(name,condition,detail)=>rows.push({check:name,passed:!!condition,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==='object')return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x}
 const body=n=>{if(!F[n])throw Error('Missing complete input '+n);return F[n].body};
 const J=n=>JSON.parse(body(n)), pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.blob});
 for(const [n,x] of Object.entries(F))ok('Complete retained text identity: '+n,H.utf8(x.body).length===x.pin.bytes&&H.sha256(x.body)===x.pin.sha256);
 const C=J('selected/controls/config.json'), O=J('original/controls/config.json'),P=J('selected/input/providers.json'),Q=J('original/input/providers.json'),M=J('selected/controls/manifest.json'),OM=J('original/controls/manifest.json'),T=J('selected/transport_map.json'),D=J('selected/adaptation_diff.json');
 const G='P196.Direct196Overflow.BOneFiveNineFifteenReturn',names=['P196.Direct196Overflow.BSixEightSevenSelectedGrowing','P196.Direct196Overflow.BSixEightSevenHighGrowing','P196.Direct196Overflow.BSixEightSevenFifteenHistory'];
 ok('Selected exact v3 manifest pin',F['selected/controls/manifest.json'].pin.git_blob==='391ca76c96bc087e24ea4255797714056156f903'&&F['selected/controls/manifest.json'].pin.sha256==='01da3b1b83fbf250cac2affc9b62b337a840469a46cf7d1b46bc028f76ddd07c');
 ok('Original v2 manifest pin',F['original/controls/manifest.json'].pin.git_blob==='fe76b50eedb971c697200213d9bb19f0296bd86e'&&OM.files.length===179);
 ok('132 existing providers, three fixed targets',Object.keys(P.providers).length===132&&Object.keys(Q.providers).length===131&&eq(Object.keys(P.providers).sort(),[...Object.keys(Q.providers),G].sort())&&eq(C.fixed_order,names)&&eq(C.targets.map(x=>x.module),names));
 for(const[n,p]of Object.entries(Q.providers))ok('Whole inherited provider row literal: '+n,eq(p,P.providers[n]));
 for(const k of ['runtime','limits','allowed_axioms','historical_boundaries'])ok('Unchanged policy: '+k,eq(C[k],O[k]));
 ok('Historical qualification remains original three stages/1210 seconds',C.historical_boundaries.original_historical_gate_count===3&&C.historical_boundaries.historical_wall_seconds===1210&&!C.historical_boundaries.new_fourth_historical_gate_imputed&&!C.historical_boundaries.canonical_adoption_imputed);
 ok('Four action limits unchanged',eq(C.limits,{seconds_per_action:1200,address_space_bytes:8589934592,threads:1}));
 for(const[n,p]of Object.entries(O.retained_acceptances))ok('Original retained acceptance descriptor literal: '+n,eq(p,C.retained_acceptances[n]));
 ok('Only accepted generic added to retained descriptors',eq(Object.keys(C.retained_acceptances).sort(),[...Object.keys(O.retained_acceptances),G].sort()));
 ok('Original full-source peers retained in order',eq(C.source_peers,O.source_peers.slice(1)));
 for(let i=0;i<3;i++){
  const t=C.targets[i],o=O.targets[i+1],s=body('selected/'+t.source_path),old=body('original/'+o.source_path),n=[3,3,4][i];
  ok('Only source pin changed in target descriptor: '+t.short,eq({...t,source:o.source},o));
  ok('Literal full audit/source-plan pins: '+t.short,eq(t.audit,o.audit)&&eq(t.plan,o.plan));
  ok('Exact alpha-only source forward/inverse: '+t.short,old.replace(/\bprefix\b/g,'sourcePrefix')===s&&s.replace(/\bsourcePrefix\b/g,'prefix')===old&&(old.match(/\bprefix\b/g)||[]).length===n&&(old.match(/\bsourcePrefix\b/g)||[]).length===0);
  const sourcePlan=J('selected/'+t.source_plan_path);
  ok('Frozen target original source pin retained: '+t.short,eq(pin(sourcePlan.target.source),pin(o.source)));
  ok('Frozen target original audit pin retained: '+t.short,eq(pin(sourcePlan.target.audit),pin(t.audit)));
  ok('Selected source and audit belong to manifest: '+t.short,[t.source_path,t.audit_path,t.source_plan_path].every(p=>M.files.some(x=>x.relative_path===p&&eq(pin(x),pin(F['selected/'+p].pin)))));
 }
 const runner=body('selected/controls/run_pair.py'),oldrunner=body('original/controls/run_pair.py');
 const block=s=>s.slice(s.indexOf("     text=action('strict-build'"),s.indexOf('    except BaseException'));
 ok('Four-action and acceptance-registration block literal',block(runner)===block(oldrunner));
 const completed=s=>s.slice(s.indexOf('def verify_completed():'),s.indexOf('def run_target(index):'));
 ok('Completed-target gate/evidence verification literal',completed(runner)===completed(oldrunner));
 const common=body('selected/controls/common.py'),oldcommon=body('original/controls/common.py');
 ok('Whole check_inputs body literal',common.slice(common.indexOf('def check_inputs('))===oldcommon.slice(oldcommon.indexOf('def check_inputs(')));
 let expectedRunner=oldrunner.replace('Four reviewed687 targets, exact131 accepted suppliers, four full theorems and four predicates','Three remaining687 targets, exact132 accepted suppliers, three full theorems and three predicates').replace('retained_native_provider_count=6,active_provider_count=131+index','retained_native_provider_count=7,active_provider_count=132+index').replace('for index in range(4):','for index in range(3):').replace('full_theorem_assertions=4,definition_signatures=4,definition_body_assertions=4,axiom_endpoint_count=8,successful_proof_actions=16','full_theorem_assertions=3,definition_signatures=3,definition_body_assertions=3,axiom_endpoint_count=6,successful_proof_actions=12');
 ok('Entire runner has only disclosed documentation/count changes',runner===expectedRunner);
 ok('Generic accepted provider never targeted',!C.fixed_order.includes(G)&&C.accepted_proof_replays===0&&P.providers[G].verification_status==='SCOPED_RESEARCH_ACCEPTANCE');
 ok('Sequential activation and no existing-attempt reuse retained',runner.includes("assert not ap.exists() and not (E/'attempts').exists()")&&runner.includes('assert tuple(completed)==NAMES[:index]')&&runner.includes('verify_completed();check_inputs(completed)')&&runner.includes("fcntl.flock(global_lock,fcntl.LOCK_EX)"));
 const newGraph=J('selected/input/source_graph_plan.json'),oldGraph=J('original/input/source_graph_plan.json');
 ok('Whole 135-node graph unchanged',eq(newGraph.graph,oldGraph.graph)&&eq(newGraph.graph,J('selected/input/dependency_graph.json')));
 ok('Only graph role split changes',eq(newGraph.provider_order,[...oldGraph.provider_order,G])&&eq(newGraph.target_order,oldGraph.target_order.slice(1)));
 let seen=new Set(),roots=new Set(),valid=true;
 for(const n of P.topological_order){const ds=P.providers[n]?.imports;if(seen.has(n)||!ds||!ds.every(d=>seen.has(d)||['Std','Lean'].includes(d)))valid=false;seen.add(n);}
 for(const t of C.targets){if(seen.has(t.module)||!t.imports.every(d=>seen.has(d)||['Std','Lean'].includes(d)))valid=false;seen.add(t.module);}
 ok('Current provider/target order is topological',valid&&seen.size===135);
 const reach=new Set();function visit(n){if(['Std','Lean'].includes(n)){roots.add(n);return;}if(reach.has(n))return;reach.add(n);for(const d of newGraph.graph[n]||[])visit(d);}names.forEach(visit);
 ok('Exact all-node reachability and standard roots',reach.size===135&&eq([...reach].sort(),Object.keys(newGraph.graph).sort())&&eq([...roots].sort(),['Lean','Std']));
 const pe=Object.keys(P.providers).reduce((a,n)=>a+newGraph.graph[n].filter(d=>d.startsWith('P196.')).length,0),te=Object.values(newGraph.graph).reduce((a,ds)=>a+ds.filter(d=>d.startsWith('P196.')).length,0);
 ok('Exact 132/3/135 graph counters',eq(C.closure,newGraph.closure)&&eq(C.closure,{existing_accepted_providers:132,targets:3,nodes:135,project_provider_edges:204,project_total_edges:210})&&pe===204&&te===210);
 ok('Manifest complete three-target totals',M.existing_accepted_providers===132&&M.new_targets===3&&M.graph_nodes===135&&M.full_theorem_assertions===3&&M.definition_signatures===3&&M.definition_body_assertions===3&&M.axiom_endpoint_count===6&&M.new_required_actions===12&&M.accepted_dependency_compilations===0&&M.accepted_dependency_replays===0);
 const index=J('actual/acceptance_index.json'),out=J('actual/generic15915/attempt/outcome.json'),reg=J('actual/batch/accepted.json'),amap=J('actual/remote_map.json'),r=reg[G],ap=P.providers[G],oldTarget=O.targets[0];
 ok('Original one invocation/session and partial exit preserved',index.original_session===51536&&index.invocations===1&&index.original_collected_exit_code===1&&index.status==='PARTIAL_NATIVE_RESULT_PRESERVED');
 ok('Exactly one accepted generic, no batch completion',eq(index.accepted_targets,[G])&&eq(Object.keys(reg),[G])&&index.completion===null&&amap.completion===null&&index.successful_required_actions===4);
 ok('Original four target statuses retained',eq(index.targets.map(x=>x.status),['SCOPED_RESEARCH_ACCEPTANCE','FAILED_PRESERVED','NOT_RUN_NO_ATTEMPT','NOT_RUN_NO_ATTEMPT']));
 ok('Actual original generic all-four result',out.module===G&&out.status==='SCOPED_RESEARCH_ACCEPTANCE'&&out.all_actions===4&&out.full_theorem_assertions===1&&out.definition_signatures===1&&out.axiom_endpoint_count===2);
 for(const k of ['source','audit','object'])ok('Whole accepted identity join: '+k,eq(pin(out[k]),pin(index.targets[0][k]))&&eq(out[k],r[k])&&eq(pin(ap[k]),pin(out[k]))&&eq(pin(C.retained_acceptances[G][k]),pin(out[k])));
 ok('Selected accepted source and raw object pins',out.source.git_blob==='d83a50ccb5999647363575300ba2e90314354fa0'&&out.object.git_blob==='e730f80d98ead016b0e45b3c504b04552dbf6828');
 ok('Full generic endpoints/imports/axioms join',eq(out.imports,oldTarget.imports)&&eq(out.imports,ap.imports)&&eq(out.endpoints,oldTarget.endpoints)&&eq(out.theorem_endpoints,oldTarget.theorem_endpoints)&&eq(out.definition_endpoints,oldTarget.definition_endpoints)&&eq(out.axioms,r.axioms)&&eq(out.axioms,index.targets[0].axioms));
 for(const [k,path]of Object.entries({contract:'controls/config.json',input_closure:'input/providers.json',control_manifest:'controls/manifest.json',runner:'controls/run_pair.py',runtime_readiness:'input/runtime_readiness.json'}))ok('Actual result binds original control: '+k,eq(pin(out[k]),pin(F['original/'+path].pin)));
 ok('Original runtime/historical qualifications literal',eq(out.runtime,O.runtime)&&eq(out.historical_qualifications,O.historical_boundaries)&&!out.accepted_dependency_compilation&&!out.accepted_dependency_replay);
 const gateNames=['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit'],ram=O.ram_stage,attempt=r.outcome.replace(/\/outcome.json$/,'');
 const commands=[[O.runtime_paths.compiler,'-j1','-DwarningAsError=true','-o',out.object.path,ram+'/sources/'+G.replace(/\./g,'/')+'.lean'],[O.runtime_paths.checker,G],[O.runtime_paths.compiler,'-j1','-DwarningAsError=true',attempt+'/ImportedAudit.lean'],[O.runtime_paths.compiler,'-j1','-DwarningAsError=true',attempt+'/selected_audit.lean']];
 ok('Four exact gate names',eq(out.actions.map(x=>x.name),gateNames));
 for(let i=0;i<4;i++){const n=gateNames[i],a=out.actions[i],saved=J('actual/generic15915/attempt/'+n+'.json'),log=body('actual/generic15915/attempt/'+n+'.log');
  ok('Whole actual action record: '+n,eq(a,saved));
  ok('Actual gate pass/resources: '+n,a.status==='passed'&&a.exit_code===0&&!a.wall_timeout&&a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1200&&a.address_space_limit_bytes===8589934592&&a.LEAN_NUM_THREADS==='1');
  ok('Actual gate command/environment: '+n,eq(a.command,commands[i])&&a.cwd===ram+'/sources'&&a.LEAN_PATH===ram+'/lib'&&eq(a.cpu_affinity,[7]));
  ok('Whole actual log hash: '+n,H.sha256(log)===a.log_sha256);
  if(i!==1){for(const ep of oldTarget.endpoints){const theorem=oldTarget.theorem_endpoints.includes(ep);ok('Printed allowed axioms: '+n+' '+ep,theorem?log.includes("'"+ep+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]"):log.includes("'"+ep+"' does not depend on any axioms"));}}
 }
 const expectAuthority={kind:'ORIGINAL_FOUR_GATE_ACCEPTANCE_IN_PARTIAL_BATCH',original_session:51536,outcome:C.accepted_generic.files['generic15915/attempt/outcome.json'],registry:C.accepted_generic.files['batch/accepted.json'],completion:null,manifest:pin(C.prior131_authority.files.manifest),historical_qualifications_unchanged:true,accepted_provider_compilations:0,accepted_provider_replays:0};
 ok('Whole additive provider row',eq(ap,{module:G,imports:oldTarget.imports,source:out.source,audit:out.audit,object:out.object,verification_status:'SCOPED_RESEARCH_ACCEPTANCE',authority:expectAuthority}));
 const joins=J('selected/input/current_pending_parent_acceptance_joins.json'),actual=[],earlier=[],targets=Object.fromEntries(C.targets.map(t=>[t.module,t])),oldTargets=Object.fromEntries(O.targets.map(t=>[t.module,t]));seen=new Set(Object.keys(P.providers));
 for(const t of C.targets){const plan=J('selected/'+t.source_plan_path);for(const[n,row]of Object.entries(plan.providers)){
  if(P.providers[n]){if(row.object){ok('Frozen accepted plan row remains literal: '+t.short+' '+n,eq(row,P.providers[n]));}
  else{const selected=P.providers[n];ok('Previously pending accepted join: '+t.short+' '+n,row.verification_status==='SOURCE_ONLY_UNCOMPILED'&&eq(row.imports,selected.imports)&&eq(pin(row.audit),pin(selected.audit))&&(n===G?row.source.git_blob==='0a944bde0bef3bb96a0cb46d6d15f4622ae7cccb':eq(pin(row.source),pin(selected.source))));actual.push({consumer:t.short,module:n,frozen_provider_record:row,selected_provider_record:selected,source_repair_record:n===G?'60a09206ec4f702d0e85da06c13822c33e0c90ea':null});}}
  else{ok('Earlier target remains unaccepted until its own gates: '+t.short+' '+n,seen.has(n)&&!!targets[n]&&row.object===null&&row.verification_status==='SOURCE_ONLY_UNCOMPILED'&&eq(pin(row.source),pin(oldTargets[n].source))&&eq(pin(row.audit),pin(targets[n].audit))&&eq(row.imports,targets[n].imports));earlier.push({consumer:t.short,module:n,frozen_provider_record:row,selected_source:targets[n].source,alpha_repair_record:'b291b24417a09c397a57387ff6d60c391ff5bfcc',activation:'ONLY_AFTER_EARLIER_TARGET_ALL_FOUR_ACTUAL_GATES'});}
 }seen.add(t.module);}
 ok('All eight actual joins and two earlier-target joins literal',!joins.frozen_plans_modified&&actual.length===8&&earlier.length===2&&eq(actual,joins.actual_parent_joins)&&eq(earlier,joins.earlier_target_joins));
function applyDiff(original,patch){
 const src=original.split('\n'),ls=patch.split('\n'),dst=[];let at=0,i=0;
 while(i<ls.length){const h=/^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@/.exec(ls[i]);if(!h){i++;continue;}
  const start=+h[1]-1;if(start<at)throw Error('Overlapping diff');dst.push(...src.slice(at,start));at=start;i++;
  while(i<ls.length&&!ls[i].startsWith('@@ ')){const line=ls[i++];if(line==='')continue;const op=line[0],v=line.slice(1);
   if(op===' '||op==='-'){if(src[at]!==v)throw Error('Patch context mismatch');at++;if(op===' ')dst.push(v);}
   else if(op==='+')dst.push(v);else if(op==='\\')continue;else throw Error('Unknown patch line');
  }
 }
 dst.push(...src.slice(at));return dst.join('\n');
}
 for(const change of D.changed){const o=F['original/'+change.relative_path],s=F['selected/'+change.relative_path];if(!o||!s)continue;
  let result;try{result=applyDiff(o.body,change.diff);}catch(e){result=String(e);}
  ok('Exact recorded delta reconstructs selected whole body: '+change.relative_path,result===s.body);
 }

 const authority=body('selected/controls/provider_authority.py'),sp=body('selected/controls/source_peer.py');
 ok('Original authority delegated with original C/P/W',authority.includes(".verify_provider_authority(oldC,oldP,O,R,L,K,exact,need,sha,pin)")&&authority.includes("for p in M['files']:exact((O/p['relative_path']).read_bytes(),p)"));
 ok('Original whole-source peer delegation and alpha supplement',sp.includes(".verify_source_peers(oldC,O,exact,need)")&&sp.includes("C['source_peers']==oldC['source_peers'][1:]")&&sp.includes('verify_alpha_peers(C,W,exact,need)'));
 ok('Selected alpha helper literal to disclosed author handoff',F['selected/controls/source_alpha.py'].pin.git_blob==='387694732ec0edbf3daecf014c204279c4991c10'&&H.sha256(body('selected/controls/source_alpha.py'))==='83542e6cf0239d7ec7bad34ace79af028802822eedf266890bebb59cb287d255');
 ok('Exact completed alpha peer is bound',C.alpha_repair.record.git_blob==='b291b24417a09c397a57387ff6d60c391ff5bfcc'&&C.alpha_repair.peer_map.git_blob==='de27213810023a7f88bc6be35af17ddf04c5e8ee');
 for(const [n,x] of Object.entries(F).filter(([n])=>n.startsWith('selected/')&&!['selected/transport_map.json'].includes(n))){const rel=n.slice(9);if(M.files.some(p=>p.relative_path===rel))ok('Read selected input pinned in manifest: '+rel,M.files.some(p=>p.relative_path===rel&&eq(pin(p),pin(x.pin))));}
 ok('Transport and manifest agree on every frozen file',M.files.every(x=>T.files.some(y=>y.relative_path===x.relative_path&&eq(pin(x),pin(y)))));
 ok('Preflight completion is reported, not rerun by this reviewer',T.readiness.passed===11949&&T.readiness.failed===0&&T.readiness.native_actions===0);
 ok('New targets have no claimed native acceptance',T.native_actions===0&&T.status==='COMPLETE_CONTROL_CUSTODY_NATIVE_NOT_INVOKED_AT_SEAL');
 ok('Legacy config label is nonoperative',C.status==='SOURCE_ONLY_EXACT131_FOUR_TARGETS_READY_AFTER_PREFLIGHT'&&!authority.includes("C['status']")&&!common.includes("C['status']"));
 return {schema:'p196.next687.remaining-three.narrow-controller-peer.v1',status:rows.every(x=>x.passed)?'PASS_NARROW_CONTROLLER_REVIEW_NATIVE_NOT_INVOKED':'FINDING',passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,checks:rows,disclosure:I.disclosure,assessments:I.assessments,nonblocking_observations:I.nonblocking_observations,scope:{old_provider_reproofs:0,old_native_replays:0,native_invocations:0,source_changes:0,context_changes:0,binary_objects_acquired:0,old_manifest_bodies_rehashed_by_this_reviewer:false,whole_old_provider_rows_compared:true,new_acceptance_records_and_logs_read:true},selected_manifest:F['selected/controls/manifest.json'].pin,selected_transport:F['selected/transport_map.json'].pin};
}
return review(I);
