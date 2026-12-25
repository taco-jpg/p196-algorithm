
function reviewRankOperations(R,A,rootReview,sha,bytes,D,DA) {
 const checks=[];function ck(name,ok,detail=null){checks.push({name,pass:!!ok,...(detail===null?{}:{detail})});}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),j=k=>JSON.parse(R[k].text),t=k=>R[k].text;
 const manifests={compile:j('compile/preparation_manifest.json'),hosted:j('hosted/source_manifest.json')};
 const parentInv=j('hosted/history/parent_source_inventory.json');
 ck('root.inventory.raw.sha',sha(rootReview.text)==='a6d05cdb8ae5880bdd23c2cf4e34bd00be902143d14596f6557c580ce03665c1');
 ck('root.inventory.status',rootReview.data.status==='PASS_PROFILE_REACH_DEPTH_FIRST_COMPILE_INVENTORY_SUBREVIEW');
 for(const [g,rows] of Object.entries(A)) {
  const m=manifests[g],mf=g==='compile'?'preparation_manifest.json':'source_manifest.json';
  ck(g+'.remote.count',rows.length===(g==='compile'?47:71));
  ck(g+'.remote.unique',new Set(rows.map(r=>r.path)).size===rows.length);
  ck(g+'.manifest.complete',eq(rows.filter(r=>r.path!==mf).map(r=>r.path).sort(),m.files.map(r=>r.path).sort()));
  ck(g+'.manifest.count',m.files.length===m.files_excluding_manifest);
  ck(g+'.manifest.bytes',m.files.reduce((n,r)=>n+r.bytes,0)===m.bytes_excluding_manifest);
  for(const f of m.files){const r=rows.find(r=>r.path===f.path);ck(g+'.size.'+f.path,r&&r.bytes===f.bytes);}
 }
 for(const [key,r] of Object.entries(R)){
  const f=manifests[r.group].files.find(f=>f.path===r.path),rr=A[r.group].find(x=>x.path===r.path);
  ck('raw.'+key,rr&&rr.sha===r.sha&&rr.bytes===bytes(r.text).length&&sha(r.text)===r.sha256&&(!f||f.sha256===sha(r.text)));
 }
 ck('parent.inventory.commit',parentInv.commit==='7d2fa2c064c4f7082c0c0a1454931c265c4205dc');
 ck('parent.inventory.complete',parentInv.files.length===47);
 for(const f of parentInv.files){
  const rr=A.compile.find(r=>r.path===f.path),mf=manifests.compile.files.find(r=>r.path===f.path);
  ck('parent.row.'+f.path,rr&&rr.sha===f.git_blob&&rr.bytes===f.bytes&&(mf?mf.sha256===f.sha256:R['compile/preparation_manifest.json'].sha256===f.sha256));
 }
 const inverseReports=[],items=[
 ['compile','compile/derivation.json','compile/history/route_first_compile_parent/harness/compile_new_module.py','compile/harness/compile_new_module.py',4],
 ['controller','hosted/derivations/controller.json','hosted/history/route_hosted_parent/run_first_compile.py','hosted/run_first_compile.py',16],
 ['restorer','hosted/derivations/restorer.json','hosted/history/route_hosted_parent/restore_inputs.py','hosted/restore_inputs.py',3],
 ['installer','hosted/derivations/installer.json','hosted/history/route_hosted_parent/install_new_source.py','hosted/install_new_source.py',7],
 ['workflow','hosted/derivations/workflow.json','hosted/history/route_hosted_parent/workflow.yml.draft','hosted/workflow.yml.draft',6]];
 function positions(s,q){const p=[];let i=0;while((i=s.indexOf(q,i))>=0){p.push(i);i+=q.length;}return p;}
 for(const [name,dk,bk,ak,n] of items) {
  const d=j(dk),before=t(bk),after=t(ak);let s=before;
  ck(name+'.edits',d.edits.length===n);
  for(let z=0;z<d.edits.length;z++){
   const e=d.edits[z];ck(name+'.'+z+'.before',sha(s)===e.before_sha256&&bytes(s).length===e.before_bytes);
   const ps=positions(s,e.old);ck(name+'.'+z+'.positions',eq(ps,e.positions)&&ps.length===e.count);
   s=s.split(e.old).join(e.new);ck(name+'.'+z+'.after',sha(s)===e.after_sha256&&bytes(s).length===e.after_bytes&&eq(positions(s,e.new),e.result_positions));
  }
  const forward=s===after;ck(name+'.forward',forward);
  for(let z=d.edits.length-1;z>=0;z--){
   const e=d.edits[z];for(const pos of [...e.result_positions].reverse()){
    ck(name+'.'+z+'.reverse.span.'+pos,s.slice(pos,pos+e.new.length)===e.new);s=s.slice(0,pos)+e.old+s.slice(pos+e.new.length);
   }ck(name+'.'+z+'.reverse.hash',sha(s)===e.before_sha256);
  }ck(name+'.inverse',s===before);
  inverseReports.push({name,edits:n,parent_sha256:sha(before),result_sha256:sha(after),forward_exact:forward,inverse_exact:s===before});
 }
 const req=j('hosted/requirements.json'),priorReq=j('hosted/history/route_hosted_parent/requirements.json');
 for(const k of ['destinations','contents','artifacts','runtime'])ck('requirements.exact.'+k,eq(req[k],priorReq[k]));
 const reqChanged=[...new Set([...Object.keys(req),...Object.keys(priorReq)])].filter(k=>!eq(req[k],priorReq[k])).sort();
 ck('requirements.only.metadata',eq(reqChanged,['schema','status','compile_preparation_commit','execution_inputs_sha256','local_installation_state'].sort()),reqChanged);
 ck('requirements.local_target_remains_false',req.local_target_compiler_dispatched===false&&priorReq.local_target_compiler_dispatched===false);
 const inputs=j('compile/harness/execution_inputs.json'),oldInputs=j('compile/history/route_first_compile_parent/harness/execution_inputs.json');
 ck('inputs.819.unchanged',inputs.protected_files.length===819&&eq(inputs.protected_files,oldInputs.protected_files));
 const inv=j('compile/harness/import_inventory.json'),oldInv=j('compile/history/route_first_compile_parent/harness/import_inventory.json');
 ck('inventory.79.unchanged',inv.modules.length===79&&eq(inv.modules,oldInv.modules));
 const graph=Object.fromEntries(inv.modules.map(x=>[x.module,x.direct_p196_imports]));let seen=new Set(),active=new Set();
 function walk(v){ck('closure.exists.'+v,Object.hasOwn(graph,v));if(!Object.hasOwn(graph,v)||seen.has(v))return;ck('closure.acyclic.'+v,!active.has(v));if(active.has(v))return;active.add(v);for(const q of graph[v])walk(q);active.delete(v);seen.add(v);}
 for(const x of inv.direct_imports)walk(x);ck('closure.exact79',seen.size===79&&inv.direct_imports.length===1&&inv.direct_imports[0]==='P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcLeastWitness');
 const inputMap=Object.fromEntries(inputs.protected_files.map(x=>[x.path,x.sha256]));
 ck('requirements.destinations.match.input',req.destinations.length===819&&req.destinations.every(x=>inputMap[x.path]===x.sha256));
 ck('requirements.unique542',Object.keys(req.contents).length===542&&req.distinct_payloads===542);
 const plan=j('hosted/plan.json'),compilePlan=j('compile/first_compile_plan.json'),dispatch=j('hosted/dispatch.unbound.json'),unbound=j('hosted/compile_operations_review.unbound.json');
 const bindings={'source_sha256':'compile/ProfileRankSoundness.lean.txt','harness_sha256':'compile/harness/compile_new_module.py','execution_inputs_sha256':'compile/harness/execution_inputs.json','inventory_sha256':'compile/harness/import_inventory.json','endpoint_plan_sha256':'compile/harness/endpoint_plan.json','original_compile_plan_sha256':'compile/first_compile_plan.json','source_api_review_sha256':'compile/independent_source_review.json','requirements_sha256':'hosted/requirements.json','restorer_sha256':'hosted/restore_inputs.py','installer_sha256':'hosted/install_new_source.py','workflow_sha256':'hosted/workflow.yml.draft','artifact_downloader_sha256':'hosted/helpers/download_bootstrap_artifacts.py','runtime_restorer_sha256':'hosted/helpers/restore_runtime_portable.py','parent_source_inventory_sha256':'hosted/history/parent_source_inventory.json','scope_authorization_sha256':'hosted/history/hosted_scope_authorization.json','prior_source_observation_sha256':'hosted/history/prior_source_observation.json','installer_derivation_sha256':'hosted/derivations/installer.json','actual_count_derivation_sha256':'compile/actual_count_derivation.json'};
 for(const [k,p]of Object.entries(bindings))ck('plan.binding.'+k,plan[k]===sha(t(p)));
 ck('depth.review.inventory.same',eq(inputs.protected_files,JSON.parse(D['compile/harness/execution_inputs.json'].text).protected_files)&&eq(inv.modules,JSON.parse(D['compile/harness/import_inventory.json'].text).modules));
 for(const key of ['destinations','contents','artifacts','runtime'])ck('depth.review.requirements.same.'+key,eq(req[key],JSON.parse(D['hosted/requirements.json'].text)[key]));
 for(const k of ['first_compile_run_id','first_compile_job_id','first_compile_source_commit','first_compile_artifact_id','actual_compile_receipt','actual_object'])ck('future.null.'+k,plan[k]===null&&dispatch[k]===null&&compilePlan[k]===null);
 ck('independent.reviews.null',plan.compile_operations_review_sha256===null&&plan.independent_hosted_review_sha256===null&&dispatch.independent_review_sha256===null&&unbound.actual_review_sha256===null&&unbound.execution_permitted===false);
 ck('no.active.dispatch',!A.hosted.some(x=>x.path==='dispatch.json'));
 ck('first.compile.scope',plan.module_count===1&&plan.endpoint_count===3&&plan.accepted_dependencies===79&&plan.target_closure===80&&plan.protected_paths===819&&plan.prospective_compile_protection_entries===820);
 ck('caps',plan.first_timeout_seconds===60&&plan.per_attempt_maximum_seconds===1200&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144);
 ck('unaccepted.result.null',plan.full_kernel_acceptance===false&&plan.success_status==='COMPILED_ONLY_OFFICIAL_PENDING');
 const installer=t('hosted/install_new_source.py'),coordinator=t('hosted/run_first_compile.py');
 ck('installer.null.before.read',installer.indexOf('REVIEW_SHA = None')>=0&&installer.indexOf("raise RuntimeError('Independent rank-soundness compile operations review is unbound')")<installer.indexOf('review_raw=review_path.read_bytes()'));
 ck('coordinator.null.before.context',coordinator.indexOf("operations_pin = plan['compile_operations_review_sha256']")>=0&&coordinator.indexOf("'Independent rank-soundness compile operations review is unbound'")<coordinator.indexOf('workspace, parent_inventory, provenance = context(package, plan, evidence)'));

 const oldManifest={compile:JSON.parse(D['compile/preparation_manifest.json'].text),hosted:JSON.parse(D['hosted/source_manifest.json'].text)};
 const rawByBlob=new Map([...Object.values(D),...Object.values(R)].map(x=>[x.sha,x]));
 for(const [g,rows] of Object.entries(A))for(const row of rows){
  const m=manifests[g].files.find(x=>x.path===row.path);if(!m)continue;
  const raw=rawByBlob.get(row.sha);let supported=raw&&sha(raw.text)===m.sha256&&bytes(raw.text).length===m.bytes;
  if(!supported)for(const [dg,dr]of Object.entries(DA)){for(const prior of dr){if(prior.sha!==row.sha)continue;const mf=oldManifest[dg].files.find(x=>x.path===prior.path);if(mf&&mf.sha256===m.sha256&&mf.bytes===m.bytes)supported=true;}}
  ck('all.raw.or.accepted.blob.'+g+'/'+row.path,supported);
 }
 const endpoint=j('compile/harness/endpoint_plan.json'),math=j('compile/independent_source_review.json');
 ck('math.exact.source',math.status==='PASS_PROFILE_RANK_SOUNDNESS_SOURCE_API'&&sha(t('compile/ProfileRankSoundness.lean.txt'))==='273cd6adcdad1ceb9dbf75d4834998d6422757011621a0e611b613490a6cb059');
 ck('endpoint.exact3',endpoint.endpoint_count===3&&endpoint.endpoints.length===3&&eq(plan.endpoints,endpoint.endpoints.map(x=>endpoint.namespace+'.'+x)));
 const printed=t('compile/ProfileRankSoundness.lean.txt').split('\n').filter(x=>x.startsWith('#print axioms ')).map(x=>x.slice('#print axioms '.length).trim());
 ck('endpoint.prints',eq(printed,endpoint.endpoints)&&t('compile/ProfileRankSoundness.lean.txt').includes('\nnamespace '+endpoint.namespace+'\n')&&t('compile/ProfileRankSoundness.lean.txt').trim().endsWith('end '+endpoint.namespace)&&eq(printed.map(x=>endpoint.namespace+'.'+x),plan.endpoints));
 ck('math.review.frozen',sha(t('compile/independent_source_review.json'))==='f1c346135668c110b7ef38e45ba9a14ec753fe304201a66a6a91f9f5d35b0d4d');
 ck('compiler.command',eq(plan.compiler_command,compilePlan.proposed_argv)&&plan.compiler_command[7]==='60'&&plan.compiler_command[9]==='262144');
 ck('helper.single.call',coordinator.split("child(plan['compiler_command'], STATE / 'compile_helper.log'").length-1===1);
 ck('no.checker.call',!coordinator.includes("subprocess.run([str(CHECKER)")&&!coordinator.includes("child([str(CHECKER)"));
 ck('workflow.read.only',t('hosted/workflow.yml.draft').includes('  contents: read\n  actions: read')&&!t('hosted/workflow.yml.draft').includes('contents: write'));
 ck('workflow.always.retention',t('hosted/workflow.yml.draft').includes('if: always()')&&t('hosted/workflow.yml.draft').includes('/tmp/p196_profile_rank_soundness_compile_staging'));
 return {schema:'p196-rank-independent-operations-metadata-review-v1',status:checks.every(c=>c.pass)?'PASS':'FAIL',checks:checks.length,failures:checks.filter(c=>!c.pass),inverse_reports:inverseReports,raw_texts:Object.keys(R).length,remote_compile_identities:A.compile.length,remote_hosted_identities:A.hosted.length,source_or_target_execution:false,root_inventory_subreview:{git_blob:rootReview.git_blob,sha256:rootReview.sha256,checks:rootReview.data.checks},records:checks};
}
