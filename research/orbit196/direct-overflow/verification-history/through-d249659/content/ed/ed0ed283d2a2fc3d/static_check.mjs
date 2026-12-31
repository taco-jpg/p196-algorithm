export function review(B,pin) {
 const checks=[];
 const ok=(name,value,detail=null)=>{checks.push({name,ok:!!value,...(detail===null?{}:{detail})});};
 const sorted=x=>Array.isArray(x)?x.map(sorted):(x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x);
 const eq=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
 const J=k=>JSON.parse(B[k]);
 const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.blob});
 const exact=(s,p)=>eq(norm(pin(s)),norm(p));
 const I=J('integration'),C=I.config_fields,P=J('plan'),oldP=J('original132_providers'),U=J('qualified143');
 const A=J('original_acceptance'),N=J('original_input'),D=J('original_restoration'),V=J('original_result'),T=J('actual_restoration');
 const Q=J('qualification_map'),QR=J('qualification_report');
 const target='P196.Direct196Overflow.BThreeFourTenSaturated', m='P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming',foundation='P196.Foundations.LychrelDigitSums';
 const extras=['P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal','P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage','P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond',m,'P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn'];
 const rows=P.providers;
 ok('helper exact integration pin',exact(B.helper,I.helper));
 ok('frozen selected plan exact pin',exact(B.plan,C.selected129_plan));
 ok('original132 inventory exact pin',exact(B.original132_providers,C.inherited132.files.providers));
 ok('fixed selected129 plan identity',C.selected129_plan.git_blob==='eb23508c8fe7476b186c954bba25dacaf346214d');
 ok('helper exported interface',B.helper.includes('def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):'));
 for(const name of ['norm','historical_modules','inherited_context'])ok('literal v4 block '+name,B.helper.includes(B['block_'+name]));
 ok('isolated historical imports preserved',B.helper.includes("saved={n:sys.modules.get(n) for n in names};oldpath=list(sys.path)")&&B.helper.includes('finally:\n  sys.path[:]=oldpath'));
 ok('no subprocess or shell execution in helper',!/\b(subprocess|os\.system|Popen|check_call|check_output)\b/.test(B.helper));
 ok('owned metadata reader excludes object extension',B.helper.includes("rel.suffix!='.olean'"));
 ok('new current four gates retain1200s/8GiB/one thread',B.helper.includes('dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1)'));
 const desc=C.m203_authority.files;
 ok('exact owned17 metadata requirements',Object.keys(desc).length===17&&C.m203_authority.root==='input/m203_original');
 for(const [k,d]of Object.entries(desc)){
  ok('whole input pin '+k,typeof B[k]==='string'&&exact(B[k],d));
  ok('safe relative metadata path '+k,!d.relative_path.startsWith('/')&&!d.relative_path.split('/').includes('..')&&!d.relative_path.endsWith('.olean'));
 }
 ok('Root original qualification status',Q.status===QR.status&&Q.status==='EXISTING_ORIGINAL_RECEIPTS_QUALIFIED');
 ok('Root actual34 check record',Q.checks===34&&Q.failures===0&&QR.passed===34&&QR.failed===0&&QR.checks.length===34&&QR.checks.every(x=>x.ok));
 ok('Root original3/full6 qualification',Q.original_stages===QR.original_stage_count&&Q.original_stages===3&&Q.original_full_public_types===QR.original_full_public_types&&Q.original_full_public_types===6);
 ok('Root original qualification no proof actions',Q.new_native_actions===0&&Q.accepted_rebuilds===0&&Q.accepted_replays===0&&QR.new_proof_actions===0);
 ok('qualified143 metadata count',U.accepted_provider_count===143&&U.pending_provider_count===0&&U.node_count===143&&Object.keys(U.providers).length===143);
 ok('qualified143 references',Q.union143===desc.qualified143.git_blob&&Q.acceptance===desc.original_acceptance.git_blob);
 for(const k of ['qualified143','qualification_report']){
  const hit=Q.files.filter(x=>x.git_blob===desc[k].git_blob);
  ok('qualification payload identity '+k,hit.length===1&&eq(norm(hit[0]),norm(desc[k])));
 }
 ok('selected129 remains source-only/uncompiled',P.status==='SOURCE_ONLY_UNCOMPILED'&&P.accepted_provider_count===129&&P.pending_provider_count===0&&P.node_count===130&&Object.keys(rows).length===129);
 const shared=Object.keys(rows).filter(n=>oldP.providers[n]),added=Object.keys(rows).filter(n=>!oldP.providers[n]);
 ok('old124 plus exact5 additions',shared.length===124&&eq(added.sort(),extras.slice().sort())&&Object.keys(oldP.providers).length===132);
 for(const n of Object.keys(rows))ok('whole qualified143 selected row '+n,eq(rows[n],U.providers[n]));
 for(const n of shared)ok('whole inherited132 row '+n,eq(rows[n],oldP.providers[n]));
 const graph={...Object.fromEntries(Object.entries(rows).map(([n,p])=>[n,p.imports])),[target]:P.target.imports};
 ok('whole130 graph',eq(graph,P.graph)&&Object.keys(graph).length===130);
 const order=P.topological_order,pos=Object.fromEntries(order.map((n,i)=>[n,i]));
 ok('complete130 topological list',order.length===130&&new Set(order).size===130&&eq(order.slice().sort(),Object.keys(graph).sort()));
 const reached=new Set(),standard=new Set();let pe=0,te=0;
 for(const[n,ds]of Object.entries(graph))for(const d of ds)if(d.startsWith('P196.')){
  te++;if(n!==target)pe++;
  ok('earlier project import '+n+' -> '+d,d in graph&&pos[d]<pos[n]);
 }else standard.add(d);
 const visit=n=>{if(reached.has(n))return;reached.add(n);for(const d of graph[n])if(d.startsWith('P196.'))visit(d);};
 visit(target);
 ok('minimal entire129 closure',reached.size===130);
 ok('only standard Lean/Std roots',eq([...standard].sort(),['Lean','Std'])&&eq(P.standard_runtime_roots,['Lean','Std']));
 ok('197 provider/200 total edges',pe===197&&te===200);
 ok('exact full5 target and no definitions',P.target.module===target&&P.target.full_theorem_count===5&&P.target.definition_count===0&&P.target.theorem_endpoints.length===5&&P.target.definition_endpoints.length===0);
 ok('current target source pin',P.target.source.git_blob==='a2c2e667cbc7f03915fe482694ceb6036cebd7ac');
 ok('current target audit pin',P.target.audit.git_blob==='89d723ed818acb749f5918f31e11b6935b0881ea');
 ok('whole original defining acceptance',A.status==='COMPILE_REPLAY_AUDIT_PASS'&&V.status===A.status&&V.accepted===true&&A.module===m&&V.module===m&&N.module===m);
 ok('original full6 signatures and receipts',A.full_imported_types_literal===true&&A.endpoints.length===6&&A.source_axiom_receipts===6&&A.imported_axiom_receipts===6);
 ok('original allowed axiom set',eq(A.allowed_axioms,['propext','Classical.choice','Quot.sound']));
 ok('M203 original300-second CPU/wall and8GiB/CPU0',eq(N.limits,{address_space_bytes:8589934592,cpu_seconds:300,wall_seconds_per_stage:300})&&N.cpu===0);
 ok('original historical runtime manifest retained',N.original_runtime_manifest_sha256==='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9');
 ok('original action no supplier rebuild/replay',N.accepted_proof_rebuilds===0&&N.accepted_proof_replays===0&&A.accepted_provider_rebuilds===0&&A.accepted_provider_replays===0&&V.accepted_proof_rebuilds===0&&V.accepted_proof_replays===0);
 for(const k of ['source','object'])ok('defining selected '+k,eq(norm(rows[m][k]),norm(A[k]))&&eq(norm(A[k]),norm(V[k])));
 for(const k of ['source','audit'])ok('defining whole '+k+' input',exact(B['original_'+k],A[k])&&eq(norm(N.inputs[k]),norm(A[k]))&&eq(norm(A[k]),norm(V[k])));
 const im=[...B.original_source.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 ok('exact original M202 import',eq(im,rows[m].imports)&&eq(im,['P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn']));
 const ma=rows[m].authority;
 ok('defining authority kind original3/full6',ma.kind==='EXISTING_ORIGINAL_THREE_STAGE_FULL6_ACCEPTANCE'&&eq(ma.original_stages,['compile','replay','audit'])&&ma.full_public_types===6);
 ok('defining authority exact original references',ma.acceptance_git_blob===desc.original_acceptance.git_blob&&ma.result_git_blob===desc.original_result.git_blob&&ma.no_new_proof_actions===true);
 ok('exact only three original stage records',eq(A.stages.map(x=>x.kind),['compile','replay','audit'])&&eq(V.stages,A.stages));
 for(const[i,k]of ['compile','replay','audit'].entries()){
  const s=J(k+'_record');
  ok('whole original stage '+k,eq(s,A.stages[i])&&eq(s,V.stages[i]));
  ok('stage successful unchanged suppliers '+k,s.module===m&&s.status==='PASS'&&s.returncode===0&&!s.timed_out&&s.providers_unchanged===true);
  ok('stage same frozen source/audit '+k,eq(s.source_before,s.source_after)&&['source','audit'].every(x=>eq(norm(s.source_before[x]),norm(A[x]))));
  ok('stage original object '+k,eq(norm(s.object_after),norm(rows[m].object))&&(k==='compile'?s.object_before===null:eq(s.object_before,s.object_after)));
  ok('stage exact complete stdout/stderr '+k,exact(B[k+'_stdout'],s.stdout)&&exact(B.empty_stderr,s.stderr)&&B.empty_stderr==='');
  ok('stage original CPU0/8GiB '+k,s.single_cpu===0&&s.address_space_limit_bytes===8589934592);
  ok('stage original one worker '+k,['LEAN_NUM_THREADS','KERNEL_REPLAY_JOBS','KERNEL_REPLAY_BATCH_SIZE'].every(x=>s.environment[x]==='1'));
  ok('stage original context '+k,s.environment.LEAN_PATH===s.cwd&&s.cwd==='/tmp/p196-m203-659/run3/context');
  ok('stage original permitted axiom result '+k,s.only_permitted_axioms===true);
  if(k==='replay'){
   ok('same-object original replay command',eq(s.command.slice(-2),['-v',m])&&s.command[0].includes('lean4checker-e11f65c651edd58d68ba260015d2bfde5102cd7f')&&eq(s.observed_axioms,{}));
  }else{
   ok('original strict flags '+k,['-j1','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true'].every(x=>s.command.includes(x)));
   const mod=m.replaceAll('.','/');
   ok('original compile or full audit target '+k,k==='compile'?eq(s.command.slice(-3),['-o',mod+'.olean',mod+'.lean']):s.command.at(-1)==='AuditThreeFourUniformIncoming.lean');
   ok('whole6 observed original axiom receipts '+k,eq(s.observed_axioms,V.observed_axioms[k])&&eq(Object.keys(s.observed_axioms).sort(),A.endpoints.slice().sort())&&Object.values(s.observed_axioms).flat().every(x=>A.allowed_axioms.includes(x)));
   for(const ep of A.endpoints)ok('original log endpoint '+k+' '+ep,B[k+'_stdout'].includes(ep));
  }
 }
 ok('whole original restoration equals input authority',eq(N.providers,D)&&D.accepted_proof_rebuilds===0&&D.accepted_proof_replays===0);
 const original=Object.fromEntries(D.providers.map(p=>[p.module,p]));
 ok('exact four extra imports plus shared foundation',Object.keys(original).length===5&&eq(Object.keys(original).sort(),extras.filter(n=>n!==m).concat(foundation).sort()));
 for(const[n,r]of Object.entries(original)){
  const s=rows[n];
  ok('literal original imported source/imports '+n,eq(r.imports,s.imports)&&eq(norm(r.source),norm(s.source)));
  for(const[k,x]of [['source','.lean'],['object','.olean']]){
   const hits=D.received.filter(v=>v.path.endsWith('/'+n.replaceAll('.','/')+x));
   ok('exact original received '+k+' '+n,hits.length===1&&eq(norm(hits[0]),norm(s[k])));
  }
  if(n===foundation)ok('foundation null Git pin honestly retained',r.object.git_blob===null&&r.object.bytes===s.object.bytes&&r.object.sha256===s.object.sha256);
  else{
   ok('whole four imported authority row '+n,eq(r,s.original_row)&&eq(norm(r.object),norm(s.object))&&r.acceptance_kind===s.acceptance_kind);
   ok('unchanged imported qualification '+n,s.authority.kind==='ORIGINAL_ACCEPTED_PROVIDER_IN_M203_EXECUTION'&&s.authority.input_git_blob===desc.original_input.git_blob&&s.authority.restoration_git_blob===desc.original_restoration.git_blob&&s.authority.original_acceptance_kind===r.acceptance_kind);
  }
 }
 ok('actual restored5 original pairs',T.status==='RESTORED_EXACT_FIVE_ORIGINAL_ACCEPTED_PAIRS'&&T.sources===5&&T.objects===5&&T.rows.length===5&&eq(T.rows.map(r=>r.module).sort(),extras.slice().sort()));
 ok('restoration not new acceptance or replay',T.native_actions===0&&T.accepted_provider_builds===0&&T.accepted_provider_replays===0&&T.original_qualifications_preserved===true&&T.routes_are_aliases_not_new_acceptances===true);
 for(const r of T.rows){
  const s=rows[r.module];
  ok('restored whole original selected projection '+r.module,eq(r.original_row,Object.fromEntries(['module','source','object','authority'].map(k=>[k,s[k]]))));
  for(const k of ['source','object'])ok('restored exact '+k+' '+r.module,eq(norm(r[k]),norm(s[k])));
 }
 for(const k of ['original_acceptance','original_input','original_restoration'])ok('restoration binds original '+k,eq(norm(T.authority[k]),norm(desc[k])));
 ok('two retained scoped descriptors only',eq(Object.keys(C.retained_acceptances).sort(),['P196.Direct196Overflow.BTenEighteenZeroNineReturn','P196.Direct196Overflow.BThreeFourNineReturn']));
 ok('349 labeled post-host-loss reproduction retained',C.retained_acceptances['P196.Direct196Overflow.BThreeFourNineReturn'].qualification==='BYTE_IDENTICAL_POST_HOST_LOSS_FOUR_GATE_REPRODUCTION_NOT_A_NEW_ORIGINAL');
 ok('Ten original scoped acceptance retained',C.retained_acceptances['P196.Direct196Overflow.BTenEighteenZeroNineReturn'].qualification==='ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE');
 const hb=C.historical_boundaries;
 ok('complete84+38+5+2 decomposition',hb.original84===84&&hb.active_original84===84&&hb.additional_historical===43&&hb.non_m203_additional_historical===38&&hb.m203_extension_count===5&&hb.inherited_scoped_native_providers===2);
 ok('no historical fourth-gate or canonical upgrade',hb.original_historical_gate_count===3&&hb.new_fourth_historical_gate_imputed===false&&hb.canonical_adoption_imputed===false);
 ok('original300 and1210 qualifications separated',eq(hb.m203_target_original_limits,N.limits)&&hb.m203_target_original_stage_count===3&&hb.m203_target_original_full_types===6&&hb.historical_wall_seconds===1210&&hb.historical_wall_seconds_scope==='38_NON_M203_INHERITED_HISTORICAL_ONLY');
 ok('original owned reference no proof replays',C.accepted_proof_replays===0&&C.provider_authority.accepted_dependency_rebuilds===0&&C.provider_authority.accepted_dependency_replays===0);
 return {schema:'p196.B3410.authority-helper.static-metadata-checks.v1',status:checks.every(x=>x.ok)?'PASS_STATIC_METADATA_ONLY':'FAIL_STATIC_METADATA',checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,provider_helper_invocations:0,original_verifier_invocations:0,new_native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,object_reads:0};
}
