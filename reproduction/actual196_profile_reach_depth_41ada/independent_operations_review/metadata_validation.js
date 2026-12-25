
function utf8Bytes(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function metadataSha256(s){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const m=utf8Bytes(s),bits=m.length*8;m.push(128);while(m.length%64!==56)m.push(0);const hi=Math.floor(bits/4294967296),lo=bits>>>0;for(let i=3;i>=0;i--)m.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)m.push((lo>>>(8*i))&255);const ro=(x,n)=>(x>>>n)|(x<<(32-n));for(let o=0;o<m.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=((m[o+i*4]<<24)|(m[o+i*4+1]<<16)|(m[o+i*4+2]<<8)|m[o+i*4+3])>>>0;for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2],s0=ro(a,7)^ro(a,18)^(a>>>3),s1=ro(b,17)^ro(b,19)^(b>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,z]=h;for(let i=0;i<64;i++){const s1=ro(e,6)^ro(e,11)^ro(e,25),ch=(e&f)^(~e&g),t1=(z+s1+ch+k[i]+w[i])>>>0,s0=ro(a,2)^ro(a,13)^ro(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;z=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}const q=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+q[i])>>>0;}return h.map(x=>x.toString(16).padStart(8,"0")).join("");}


function reviewDepthOperations(R,A,rootReview,sha,bytes) {
 const checks=[];function ck(name,ok,detail=null){checks.push({name,pass:!!ok,...(detail===null?{}:{detail})});}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),j=k=>JSON.parse(R[k].text),t=k=>R[k].text;
 const manifests={compile:j('compile/preparation_manifest.json'),hosted:j('hosted/source_manifest.json')};
 const parentInv=j('hosted/history/parent_source_inventory.json');
 ck('root.inventory.raw.sha',sha(rootReview.text)==='a6d05cdb8ae5880bdd23c2cf4e34bd00be902143d14596f6557c580ce03665c1');
 ck('root.inventory.status',rootReview.data.status==='PASS_PROFILE_REACH_DEPTH_FIRST_COMPILE_INVENTORY_SUBREVIEW');
 for(const [g,rows] of Object.entries(A)) {
  const m=manifests[g],mf=g==='compile'?'preparation_manifest.json':'source_manifest.json';
  ck(g+'.remote.count',rows.length===(g==='compile'?77:68));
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
 ck('parent.inventory.commit',parentInv.commit==='bae340a7d7c4e8e19c73edfa99aca6afcbefd89c');
 ck('parent.inventory.complete',parentInv.files.length===77);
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
 const bindings={'source_sha256':'compile/ProfileReachDepth.lean.txt','harness_sha256':'compile/harness/compile_new_module.py','execution_inputs_sha256':'compile/harness/execution_inputs.json','inventory_sha256':'compile/harness/import_inventory.json','endpoint_plan_sha256':'compile/harness/endpoint_plan.json','original_compile_plan_sha256':'compile/first_compile_plan.json','source_api_review_sha256':'compile/independent_source_review.json','requirements_sha256':'hosted/requirements.json','restorer_sha256':'hosted/restore_inputs.py','installer_sha256':'hosted/install_new_source.py','workflow_sha256':'hosted/workflow.yml.draft','artifact_downloader_sha256':'hosted/helpers/download_bootstrap_artifacts.py','runtime_restorer_sha256':'hosted/helpers/restore_runtime_portable.py','parent_source_inventory_sha256':'hosted/history/parent_source_inventory.json','scope_authorization_sha256':'hosted/history/hosted_scope_authorization.json','prior_source_observation_sha256':'hosted/history/prior_source_observation.json','installer_derivation_sha256':'hosted/derivations/installer.json','actual_count_derivation_sha256':'compile/actual_count_derivation.json'};
 for(const [k,p]of Object.entries(bindings))ck('plan.binding.'+k,plan[k]===sha(t(p)));
 for(const [k,p]of Object.entries(rootReview.data.pins)){const key=k.startsWith('hosted/')?k:'compile/'+k;ck('root.review.pin.'+k,p===sha(t(key)));}
 for(const k of ['first_compile_run_id','first_compile_job_id','first_compile_source_commit','first_compile_artifact_id','actual_compile_receipt','actual_object'])ck('future.null.'+k,plan[k]===null&&dispatch[k]===null&&compilePlan[k]===null);
 ck('independent.reviews.null',plan.compile_operations_review_sha256===null&&plan.independent_hosted_review_sha256===null&&dispatch.independent_review_sha256===null&&unbound.actual_review_sha256===null&&unbound.execution_permitted===false);
 ck('no.active.dispatch',!A.hosted.some(x=>x.path==='dispatch.json'));
 ck('first.compile.scope',plan.module_count===1&&plan.endpoint_count===8&&plan.accepted_dependencies===79&&plan.target_closure===80&&plan.protected_paths===819&&plan.prospective_compile_protection_entries===820);
 ck('caps',plan.first_timeout_seconds===60&&plan.per_attempt_maximum_seconds===1200&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144);
 ck('unaccepted.result.null',plan.full_kernel_acceptance===false&&plan.success_status==='COMPILED_ONLY_OFFICIAL_PENDING');
 const installer=t('hosted/install_new_source.py'),coordinator=t('hosted/run_first_compile.py');
 ck('installer.null.before.read',installer.indexOf('REVIEW_SHA = None')>=0&&installer.indexOf("raise RuntimeError('Independent depth compile operations review is unbound')")<installer.indexOf('review_raw=review_path.read_bytes()'));
 ck('coordinator.null.before.context',coordinator.indexOf("operations_pin = plan['compile_operations_review_sha256']")>=0&&coordinator.indexOf("'Independent depth compile operations review is unbound'")<coordinator.indexOf('workspace, parent_inventory, provenance = context(package, plan, evidence)'));
 return {schema:'p196-depth-independent-operations-metadata-review-v1',status:checks.every(c=>c.pass)?'PASS':'FAIL',checks:checks.length,failures:checks.filter(c=>!c.pass),inverse_reports:inverseReports,raw_texts:Object.keys(R).length,remote_compile_identities:A.compile.length,remote_hosted_identities:A.hosted.length,source_or_target_execution:false,root_inventory_subreview:{git_blob:rootReview.git_blob,sha256:rootReview.sha256,checks:rootReview.data.checks},records:checks};
}
