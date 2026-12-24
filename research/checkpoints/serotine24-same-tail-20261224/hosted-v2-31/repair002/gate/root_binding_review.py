from pathlib import Path
import ast,json,hashlib,difflib,importlib.util,subprocess
root=Path('/workspace/scratch/ee28969dc423')
p=root/'evidence/continuation_v2_repair002_gate'
old=root/'evidence/hosted_v2_run_51667654234/snapshot/gate'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
before=(old/'gate.py').read_text();after=(p/'gate.py').read_text()
assert sha(old/'gate.py')=='f2a4d91b7c097c9188c38da5f87effc5d802e84e7a17509a79e09feca3843222'
assert sha(p/'gate.py')=='d97263d569355c8d49eada20c32352dc18d24490618bdac5c15f9a6fb6e743b6'
bt,at=ast.parse(before),ast.parse(after)
funcs=lambda s,t:{n.name:ast.get_source_segment(s,n) for n in t.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
bf,af=funcs(before,bt),funcs(after,at)
assert bf==af and len(af)==43
globals=lambda t:{n.targets[0].id:ast.dump(n,include_attributes=False) for n in t.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
bg,ag=globals(bt),globals(at);changed=sorted(k for k in set(bg)|set(ag) if bg.get(k)!=ag.get(k))
assert changed==['ASSEMBLY_SHA','ENDPOINTS_SHA','INPUT_SHA','OUT','REPAIR_PATCH_SHA','SOURCE_REVIEW_SHA','SOURCE_SHA']
def rest(t):
 return [ast.dump(n,include_attributes=False) for n in t.body if not (isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in changed)]
assert rest(bt)==rest(at)
read=lambda q:json.loads(q.read_text())
oi,ni=read(old/'input_manifest.json'),read(p/'input_manifest.json')
oe,ne=read(old/'endpoints.json'),read(p/'endpoints.json')
oa,na=read(old/'assembly.json'),read(p/'assembly.json')
assert len(ni['imports'])==len(oi['imports'])==155
oldbase='/workspace/scratch/ee28969dc423/evidence/continuation_v2_repair_gate'
newbase='/workspace/scratch/ee28969dc423/evidence/continuation_v2_repair002_gate'
for a,b in zip(oi['imports'],ni['imports']):
 c={k:v.replace(oldbase,newbase) if isinstance(v,str) and k in ['source','object'] else v for k,v in a.items()}
 assert c==b,a['module']
assert ni['runtime']==oi['runtime'] and ni['limits']==oi['limits']
assert ni['dependency_manifest']==oi['dependency_manifest']
assert ne['endpoints']==oe['endpoints']==na['endpoints'] and len(ne['endpoints'])==31
assert ni['preserved_history'][:18]==oi['preserved_history']==oa['preserved_history']
assert len(ni['preserved_history'])==35 and na['preserved_history']==ni['preserved_history']
for k in ['failed_controller','failed_assembly','failed_source','failed_input_manifest','actual_failed_compile','external_import_union','statement_headers_count','statement_headers_sha256','original_namespace_endpoint_groups']:
 assert na[k]==oa[k],k
for k in ['source_review','repair_patch','source_repair_record']:
 r=na[k];assert sha(r['path'])==sha(r['snapshot'])==r['sha256']
newhistory=[]
for r in ni['preserved_history'][18:]:
 assert sha(r['original'])==sha(r['snapshot'])==r['sha256'],r['original']
 newhistory.append(r['sha256'])
assert len(newhistory)==17
assert na['latest_actual_failed_compile']['run']==51667654234
assert na['latest_actual_failed_compile']['accepted_endpoints']==na['latest_actual_failed_compile']['accepted_stages']==0
assert na['latest_actual_failed_compile']['preservation_commit']=='b0bb953f38afa989c0f021d3da674029c9c4381d'
assert na['source_sha256']==ni['target']['source_sha256']==ne['source_sha256']=='8626d8b0e7a87785c296d6db490a3744e2234644b5ba4a5e6853efe4d90b14e5'
source=Path(na['source']);assert sha(source)==na['source_sha256']
assert sha(p/'input_manifest.json')=='a7884d25e9368d58a10624e8d48ec917d5dea21cf8b523d2037249e7e1067d56'
assert sha(p/'assembly.json')=='ccb743be87783d26d532fc4028394ee80ae994f08a85fec5ef9bb531f6575860'
assert sha(p/'endpoints.json')=='8d3b62e22757a77e4fdce0736bc5a111cac634d3a0d53baacc0206d92cba5cde'
def forbidden(*a,**kw):raise RuntimeError('Native launch forbidden during root source review')
subprocess.Popen=forbidden
spec=importlib.util.spec_from_file_location('r24_reviewed_v2_binding',p/'gate.py');g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
result=dict(g.review_identities(),schema='p196-root-v2-repair002-binding-review-v1',status='PASS',reviewer='researcher24/root independent binding review',native_processes_launched=0,new_mathematical_credit=0,
 previous_controller_sha256=sha(old/'gate.py'),all43_functions_byte_identical=True,changed_global_bindings=changed,
 actual_failed_runs_retained=[51660725300,51667654234],source_and_failure_checkpoint='b0bb953f38afa989c0f021d3da674029c9c4381d',
 source_review_sha256=na['source_review']['sha256'],exact_cumulative_patch_sha256=na['repair_patch']['sha256'],
 unchanged_accepted_import_pairs=155,unchanged_endpoints=31,unchanged_original_history_rows=18,new_pinned_history_rows_checked=17,
 reviewed_checks=['Only the seven explicit current-source/path/hash globals change; the full remainder of the controller AST and every43 function body remain identical.',
 'All155 actual accepted source/object identities, imports, original paths and classifications are identical; only local destination prefix changes.',
 'Runtime, strict commands, deadline/kill limits, axiom allowlist, stage sealing, same-object promotion/replay and all native acceptance checks are unchanged.',
 'Original18 history rows are byte-identical; all17 new actual-failure/composite/history path+snapshot files match exact source pins.',
 'Both failure outcomes remain failures. All31 intended statements/imports are unchanged by the separately completed4518 composite source review.',
 'No actual new target object or acceptance is admitted. Complete host byte restoration and genuine13 native stages remain mandatory.'],
 verification_status='SOURCE_CONTROL_BINDING_REVIEW_ONLY_NATIVE_PENDING')
out=p/'delta_review.json';out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
assert g.delta_review_status()['status']=='PASS'
print(json.dumps({'path':str(out),'bytes':out.stat().st_size,'sha256':sha(out),'functions':43,'pairs':155,'native':0}))
