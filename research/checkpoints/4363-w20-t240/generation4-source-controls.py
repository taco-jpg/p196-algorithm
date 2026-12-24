import hashlib,json,sys,tempfile,pathlib,yaml
p=json.loads(sys.argv[1]);w=p['workflow'];doc=yaml.safe_load(w);job=doc['jobs']['recovered-construction'];steps=job['steps'];order=[x.get('run','') for x in steps]
assert job['timeout-minutes']==90 and job['env']['P196_SEARCH_SECONDS']=='2700'
assert doc['concurrency']=={'group':'research-4363-w20-t240','cancel-in-progress':False}
assert next(x for x in steps if x.get('uses')=='actions/upload-artifact@v4')['if']=='$'+"{{ always() && env.P196_RUNTIME_DIR != '' }}"
assert next(i for i,x in enumerate(order) if 'python3 recover-generation4.py' in x)<next(i for i,x in enumerate(order) if 'python3 run-cloud.py' in x)
block=p['prepare'].split('    # Verify the small necessary-payload composition without loading any solver.\n',1)[1].split("    receipt={'status':",1)[0]
block='\n'.join(x[4:] if x.startswith('    ') else x for x in block.splitlines())
with tempfile.TemporaryDirectory(prefix='4363-gen4-composition-') as td:
    root=pathlib.Path(td)
    for n,k in [('generation4-necessary-binding.json','basis'),('generation4-necessary-extra.cnf','payload'),('fifth-increment-extra.cnf','fifth'),('outer49-prefix-extra.cnf','outer')]:
        (root/n).write_text(p[k])
    env={'HERE':root,'json':json,'digest':lambda f:hashlib.sha256(f.read_bytes()).hexdigest()}
    exec(compile(block,'exact-preparer-composition-guard','exec'),env)
    assert len(env['bodies'])==363
    clauses=[list(map(int,x.split())) for x in env['bodies']]
    assert all(c[-1]==0 and all(0<abs(v)<=306606 for v in c[:-1]) for c in clauses)
b=w.encode()
print(json.dumps({'status':'SOURCE_AND_COMPOSITION_CHECKS_PASSED','workflow':{'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()},'yaml':'PASS','same_concurrency_limits_and_artifact_guard':True,'exact_preparer_component_guard_executed':True,'clauses':len(clauses),'new_variables':0,'solver_calls':0,'proof_replays':0}))
