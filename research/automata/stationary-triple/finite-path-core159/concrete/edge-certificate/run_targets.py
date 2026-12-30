from pathlib import Path
import os,sys,json,hashlib,importlib.util,re,traceback,gzip,base64

ROOT=Path('/workspace/scratch/76779bbf1a69/certificate/rank_edges')
SOURCES=ROOT/'sources'
BASE=Path('/workspace/scratch/76779bbf1a69/certificate/accepted_dependencies')
DATA=Path('/workspace/scratch/76779bbf1a69/certificate/data_gate_attempt2')
RUNTIME=Path('/workspace/scratch/ffba608bf883/native_runtime/runtime')
UTILITY=BASE/'evidence/original/proof_basis/gate_utility.py'
EXPECTED_UTILITY='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(UTILITY)==EXPECTED_UTILITY
spec=importlib.util.spec_from_file_location('rank_edge_original_gate',UTILITY)
util=importlib.util.module_from_spec(spec);spec.loader.exec_module(util)
data_receipt=json.loads((DATA/'execution.json').read_text())
base_receipt=json.loads((BASE/'receipt.json').read_text())
only_core=sys.argv[1:]==['StationaryTripleRankChecksCore']
if not only_core:
    assert data_receipt['status']=='passed'
    assert data_receipt['source_blob']=='b337b2891276594dc343116fd51a7847010977f3'
    assert data_receipt['strict_object_and_replayed_object_identical']
bindings={}
for module,b in base_receipt['modules'].items():
    bindings[module]=(BASE/b['source'],b['source_sha256'],BASE/b['object'],b['object_sha256'])
if not only_core:
    dm='P196.UniformSixRelaxationProbe.StationaryTripleRankData'
    bindings[dm]=(Path(data_receipt['source']),data_receipt['source_sha256'],Path(data_receipt['object']),data_receipt['object_sha256'])
GRAPH=Path('/workspace/scratch/041c1f705321/p196/research/checkpoints/serotine3-stationary-coverage')
for b in json.loads((ROOT/'graph-dependency-intake.json').read_text()):
    module=b['module'];stem=GRAPH/Path(*module.split('.'))
    bindings[module]=(stem.with_suffix('.lean'),b['.lean']['sha256'],stem.with_suffix('.olean'),b['.olean']['sha256'])
for module,(src,srcsha,obj,objsha) in bindings.items():
    assert sha(src)==srcsha and sha(obj)==objsha
    for suffix,target in [('.lean',src),('.olean',obj)]:
        dest=SOURCES/Path(*module.split('.')).with_suffix(suffix)
        dest.parent.mkdir(parents=True,exist_ok=True)
        if dest.is_symlink():assert dest.resolve()==target.resolve()
        elif dest.exists():assert sha(dest)==sha(target)
        else:dest.symlink_to(target)

compiler=RUNTIME/'toolchain/bin/lean';checker=RUNTIME/'checker/.lake/build/bin/lean4checker'
assert sha(compiler)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(checker)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
env=dict(os.environ)
for key in ['GH_TOKEN','GITHUB_TOKEN','ACTIONS_RUNTIME_TOKEN','ACTIONS_ID_TOKEN_REQUEST_TOKEN','PYTHONPATH','PYTHONHOME']:
    env.pop(key,None)
env.update(LEAN_NUM_THREADS='1',LEAN_PATH=str(SOURCES),LEAN_SYSROOT=str(RUNTIME/'toolchain'),
    LD_LIBRARY_PATH=str(RUNTIME/'toolchain/lib/lean')+':'+str(RUNTIME/'toolchain/lib'),
    PATH=str(RUNTIME/'toolchain/bin')+':'+env.get('PATH',''))
module_prefix='P196.UniformSixRelaxationProbe.'
edge_ns='UniformSixRelaxationProbe.StationaryTripleRankChecks.'
manifest=json.loads((ROOT/'source_manifest.json').read_text())
def endpoints(name):
    if name=='StationaryTripleRankChecksCore':return ['UniformSixRelaxationProbe.StationaryTripleRankChecksCore.'+x for x in ['edgeCheck_sound','computed_edge_rank']]
    if name=='StationaryTripleRankChecks':return [edge_ns+'edgeCheck_sound',edge_ns+'computed_edge_rank']
    if name=='StationaryTripleRankEdgesAll':return [edge_ns+'all_rows_checked']
    found=[x for x in manifest['blocks'] if x['module'].endswith('.'+name)]
    if len(found)==1:return [found[0]['endpoint']]
    raise ValueError(name)

for name in sys.argv[1:]:
    allowed_cpus=sorted(os.sched_getaffinity(0))
    selected_cpu=allowed_cpus[5 % len(allowed_cpus)]
    os.sched_setaffinity(0,{selected_cpu})
    module=module_prefix+name
    src=SOURCES/Path(*module.split('.')).with_suffix('.lean')
    obj=src.with_suffix('.olean')
    out=ROOT/'gates'/name
    out.mkdir(parents=True,exist_ok=True)
    assert not (out/'execution.json').exists(),('Never repeat a target attempt',name)
    assert not obj.exists(),('Object already present',name)
    raw=src.read_bytes();source_sha=sha(src)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|run_cmd|run_elab|run_meta|addDecl)\b|#eval|debug\.',raw.decode())
    eps=endpoints(name)
    inputs={}
    todo=[module];seen=set()
    while todo:
        m=todo.pop()
        if m in seen:continue
        seen.add(m)
        p=SOURCES/Path(*m.split('.')).with_suffix('.lean')
        if m!=module:
            o=p.with_suffix('.olean');assert o.is_file() and o.stat().st_size>0
            inputs[m]={'source':str(p),'source_sha256':sha(p),'object':str(o),'object_sha256':sha(o)}
            if m not in bindings:
                prior=json.loads((ROOT/'gates'/m.rsplit('.',1)[1]/'execution.json').read_text())
                assert prior['status']=='passed' and prior['object_sha256']==sha(o) and prior['source_sha256']==sha(p)
        todo.extend(x for x in util.imports(p.read_bytes()) if x.startswith('P196.'))
    rec={'status':'running','module':module,'source':str(src),'source_sha256':source_sha,
        'object':str(obj),'endpoints':eps,'dependencies':inputs,'actions':[],
        'accepted_dependencies_rebuilt':0,'accepted_dependencies_replayed':0,
        'data_receipt_sha256':sha(DATA/'execution.json'),'utility_sha256':EXPECTED_UTILITY,
        'canonical_main_acceptance':False,'started_utc':util.utc()}
    def save():util.atomic(out/'execution.json',rec)
    def check_inputs():
        assert sha(src)==source_sha
        assert sha(UTILITY)==EXPECTED_UTILITY
        for b in inputs.values():
            assert sha(b['source'])==b['source_sha256'] and sha(b['object'])==b['object_sha256']
    def run(stage,args):
        check_inputs()
        action=util.run(stage,args,out,env,SOURCES,wall=1210)
        rec['actions'].append(action);save();check_inputs()
        assert action['status']=='passed',(stage,action['exit_code'])
    save()
    try:
        run('strict-build',[str(compiler),'-j1','-DwarningAsError=true','-o',str(obj),str(src)])
        assert obj.is_file() and obj.stat().st_size>0
        rec['object_sha256']=sha(obj);rec['object_bytes']=obj.stat().st_size
        rec['build_axioms']=util.audit_axioms((out/'strict-build.log').read_text(),eps);save()
        run('official-same-object-replay',[str(checker),module])
        assert sha(obj)==rec['object_sha256']
        audit=out/'AuditTarget.lean';audit.write_text('import '+module+'\n'+''.join('#print axioms '+x+'\n' for x in eps))
        run('audit-imported-endpoints',[str(compiler),'-j1','-DwarningAsError=true',str(audit)])
        rec['axioms']=util.audit_axioms((out/'audit-imported-endpoints.log').read_text(),eps)
        assert rec['axioms']==rec['build_axioms'] and sha(obj)==rec['object_sha256']
        rec.update(status='passed',strict_object_and_replayed_object_identical=True,source_unchanged=True,
            dependencies_unchanged=True,completed_utc=util.utc())
        # Permanent-object publication payload is formed from exactly the accepted bytes.
        compressed=gzip.compress(obj.read_bytes(),mtime=0)
        (out/'accepted-object.base64').write_text(base64.b64encode(compressed).decode()+'\n')
    except BaseException as error:
        rec.update(status='failed',error=repr(error),traceback=traceback.format_exc(),completed_utc=util.utc())
        save();raise
    save()
    print(json.dumps({'status':rec['status'],'module':module,'object_sha256':rec['object_sha256'],'receipt':str(out/'execution.json')}),flush=True)
