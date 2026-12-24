from pathlib import Path
import base64, gzip, hashlib, json, re, shutil

ROOT = Path('/tmp/p196_d13_x07_even_ten_ten_zero01')
OUT = Path('/tmp/p196_d13_x07_even_ten_publication01')
RUN = ROOT / 'attempt01'
PAYLOAD = RUN / 'payload'
MOD = 'P196.UniformSixRelaxationProbe.EvenTenTenZeroTurn'
SOURCE = 'ee32c6e1b1a6429e891ee41ae6f374b96c2b435fde2b790fb6aac5e05d2bf792'
OBJECT = 'ee8ee60e50870051b175067e1594867fc32ed5f761e8d790d0de729ba61434a2'
MASTER = '6e969209e5e58c5f8deb32370990c466f2a31da2ba627fabfe2a9c9b3ff23cc5'
TARGET = 'e496908e1fd813df932e1bedb95431007a88f5f252bb8a64ab006d1d88cb1c72'
CONFIG = '7fcb0e6ce44be9379ca4a7105aa196b28ec8803800b518c7a8f3368f2344f749'
HELPER = 'df6a6e8ac2d00db3ab09ed7980a7f204de31c61c3f34eaea0666b2fdfd047f75'
DRIVER = 'a1748878a099899ec56be78e27ae62d44e2f0c3e97284bd3ea72e926b060f12c'
PARENT = 'd905ea070fc8f8a5e812ca84d95923c7770ee715'
REPORT = 'research/results/d13-even-ten-ten-zero'

def sha(b): return hashlib.sha256(b).hexdigest()
def checked(p, h):
    b = p.read_bytes()
    assert sha(b) == h, (str(p), sha(b), h)
    return b
def jread(p, h=None):
    return json.loads(checked(p,h) if h else p.read_bytes())
def dump(p, x):
    p.parent.mkdir(parents=True, exist_ok=True)
    b = (json.dumps(x,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
    with p.open('xb') as f: f.write(b)
    return {'sha256':sha(b),'bytes':len(b)}

c=jread(ROOT/'config.json',CONFIG)
m=jread(RUN/'strict-object-verification.json',MASTER)
t=jread(RUN/'target-0.json',TARGET)
checked(ROOT/'accepted_helpers.py',HELPER)
checked(ROOT/'verify.py',DRIVER)
checked(OUT/'source_review.json','3696ab8b21245c3cb24cad38767cf0d265e63002f74dbbb9df9ea28b749d4cdf')
assert m['status']==t['status']=='passed'
assert m['completed_targets']==[MOD]
assert m['targets']=={MOD:t}
assert t['module']==MOD and t['stage']=='complete'
assert c['target_order']==[MOD]
assert c['targets'][MOD]['endpoints']==t['endpoints']
assert len(t['endpoints'])==3
assert t['source_sha256']==SOURCE and t['object_sha256']==OBJECT
assert all(t[k] is True for k in ['object_unchanged_after_replay','source_unchanged','object_unchanged','strict_object_and_replayed_object_identical'])
assert m['strict_objects_and_replayed_objects_identical'] is True
assert m['config_sha256']==CONFIG and m['helper_sha256']==HELPER
assert m['old_module_compilations']==m['old_module_replays']==0
assert m['context']['modules']==c['modules']
assert len(c['modules'])==131 and len(c['files'])==441
assert len(c['target_reachable_project_dependencies'])==118
assert m['context']['reachable_project_dependencies']==c['target_reachable_project_dependencies']
assert c['modules']['P196.UniformSixRelaxationProbe.SharedPredecessorWindow']['object_sha256']=='e56ef865a15a43e59fe964bd56ee0d8342b3012919b8b189a4d937a1754f858c'
source=checked(Path(t['source']),SOURCE)
obj=checked(Path(t['object']),OBJECT)
assert len(source)==4371 and len(obj)==794568
assert Path(t['source'])==PAYLOAD/c['targets'][MOD]['source']
assert Path(t['object'])==PAYLOAD/c['targets'][MOD]['object']
assert not re.search(r'\b(?:sorry|admit|axiom)\b',source.decode())
assert re.findall(r'^import (P196\.[A-Za-z0-9_.]+)',source.decode(),re.M)==c['targets'][MOD]['imports']
for rel,record in c['files'].items():
    b=checked(PAYLOAD/rel,record['sha256'])
    if record.get('bytes') is not None: assert len(b)==record['bytes'],rel
for module,record in c['modules'].items():
    checked(PAYLOAD/record['source'],record['source_sha256'])
    checked(PAYLOAD/record['object'],record['object_sha256'])
    for dep in record['imports']:
        if dep.startswith('P196.'): assert dep in c['modules'],(module,dep)
seen=set()
def visit(name):
    if not name.startswith('P196.') or name in seen:return
    seen.add(name)
    for dep in c['modules'][name]['imports']:visit(dep)
for name in c['targets'][MOD]['imports']:visit(name)
assert seen==set(c['target_reachable_project_dependencies'])
expected_objects={str((PAYLOAD/v['object']).resolve()) for v in c['modules'].values()}|{str(Path(t['object']).resolve())}
assert {str(p.resolve()) for p in (PAYLOAD/'lib').rglob('*.olean')}==expected_objects
assert t['axioms']==t['build_axioms']=={name:['propext','Quot.sound'] for name in t['endpoints']}
assert m['actions']==[t['build'],t['replay'],t['endpoint_audit']]
for name,key in [('strict-build-0','build'),('official-same-object-replay-0','replay'),('audit-imported-endpoints-0','endpoint_audit')]:
    a=t[key]
    assert jread(RUN/(name+'.json'))==a
    assert a['status']=='passed' and a['exit_code']==0 and a['wall_timeout'] is False
    assert a['cpu_affinity']==[5] and a['cpu_limit_seconds']==1200 and a['wall_limit_seconds']==1210
    assert a['address_space_limit_bytes']==8*1024**3 and a['LEAN_NUM_THREADS']=='1'
    assert a['LEAN_PATH']==str(PAYLOAD/'lib')
    checked(Path(a['log']),a['log_sha256'])
assert t['build']['command']==[str(Path(t['build']['command'][0])),'-j1','-DwarningAsError=true','-o',t['object'],t['source']]
assert t['replay']['command'][1:]==[MOD]
assert t['endpoint_audit']['command'][1:]==['-j1','-DwarningAsError=true',str(RUN/'AuditTarget0.lean')]
checked(Path(t['build']['command'][0]),m['compiler_sha256'])
checked(Path(t['replay']['command'][0]),m['checker_sha256'])
assert m['compiler_sha256']==c['expected_compiler_sha256']
assert m['checker_sha256']==c['expected_checker_sha256']
assert m['checker_commit']==c['checker_source_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f'
audit=checked(RUN/'AuditTarget0.lean',t['audit_source_sha256']).decode()
assert audit=='import '+MOD+'\n'+'\n'.join('#print axioms '+n for n in t['endpoints'])+'\n'

leaf=m['accepted_leaf_recovery'][0]
assert len(m['accepted_leaf_recovery'])==1 and leaf['new_compile_or_replay'] is False
assert leaf['old_replay_identity_retained'] is True
leafroot=RUN/'accepted_evidence'/leaf['module']
for name,h in leaf['raw_evidence'].items():checked(leafroot/name,h)
lm=jread(leafroot/'strict-object-verification.json',leaf['master_sha256'])
lt=jread(leafroot/'target-0.json',leaf['target_sha256'])
assert lm['status']==lt['status']=='passed'
assert lt['source_sha256']==leaf['source_sha256'] and lt['object_sha256']==leaf['object_sha256']
assert lm['targets'][leaf['module']]==lt
assert lt['strict_object_and_replayed_object_identical'] is True
for k in ['build','replay','endpoint_audit']:
    assert lt[k]['exit_code']==0 and lt[k]['status']=='passed'
    checked(leafroot/Path(lt[k]['log']).name,lt[k]['log_sha256'])

bundle=OUT/'bundle'
files={}
mapping={}
def add(src,dst):
    b=src.read_bytes()
    p=bundle/dst;p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(b)
    assert p.read_bytes()==b
    files[dst]={'sha256':sha(b),'bytes':len(b)}
    mapping[str(src)]=dst
add(Path(t['source']),'lean/P196/UniformSixRelaxationProbe/EvenTenTenZeroTurn.lean')
for name in ['config.json','accepted_helpers.py','verify.py','prepare.py','PREPARED.json','driver_from_seed.diff','helper_from_collector.diff']:
    add(ROOT/name,REPORT+'/gate/'+name)
for name in ['strict-object-verification.json','target-0.json','strict-build-0.json','strict-build-0.log','official-same-object-replay-0.json','official-same-object-replay-0.log','audit-imported-endpoints-0.json','audit-imported-endpoints-0.log','AuditTarget0.lean']:
    add(RUN/name,REPORT+'/native/'+name)
for name in leaf['raw_evidence']:
    add(leafroot/name,REPORT+'/accepted_collector/'+name)
add(OUT/'source_review.json',REPORT+'/source_review.json')
add(Path(__file__),REPORT+'/intake.py')
compressed=gzip.compress(obj,compresslevel=9,mtime=0)
encoded=base64.b64encode(compressed).decode()+'\n'
assert gzip.decompress(base64.b64decode(encoded,validate=False))==obj
object_rel=REPORT+'/objects/P196.UniformSixRelaxationProbe.EvenTenTenZeroTurn.olean.gz.b64'
p=bundle/object_rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(encoded)
files[object_rel]={'sha256':sha(encoded.encode()),'bytes':len(encoded),'decoded_object_sha256':OBJECT,'decoded_object_bytes':len(obj),'gzip_sha256':sha(compressed),'gzip_bytes':len(compressed),'mtime':0}
receipt={
 'status':'EXACT_NATIVE_INTAKE_PASS', 'module':MOD,
 'source_sha256':SOURCE,'source_bytes':len(source),'object_sha256':OBJECT,'object_bytes':len(obj),
 'master_sha256':MASTER,'target_sha256':TARGET,'config_sha256':CONFIG,'helper_sha256':HELPER,'driver_sha256':DRIVER,
 'native_session':92263,'native_session_collected_exit_code':0,
 'actions':{k:{n:t[k][n] for n in ['exit_code','seconds','log_sha256']} for k in ['build','replay','endpoint_audit']},
 'axioms':t['axioms'],'strict_object_and_replayed_object_identical':True,
 'rehashed_input_files':441,'accepted_project_pairs':131,'reachable_project_dependencies':118,
 'accepted_collector':leaf,'old_module_compilations':0,'old_module_replays':0,
 'scope':'Actual Fields and original First228 even-start interior 10,10,0 forces fourth value in [8,10], with the exact finite horizon, width and moving-origin margins. No graph-realization converse; P196 unresolved.',
 'parent_commit':PARENT,'branch':'research/d13-even-ten-ten-zero',
 'raw_receipts_modified':False,'publication_path_mapping':mapping,
 'portable_object':dict(files[object_rel],path=object_rel),
 'compiler_launched_by_intake':False,'checker_launched_by_intake':False,
}
intake_rel=REPORT+'/INTAKE.json'
files[intake_rel]=dump(bundle/intake_rel,receipt)
portable={
 'schema':'p196.exact-native-accepted-publication.v1',
 'module':MOD,'status':'ACCEPTED_SOURCE_OBJECT_RECEIPTS_FROZEN',
 'parent_commit':PARENT,'branch':'research/d13-even-ten-ten-zero',
 'source_sha256':SOURCE,'object_sha256':OBJECT,'master_sha256':MASTER,'target_sha256':TARGET,
 'files':files,'raw_path_mapping':mapping,'reconstruct_object':{'encoding':'base64 then gzip','input':object_rel,'sha256':OBJECT,'bytes':len(obj)},
 'existing_context':'All 131 accepted pairs remain exact. The prior 130-pair context and accepted Collector publication are inherited through the parent commit; full source/object provenance remains in the unchanged config/raw master.',
}
manifest_rel=REPORT+'/PORTABLE_MANIFEST.json'
manifest_record=dump(bundle/manifest_rel,portable)
files[manifest_rel]=manifest_record
index={rel:dict(record,path=str(bundle/rel)) for rel,record in files.items()}
dump(OUT/'FILES.json',index)
dump(OUT/'INTAKE_SUMMARY.json',{'module':MOD,'status':receipt['status'],'files':len(files),'intake':files[intake_rel],'portable_manifest':manifest_record,'source':SOURCE,'object':OBJECT,'object_bytes':len(obj),'master':MASTER,'target':TARGET})
print(json.dumps(jread(OUT/'INTAKE_SUMMARY.json'),indent=2))
