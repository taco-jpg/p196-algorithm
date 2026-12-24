import pathlib,json,hashlib,copy,io,gzip,tarfile,shutil,sys,os
R=pathlib.Path('/workspace/scratch/aaec22e94ece');D=R/'native-lowpair-encoding';A=R/'highpair-exact-restoration'
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
J=lambda p:json.loads(p.read_bytes())
W=lambda p,x:p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
sys.path.insert(0,str(A/'tools'))
from lean_source import imports
m=copy.deepcopy(J(A/'manifest.json'));r=J(A/'attempt01/TARGET_GATE_REPORT.json');l=J(R/'native-lowpair/attempt04/REPORT.json')
assert r['status']=='passed' and r['previous_dependencies_unchanged'] and l['status']=='PASS'
n='P196.UniformCapGluing.RightHighPairEncoding';z=r['targets'][n]
assert z['passed'] and all(s['exit']==0 for s in z['steps']) and z['compiled_olean_sha256']==z['post_replay_olean_sha256']=='7ea29a015964a049b02d4f2a71d39c75ebc663f4444489f5b6c9fcec55b272bf'
m['modules'][n].update(status='previously_verified',olean_sha256=z['compiled_olean_sha256'])
for k in ['recovery_of_previously_verified_object','recovery_classification','prior_object_sha256']:m['modules'][n].pop(k,None)
origins={n:A/'attempt01/overlay'/n.replace('.','/') for n in m['modules']}
base=J(R/'native-accepted-manifest.json')['modules']
for n,pins in l['accepted_dependency_source_objects'].items():
 if n not in m['modules']:
  m['modules'][n]=dict(base[n],status='previously_verified');origins[n]=R/'native-accepted-overlay'/n.replace('.','/')
 assert all(m['modules'][n][k]==v for k,v in pins.items()),n
n='P196.UniformCapGluing.RightLowPairProjection';p=R/'native-lowpair'/n.replace('.','/')
m['modules'][n]={'source_sha256':l['source_sha256'],'olean_sha256':l['olean_sha256'],'imports':imports(p.with_suffix('.lean').read_text()),'status':'previously_verified'}
origins[n]=p
ready=len(m['modules']);entries=[];files={}
for n,row in m['modules'].items():
 p=origins[n]
 assert imports(p.with_suffix('.lean').read_text())==row['imports'],n
 for ext,key in [('.lean','source_sha256'),('.olean','olean_sha256')]:
  q=p.with_suffix(ext);assert H(q)==row[key],str(q)
  rel='overlay/'+n.replace('.','/')+ext;entries.append((rel,q.read_bytes()));files[rel]=row[key]
assert os.statvfs(D).f_bavail*os.statvfs(D).f_frsize>200*1024**2
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as t:
 for rel,b in sorted(entries):
  i=tarfile.TarInfo(rel);i.size=len(b);i.mode=0o444;i.mtime=0;t.addfile(i,io.BytesIO(b))
data=gzip.compress(buf.getvalue(),mtime=0)
(D/'inputs').mkdir(exist_ok=True);p=D/'inputs/accepted_imports.tar.gz'
if p.exists():assert p.read_bytes()==data
else:p.write_bytes(data)
protected={}
for dst,src in {'run_targets_provenance.py':A/'run_targets_provenance.py','tools/lean_source.py':A/'tools/lean_source.py','history/high_restoration.json':A/'attempt01/TARGET_GATE_REPORT.json','history/high_original.json':A/'history/accepted8ea_report.json','history/low_actual.json':R/'native-lowpair/attempt04/REPORT.json','history/high_manifest.json':A/'manifest.json'}.items():
 q=D/dst;q.parent.mkdir(parents=True,exist_ok=True)
 if q.exists():assert H(q)==H(src)
 else:shutil.copyfile(src,q)
 if dst!='run_targets_provenance.py':protected[dst]=H(q)
assert H(D/'run_targets_provenance.py')=='5b4f596d4ff5678cb5a35c0581ed67cb1d2b49bf6c46e4d17037948338f1b9a0'
n='P196.UniformCapGluing.RightLowPairEncoding';s=D/(n.replace('.','/')+'.lean')
assert H(s)=='0dc628627801a3a0027b6c42228e9dee89d672c5e18849ca0e3338165fd62e35'
m['modules'][n]={'status':'pending_target','source_sha256':H(s),'imports':imports(s.read_text()),'expected_endpoints':['N76RightLowPairEncoding.'+e for e in ['shortClauses_length','shortClauses_shape','pairClause_of_allowed','right228_low_pair_clause']]}
for name,row in m['modules'].items():
 assert all(d in m['modules'] for d in row['imports'] if d.startswith('P196.') or d=='InteriorEncodingReflection'),name
m.update(pending_modules=[n],pending_endpoint_count=4,added_sources=[{'module':n,'path':str(s.relative_to(D)),'source_sha256':H(s)}],archive_files=files,archive_parts=[{'path':'inputs/accepted_imports.tar.gz','bytes':len(data),'sha256':H(p)}],archive_bytes=len(data),archive_sha256=H(p),protected_source_pins=protected,protected_git_blobs={},protected_baseline_dependency_objects=ready,accepted_object_recovery_builds=0,new_mathematical_results=1,independent_source_review={'git_blob':'77de3e80641845d462ed71c48bb7adc08f95bdb3','sha256':'0f1cda6aaf5d6653045d90e481263f37135027d2e45a17a73ce14b85756428f7'},repair_scope='One new low110 Boolean fragment;19 bounded row kernel certificates; no unchanged proof rebuilt.',provenance_scope='Exact accepted imports, standalone target only; no cap or P196 acceptance.')
(D/'lean/.lake').mkdir(parents=True,exist_ok=True);q=D/'lean/.lake/lean4checker'
if q.exists():assert q.resolve()==(R/'lean4checker').resolve()
else:q.symlink_to(R/'lean4checker',target_is_directory=True)
W(D/'manifest.json',m)
x={'status':'PREPARED_PENDING_INDEPENDENT_INPUT_REVIEW','source_sha256':H(s),'manifest_sha256':H(D/'manifest.json'),'archive_sha256':H(p),'archive_bytes':len(data),'archive_members':len(files),'ready_pairs':ready,'pending_targets':1,'actual_compiler_calls':0,'query_calls':0,'runner_sha256':H(D/'run_targets_provenance.py'),'origins':{n:str(p) for n,p in origins.items()},'P196_decided':False}
W(D/'INPUT_PREPARATION.json',x);print(json.dumps({k:v for k,v in x.items() if k!='origins'}))
