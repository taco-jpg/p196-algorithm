#!/usr/bin/env python3
"""Static current-host checks and isolated parser fixtures; zero native entry."""
import ast,hashlib,importlib.util,io,json,pathlib,stat,subprocess,sys,tempfile,zipfile
sys.dont_write_bytecode=True
B=pathlib.Path(__file__).resolve().parent
def blocked(*a,**k):raise RuntimeError('Native process prohibited during source-only host checks')
subprocess.Popen=blocked;subprocess.run=blocked
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(pathlib.Path(p).read_text())
def load(name,path):
 s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);sys.modules[name]=m;s.loader.exec_module(m);return m
sys.path.insert(0,str(B))
physical=load('physical_runner',B/'physical_runner.py');forced=load('forced_runner',B/'forced_runner.py')
restore=load('future5_host_restore',B/'restore.py')
rows=read(B/'input_byte_locators.json')['files'];inventory=read(B/'artifact_inventory.json')
assert len(rows)==len({x['destination'] for x in rows})==452
provider_counts={}
for key,runner in [('physical',physical),('forced',forced)]:
 m=read(B/(key+'_manifest.json'));g=load('metadata_gate_'+key,runner.GATE)
 g.run_stage=blocked;g.run_requested=blocked
 inp=read(g.INPUT);mapping={(e['module'],role):(e[role],e[role+'_sha256']) for e in inp['imports'] for role in ['source','object']}
 selected=[r for r in rows if r['capsule']==key]
 assert len(selected)==226 and {(r['module'],r['role']):(r['destination'],r['expected_sha256']) for r in selected}==mapping
 assert m['controller_sha256']==sha(runner.GATE) and m['source_sha256']==g.SOURCE_SHA
 assert (m['endpoint_count'],m['input_pair_count'],m['stage_count'])==(2 if key=='physical' else 3,113,3)
 assert g.stage_specs(inp)==[('compile',inp['target']['endpoints']),('replay',[]),('audit-group00',inp['target']['endpoints'])]
 assert sha(g.DELTA_REVIEW)==m['independent_gate_review_sha256']
 for item in m['host_files']:
  p=B/item['path'];assert p.is_file() and not p.is_symlink() and sha(p)==item['sha256'] and p.stat().st_size==item['bytes']
 counts={}
 for r in selected:
  loc=r['locator'];kind=str(loc.get('artifact_id',loc.get('carrier_key')));counts[kind]=counts.get(kind,0)+1
  assert loc['repository']=='taco-jpg/p196-algorithm' and len(loc['archive_member_chain'])==1
  if kind=='additional13':
   c=inventory['repository_carriers']['additional13'];assert loc['commit']==c['commit'] and loc['path']==c['path']
 assert counts=={'17787307302':198,'additional13':26,'accepted_width2':2}
 provider_counts[key]=counts
 assert runner.SOURCE_SHA!=read(B/('forced_manifest.json' if key=='physical' else 'physical_manifest.json'))['source_sha256']
assert not any('overlay' in x['path'].split('/') for x in inventory['control_files'])
assert len(inventory['control_files'])==35 and len(inventory['certificate_carrier_members'])==15
assert not any(x['path'].endswith('.olean') for x in inventory['control_files'])
import yaml
workflow=yaml.safe_load((B/'workflow.yml.txt').read_text())
assert len(workflow['jobs'])==1
job=next(iter(workflow['jobs'].values()));steps=job['steps']
native=[x for x in steps if x.get('id') in [k+str(i) for k in ['physical','forced'] for i in range(3)]]
assert [x['id'] for x in native]==['physical0','physical1','physical2','forced0','forced1','forced2']
assert all(x.get('if')=='${{ success() }}' and x['timeout-minutes']==23 and 'continue-on-error' not in x for x in native)
assert len([x for x in steps if x.get('id','').startswith('collect_')])==8
assert len([x for x in steps if x.get('id','').startswith('upload_')])==8
assert all('always()' in x['if'] for x in steps if x.get('id','').startswith(('collect_','upload_')))
assert 'assert-complete' in native[2]['run'] and 'assert-complete' in native[5]['run']
for p in B.glob('*.py'):ast.parse(p.read_text(),filename=str(p))
def zip_bytes(items):
 b=io.BytesIO()
 with zipfile.ZipFile(b,'w') as z:
  for name,data,mode in items:
   i=zipfile.ZipInfo(name);i.external_attr=mode<<16;z.writestr(i,data)
 b.seek(0);return b
assert list(restore.safe_members(zip_bytes([('ok.txt',b'ok',0o100644)])))==[('ok.txt',b'ok')]
rejected=[]
for label,items in [('traversal',[('../escape',b'x',0o100644)]),('absolute',[('/escape',b'x',0o100644)]),
 ('symlink',[('link',b'elsewhere',0o120777)]),('duplicate',[('same',b'a',0o100644),('same',b'b',0o100644)])]:
 try:list(restore.safe_members(zip_bytes(items)))
 except RuntimeError:rejected.append(label)
 else:raise AssertionError('Unsafe ZIP fixture accepted: '+label)
result={'schema':'p196-future5-host-static-preflight-v2','status':'PASS_STATIC_BINDINGS_AND_ISOLATED_ZIP_FIXTURES',
 'manifest_sha256':{k:sha(B/(k+'_manifest.json')) for k in ['physical','forced']},
 'exact_overlay_file_count':452,'accepted_pairs_per_capsule':113,'provider_file_counts':provider_counts,
 'ordered_native_stages':[x['id'] for x in native],'always_collect_upload_pairs':8,
 'accepted_zip_fixture_count':1,'rejected_zip_fixtures':rejected,
 'source_control_carrier_files':35,'prior_certificate_carrier_members':15,
 'native_processes_launched':0,'native_launches_attempted':0,'full_gate_prepare_executed':False,
 'runtime_or_library_restoration_performed':False,'proof_credit':0}
p=B/'source_only_preflight.json';v=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
if p.exists():assert p.read_bytes()==v
else:p.write_bytes(v)
print(json.dumps({'status':result['status'],'sha256':sha(p),'native_processes':0,'native_stage_count':6}))

