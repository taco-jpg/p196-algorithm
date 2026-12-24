from pathlib import Path
import json,hashlib,copy,ast,difflib
import yaml
CP=Path('/workspace/scratch/5c34843965bc/p196-r11/research/checkpoints/serotine11-first-hit');V=CP/'verification';A=V/'hosted003-run51658663634/artifact';O=V/'hosted_gate_004_lean_environment';O.mkdir(exist_ok=False)
P='research/checkpoints/serotine11-entry-refinements-20261224';packet=P+'/verification/hosted_gate_004_lean_environment';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(b)
def json_put(p,x):put(p,(json.dumps(x,indent=2,sort_keys=True)+'\n').encode())
base_script=A/'hosted_short_bundle_003.py';assert sha(base_script)=='ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59'
old=base_script.read_text();new=old
changes=[('len(plan["targets"]) != 5 or len(plan["endpoint_inventory"]) != 28','len(plan["targets"]) != 3 or len(plan["endpoint_inventory"]) != 15'),('Five-target endpoint scope changed','Three-target endpoint scope changed'),('p196-hosted-short-bundle-003','p196-hosted-short-bundle-004'),('"targets": 5, "endpoints": 28','"targets": 3, "endpoints": 15'),('PASSED_FIVE_TARGETS_AND_EXACT_IMPORTED_AUDIT','PASSED_THREE_TARGETS_AND_EXACT_IMPORTED_AUDIT')]
changes.append(('result["native_process_count"] != 11','result["native_process_count"] != 7'))
for a,b in changes:assert a in new;new=new.replace(a,b)
ast.parse(new);put(O/'hosted_short_bundle_004.py',new.encode())
diff=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='successful003',tofile='hosted004'));put(O/'bootstrap-diff-from003.txt',diff.encode())
pins={'manifest':('short-bundle-004-manifest.json','8e545d68fc9985fd2cbc0c74d91d524e88b6976d14ddd088274543445fa1770b'),'runner':('run_short_bundle_004.py','a3ffe9b925a214b399b86873ebba006893fe6a0ff56c2640be424e08474742be'),'seal':('short-bundle-004-seal.json','92c2dccb87cdb5529896d79c41b99ac74953711e82cc8c0c653a96f7c8d6f19a'),'audit':('short-bundle-004-imported-audit.lean.txt','dc8116e6da3f969daef59769a9300a4505a2d0eb1e7c58e6653206435344ce76')}
for name,want in pins.values():assert sha(V/name)==want
m=json.loads((V/pins['manifest'][0]).read_text());m3=json.loads((A/'original/short-bundle-003-manifest.json.txt').read_text());olddeps={x['module']:x for x in m3['dependencies']}
assert len(m['targets'])==3 and len(m['endpoint_inventory'])==15 and len(m['dependencies'])==153
base_config=A/'hosted-config.json';assert sha(base_config)=='dde14170c475930fee64436f0f03fc2c3f6f26b578dd7a8788bddc259c4752d0';c3=json.loads(base_config.read_text());c=copy.deepcopy(c3)
c.update({'schema':'p196-isolated-hosted-short-bundle-004-v1','packet_path':packet,'workflow_path':'.github/workflows/research-serotine11-short-bundle-004.yml','attempt_directory_prefix':'short-bundle-004-attempt-','accepted_dependency_count':153,'hosted_runner_sha256':sha(O/'hosted_short_bundle_004.py'),'dependencies':{},'targets':{},'acceptance_records':[],'coverage':{'accepted_dependency_count':153,'exact_subset_of_successful003':True,'new_dependency_pairs':0},'provenance':{'successful003_source_commit':'dd7e4c724003270a568657e489eaad1923d8496b','permanent003_core_evidence_commit':'e43c427341fedabddaf6bb04496662b1508b8c09','prior_hosted_config_sha256':sha(base_config),'native004_manifest_sha256':pins['manifest'][1],'permanent002_evidence_commit':'b40d42365c53c63e8b433ab10376e9c2aae5a57b','original002_intake_sha256':'b2f87e55aa8e0f42c6247a010436251fe6d50dfb33cdf600f1f9dbb265fb695e','native004_actual003_intake_context_sha256':'df374c79b86ef03210d607cbbb52c555ed8c89e6dbe83c246101767c40dae8fa'}})
for d in m['dependencies']:
 prior=olddeps[d['module']]
 for k in ['source_sha256','object_sha256','acceptance_record_sha256']:assert d[k]==prior[k],(d['module'],k)
 c['dependencies'][d['module']]=copy.deepcopy(c3['dependencies'][d['module']])
used={c['runtime']['archive']}
for spec in c['dependencies'].values():
 for s in spec.values():
  if s['kind']=='archive_member':used.add(s['archive'])
c['archives']={k:copy.deepcopy(c3['archives'][k]) for k in sorted(used)}
records={d['acceptance_record_sha256']:d['acceptance_record'] for d in m['dependencies']}
for h,path in sorted(records.items()):
 q=Path(path)
 if not q.is_file():q=V/'hosted_gate_002_lean_environment/accepted-records'/(h+'.json.txt')
 assert q.is_file() and sha(q)==h,(path,h)
 put(O/'accepted-records'/(h+'.json.txt'),q.read_bytes())
 c['acceptance_records'].append({'bytes':q.stat().st_size,'original_path':path,'path':packet+'/accepted-records/'+h+'.json.txt','sha256':h})
assert len(records)==5
for t in m['targets']:
 rel='verification/short-bundle-004-sources/'+t['module'].replace('.','/')+'.lean.txt';s=CP/rel
 assert sha(s)==t['source_sha256'];c['targets'][t['module']]={'kind':'carrier_file','path':P+'/'+rel}
c['frozen_bundle']={}
for role,(name,h) in pins.items():
 remote_name=name+'.txt' if name.endswith('.json') else name
 c['frozen_bundle'][role]={'installed_name':name,'path':P+'/verification/'+remote_name,'sha256':h}
json_put(O/'hosted-config.json.txt',c)
workflow=(A/'workflow-controls/research-serotine11-short-bundle-003.yml.txt').read_text()
workflow=workflow.replace('short-bundle-003','short-bundle-004').replace('hosted_gate_003','hosted_gate_004').replace('hosted_short_bundle_003.py','hosted_short_bundle_004.py').replace('five-target','three-target').replace('gate 003','gate 004').replace('PASSED_FIVE_TARGETS_AND_EXACT_IMPORTED_AUDIT','PASSED_THREE_TARGETS_AND_EXACT_IMPORTED_AUDIT').replace('dde14170c475930fee64436f0f03fc2c3f6f26b578dd7a8788bddc259c4752d0',sha(O/'hosted-config.json.txt')).replace('ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59',sha(O/'hosted_short_bundle_004.py'))
w=yaml.safe_load(workflow);assert w['on']['push']['branches']==['research/serotine11-short-bundle-002-hosted-20261224'];assert w['on']['push']['paths']==[c['workflow_path']]
assert len(w['jobs'])==1 and w['jobs']['three-targets-only']['if']=='github.run_attempt == 1'
put(O/'research-serotine11-short-bundle-004.yml.txt',workflow.encode())
summary={'status':'SOURCE_ONLY_NOT_EXECUTED','target_count':3,'endpoint_count':15,'accepted_dependency_count':153,'accepted_record_count':len(records),'remote_archive_count':len(used),'new_remote_dependency_bytes_required':False,'same_finite_publisher':c['activation_branch'],'new_active_workflow_path':c['workflow_path'],'native004_pins':{r:h for r,(n,h) in pins.items()},'frozen_files':{n:{'sha256':sha(O/n),'bytes':(O/n).stat().st_size} for n in ['hosted_short_bundle_004.py','hosted-config.json.txt','research-serotine11-short-bundle-004.yml.txt','bootstrap-diff-from003.txt']},'native_commands_run':[],'network_downloads_run':[],'refs_created':[]}
json_put(O/'static-preparation-004.json.txt',summary);print(json.dumps(summary,indent=2))
