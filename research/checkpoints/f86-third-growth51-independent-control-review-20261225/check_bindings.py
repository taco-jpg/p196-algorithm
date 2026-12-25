import ast,hashlib,json,pathlib,re
P=pathlib.Path('/home/agent/cap_third_growth_gate_51/packet');O=pathlib.Path('/workspace/scratch/f86b97150128/root_third_growth51_control_review');R=json.loads((O/'REMOTE_BINDINGS.json').read_text());C=[]
def ck(n,x):
 C.append({'name':n,'pass':bool(x)})
 if not x:
  (O/'STATIC_FAILED.json').write_text(json.dumps(C,indent=2)+'\n');raise AssertionError(n)
def data(n):return (P/n).read_bytes()
def js(n):return json.loads(data(n))
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def spec(n,r):
 b=data(n);ck('spec '+n,len(b)==r['bytes'] and sha(b)==r['sha256'] and blob(b)==r.get('git_blob_sha1',r.get('git_blob',blob(b))));return b
L={x.relative_to(P).as_posix():x for x in P.rglob('*') if x.is_file()};G={x['path']:x for x in R['candidate']['tree'] if x['type']=='blob'};bindings=[]
ck('exact556 Git/local names',not R['candidate']['truncated'] and len(L)==len(G)==556 and set(L)==set(G))
for n,p in sorted(L.items()):
 b=p.read_bytes();r=G[n];ck('Git '+n,not p.is_symlink() and r['mode']=='100644' and len(b)==r['size'] and blob(b)==r['sha']);bindings.append({'path':n,'mode':r['mode'],'bytes':len(b),'sha256':sha(b),'git_blob_sha1':r['sha']})
B={x['path']:x for x in R['baseline']['tree'] if x['type']=='blob'}
ck('exact389 original names',not R['baseline']['truncated'] and len(B)==389 and set(B)=={n[20:] for n in L if n.startswith('authority/current41/')})
for n,r in B.items():ck('baseline '+n,blob(data('authority/current41/'+n))==r['sha'] and len(data('authority/current41/'+n))==r['size'] and r['mode']=='100644')
I=R['intake_readback']['files'];ck('exact129 intake names',len(I)==129 and {r['path'] for r in I}=={n[7:] for n in L if n.startswith('intake/')})
for r in I:spec('intake/'+r['path'],r)
pins=js('gate_pins.json');req=js('CONTROL_REVIEW_REQUIREMENTS.json')['required_fields']
ck('inactive51 scope',pins['enabled'] is False and bool(pins['activation_blockers']) and pins['new_scope']=={'accepted_inputs':51,'new_modules':2,'new_endpoints':3,'native_stages':5})
ck('complete555 pins',len(pins['files'])==555 and set(pins['files'])==set(L)-{'gate_pins.json'})
for n,v in pins['files'].items():ck('pin '+n,sha(data(n))==v)
ck('two-field review',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']})
for name in ['SOURCE_MANIFEST.json','BODY_BINDINGS.json']:
 m=js(name);ck(name+' exactcoverage',{x['path'] for x in m['files']}==set(L)-set(m['exclusions']))
 for r in m['files']:spec(r['path'],r)
for n,v in req['approved_code_sha256'].items():ast.parse(data(n),filename=n);ck('code '+n,sha(data(n))==v)
ck('workflow hash',sha(data('WORKFLOW.yml'))==req['approved_workflow_sha256'])
for f in ['CONTROLLER_DELTA.json','WORKFLOW_DELTA.json']:
 d=js(f);old=spec(d['before']['path'],d['before']);new=spec(d['after']['path'],d['after']);t=old.decode()
 for i,g in enumerate(d['groups']):ck(f+' forward '+str(i),t.count(g['old'])==g['occurrences']);t=t.replace(g['old'],g['new'])
 ck(f+' fullforward',t.encode()==new)
 for i,g in reversed(list(enumerate(d['groups']))):ck(f+' inverse '+str(i),t.count(g['new'])==g['occurrences']);t=t.replace(g['new'],g['old'])
 ck(f+' fullinverse',t.encode()==old)
oldpins=js('authority/current41/gate_pins.json');d=js('CONFIG_DELTA.json');cur={k:v for k,v in pins.items() if k!='files'}
ck('non-files config',cur==d['non_files_after'])
for k,v in d['changed_fields'].items():
 ck('config '+k,cur[k]==v['new'])
 if v['old_present']:cur[k]=v['old']
 else:del cur[k]
cur.update(d['removed_fields']);ck('fullconfiginverse',cur=={k:v for k,v in oldpins.items() if k!='files'})
stage=lambda t:t[t.index('        def stage('):t.index('        flags = ',t.index('        def stage('))]
a=stage(data('authority/current41/run_gate.py').decode());b=stage(data('run_gate.py').decode())
ck('2324byte unchanged stage',a==b and len(b.encode())==2324 and sha(b.encode())==js('NATIVE_BODY_DELTA.json')['stage_function_sha256'])
ck('unchanged limits',pins['limits']==oldpins['limits']==req['approved_limits'])
for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json']:ck('unchanged '+n,data(n)==data('authority/current41/'+n))
report={'status':'PASS_INDEPENDENT_STATIC_BINDINGS','checks':C,'bindings':bindings,'native_processes':0,'controller_or_helper_execution':0,'provider_acquisitions':0,'ref_changes':0}
(O/'STATIC_BINDINGS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(C),'files':len(bindings),'bytes':(O/'STATIC_BINDINGS.json').stat().st_size,'sha256':sha((O/'STATIC_BINDINGS.json').read_bytes())}))
