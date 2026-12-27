from pathlib import Path
import ast,hashlib,json,re
R=Path('/workspace/scratch/494839441414');P=R/'runtime_native4_local_20261226';O=R/'root_native4_control_review'
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
old=(R/'runtime_native65_controls_85c73/gate/controller.py').read_text();cur=(P/'controller.py').read_text()
basis=json.loads((P/'CONTROL_BASIS.json').read_text());cfg=json.loads((P/'INPUTS.inert.json').read_text());m=json.loads((P/'MANIFEST.json').read_text());base=json.loads((P/'BASE_RESTORATION.json').read_text())
ck('controller_pin',pin(cur)==cfg['controller']);ck('old_controller_pin',pin(old)==basis['baseline_controller'])
def funcs(s):
 lines=s.splitlines(keepends=True);a=ast.parse(s)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in a.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
cf=funcs(cur);of=funcs(old)
for h in basis['unchanged_complete_helpers']:
 n=h['name'];ck(n+':complete_unchanged',cf[n]==of[n]==h['source']);ck(n+':pin',pin(cf[n])==h['pin'])
fr=basis['foundation_restoration'];ck('restore_before',of['restore_foundation']==fr['before']);ck('restore_after',cf['restore_foundation']==fr['after'])
ck('restore_only16',fr['before'].replace('== 50','== 16').replace('EXACT_50_ORIGINALS_RESTORED','EXACT_16_ORIGINALS_RESTORED').replace('selected_objects=50','selected_objects=16')==fr['after'])
for key,name in [('manifest','MANIFEST.json'),('baseline_restoration','BASE_RESTORATION.json'),('toolchain_observed','TOOLCHAIN_OBSERVED.json')]:ck(key,pin((P/name).read_bytes())==cfg[key])
ck('inert',cfg['ready'] is False and cfg['root_review'] is None and m['ready'] is False)
selected=m['foundation_bundle']['selected'];orig={x['module']:x for x in base['foundation_bundle']['selected']}
for x in selected:ck(x['module']+':original_tuple',x==orig[x['module']])
expected=dict(base['foundation_bundle']);expected['selected']=selected;ck('whole_original_bundle',m['foundation_bundle']==expected)
complete={x['module'] for x in selected};allnew={s['module'] for s in m['subjects']};prints=0
for s in m['subjects']:
 b=(P/s['stored_source']).read_bytes();t=b.decode();ck(s['module']+':source',pin(b)==s['source'])
 im=re.findall(r'^import (\S+)\s*$',t,re.M);ck(s['module']+':imports',im==s['imports']==m['imports'][s['module']]);ck(s['module']+':order',set(im)-{'Std'}<=complete)
 commands=re.findall(r'^#print axioms (.+)$',t,re.M);ns=s['module'].removeprefix('P196.');ck(s['module']+':print_names',[ns+'.'+x for x in commands]==s['axiom_commands']);prints+=len(commands);complete.add(s['module'])
for r in m['source_reviews']:ck('peer:'+r['git_blob'],pin((P/'reviews'/(r['git_blob']+'.json')).read_bytes())==r)
ck('scope',len(selected)==16 and len(allnew)==4 and len(complete)==20 and prints==15 and set(m['imports'])==complete)
ck('same_scope',cfg['scope']==m['scope']==basis['new_scope'])
ck('original_graph',all(m['imports'][x['module']]==base['imports'][x['module']] for x in selected))
ck('limits',cfg['outer_wall_seconds']==7500 and cfg['outer_address_space_bytes']==8589934592 and m['limits']['per_subject_address_space_bytes']==6442450944 and m['limits']['per_subject_wall_seconds']==1200)
ck('local_no_network',all(x not in cur for x in ['urllib','requests.','http.client','urlopen']))
report={'schema':'p196-native4-root-control-comparison-v1','status':'PASS_STATIC_FULL_SOURCE_CONTROL_REVIEW','checks':checks,'count':len(checks),'controller':pin(cur),'native_invocations':0,'fixture_invocations':0,'old_proof_replays':0}
p=O/'COMPARISON.json';p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'checks':len(checks),'pin':pin(p.read_bytes())}))
