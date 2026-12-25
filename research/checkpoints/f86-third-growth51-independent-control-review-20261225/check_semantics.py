import hashlib,json,pathlib,re
P=pathlib.Path('/home/agent/cap_third_growth_gate_51/packet');O=pathlib.Path('/workspace/scratch/f86b97150128/root_third_growth51_control_review');C=[]
def ck(n,x):
 C.append({'name':n,'pass':bool(x)})
 if not x:
  (O/'SEMANTICS_FAILED.json').write_text(json.dumps(C,indent=2)+'\n');raise AssertionError(n)
def data(n):return (P/n).read_bytes()
def js(n):return json.loads(data(n))
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def imports(b):return [x for line in b.decode().splitlines() if line.startswith('import ') for x in line[7:].strip().split()]
pins=js('gate_pins.json');m=js('accepted_imports.json');i=js('intake/accepted_inputs51.json')
ck('enable-only accepted input manifest',i['enabled'] is False and m==dict(i,enabled=True))
mods={r['module']:r for r in m['imports']};old={r['module']:r for r in js('authority/current41/accepted_imports.json')['imports']};contracts={r['module']:r for r in js('intake/LEGACY25_INPUT_CONTRACTS.json')['rows']}
ck('51unique',len(mods)==len(m['imports'])==51);shared=set(mods)&set(old)
ck('37 exact current rows',len(shared)==37 and all(mods[n]==old[n] for n in shared))
ck('legacy25 overlap11 union51',len(contracts)==25 and len(set(contracts)&set(old))==11 and set(mods)==shared|set(contracts))
prefix='reports/research/Serotine91DirectClockActualTenNineEighth/51732879304_1/'
def lp(s):
 ck('legacy provider '+s['path'],s['commit']=='d337a52613b1529189da095104c3d49ad02a49f3' and s['repository']=='taco-jpg/p196-algorithm' and s['path'].startswith(prefix))
 return 'intake/original/legacy/'+s['path'][len(prefix):]
native=keys=contexts=0
for n,c in contracts.items():
 row=mods[n];ck('legacy overlap '+n,c['imports']==row['imports'] and all(c[k]['sha256']==row[k]['sha256'] for k in ['source','object']))
 b=data(lp(c['source']));ck('legacy actual header '+n,imports(b)==c['imports'] and sha(b)==c['source']['sha256'] and blob(b)==c['source']['git_blob'])
 if n in shared:continue
 a=row['original_acceptance'];ck('no invented mode/key '+n,a['new_ledger_membership'] is False and a['canonical_acceptance_key'] is None and a['original_modes_recorded'] is False)
 for kind in ['source','object']:
  s=row[kind];b=data(lp(s));ck('legacy payload '+n+'/'+kind,len(b)==s['bytes'] and sha(b)==s['sha256'] and blob(b)==s['git_blob'] and s['original_mode'] is None and s['installed_mode']=='0444')
 if a['cohort']=='LEGACY_D337_A6_ORIGINAL_LEDGER_REUSE':
  keys+=1;t=a['trace_provider'];tb=data(lp(t));ob=data(lp(row['object']))
  ck('original A6 trace key '+n,sha(tb)==t['sha256'] and hashlib.sha256(b'leanprover/lean4:v4.19.0'+ob+tb).hexdigest()==a['original_provider_replay_key'])
  z=a['original_authority'];ck('later A6 unselected retained '+n,z['later_A6_report_selected'] is False and z['later_A6_report_current_gate_kernel_acceptance'] is False and z['later_A6_report_status']=='present_unselected_cache_object')
 else:
  native+=1;loc=a['original_authority'];rp='intake/original/legacy/'+loc['result_path'];r=js(rp)
  ck('original native status '+n,sha(data(rp))==loc['result_sha256'] and r['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS' and r['source_sha256']==row['source']['sha256'] and r['object_sha256']==row['object']['sha256'] and r['native_processes']==3)
  ck('original three stages '+n,[s['stage'] for s in r['records']]==['compile','replay','audit'] and all(s['exit_code']==0 and s['status']=='PASS' and s['object_sha256']==row['object']['sha256'] and s['source_sha256']==row['source']['sha256'] for s in r['records']))
  ck('original full audited endpoints '+n,set(r['axioms'])==set(r['endpoints']) and len(r['explicit_type_examples'])==r['full_type_examples']==len(r['endpoints']) and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in r['axioms'].values()))
  dp=str(pathlib.PurePosixPath(rp).parent/'evidence/dependency-reuse.json');d=js(dp)
  ck('original exact dependency receipt '+n,all(s['dependency_reuse_sha256']==sha(data(dp)) for s in r['records']) and d['dependency_compilations']==d['dependency_replays']==0)
  for dn,v in d['original_dependencies'].items():
   ck('original context '+n+' -> '+dn,dn in mods and all(v[k+'_sha256']==mods[dn][k]['sha256'] for k in ['source','object']))
   da=mods[dn]['original_acceptance']
   if 'trace_sha256' in v:ck('original context trace '+n+' -> '+dn,da.get('trace_provider') is not None and da['trace_provider']['sha256']==v['trace_sha256'])
   if 'accepted_key' in v:ck('original context key '+n+' -> '+dn,da.get('original_provider_replay_key')==v['accepted_key'])
   contexts+=1
  ck('trace and key remain absent '+n,a['trace_provider'] is None and a['original_provider_replay_key'] is None and a['original_record_field_presence']=={'trace_sha256':False,'accepted_key':False})
ck('14 additions and131 originalcontexts',native==11 and keys==3 and contexts==131)
targets=pins['targets'];g={n:r['imports'] for n,r in mods.items()}|{t['module']:t['source_imports'] for t in targets};cl=js('EXACT_SOURCE_CLOSURE.json')
ck('exact53 node graph',cl==js('intake/EXACT_SOURCE_CLOSURE.json') and cl['imports']==g and len(g)==53 and len(cl['project_edges'])==93 and len(cl['standard_edges'])==8)
seen=set();active=set()
def visit(n):
 if n=='Std':return
 ck('closed acyclic '+n,n in g and n not in active)
 if n in seen:return
 active.add(n)
 for ch in g[n]:visit(ch)
 active.remove(n);seen.add(n)
visit(targets[1]['module']);ck('all51 inputs needed',seen==set(g))
ep=js('ENDPOINTS.json')['endpoints'];idx=0
for t in targets:
 for kind in ['source','audit']:
  b=data(t[kind+'_file']);ck('target '+kind+' '+t['module'],len(b)==t[kind+'_bytes'] and sha(b)==t[kind+'_sha256'] and imports(b)==t[kind+'_imports'])
 src=data(t['source_file']).decode();aud=data(t['audit_file']).decode();ex=re.split(r'(?m)^example\b',aud)[1:]
 ck('all type and axiom audits '+t['module'],len(ex)==len(t['endpoints']) and re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',aud)==t['endpoints'])
 for name,e in zip(t['endpoints'],ex):
  typ=src.split('theorem '+name.rsplit('.',1)[1],1)[1].split(' := by',1)[0];a=e.split(' :=',1)[0];row=ep[idx];idx+=1
  ck('literal endpoint '+name,row['literal_type']==typ and row['audit_literal_type']==a and re.sub(r'\s','',typ)==re.sub(r'\s','',a) and sha(typ.encode())==row['literal_type_sha256'])
ck('finite no recompile and one bridge compile',targets[0]['compile'] is False and targets[1]['compile'] is True and len(targets)==2 and idx==3)
before=js('intake/original/finite/LOCAL_RUNTIME_BEFORE.json');runtime={r['path']:r for r in js('runtime_manifest.json')['files']};counts={'file':0,'symlink':0}
for old in before['records']:
 row=runtime['runtime/toolchain/'+old['path']];counts[old['kind']]+=1
 if old['kind']=='file':ck('finite runtime '+old['path'],all(old[k]==row[k] for k in ['bytes','sha256','mode']) and row['type']=='file')
 else:ck('historically unknown symlink mode '+old['path'],old['kind']==row['type']=='symlink' and old['target']==row['target'] and 'mode' not in row)
ck('1503 original runtime entries',counts=={'file':1491,'symlink':12})
b=data('intake/original/finite/ThirdGrowthZeroSupport.olean');ck('exact original finite object',len(b)==230248 and sha(b)=='fe473d51b08633e10b20a03384be6219179e3fc11be0d29cca6ca890e76e0c4a' and blob(b)=='844ff723f225c73ed61cb00841713a8467f2aeab')
ck('genuine original source review',sha(data('source_reviews/INDEPENDENT_SOURCE_REVIEW.json'))=='9ed7f85f75a20f27f01c4958a64b5c172a718b484a94483ecb5a1a6b971853ee')
r={'status':'PASS_INDEPENDENT_INPUT_SOURCE_SCOPE_REVIEW','checks':C,'input_records':51,'original_native_receipts':native,'original_keys':keys,'original_contexts':contexts,'retained_runtime_records':counts,'native_processes':0,'controller_helper_execution':0}
(O/'STATIC_SEMANTICS.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'status':r['status'],'checks':len(C),'bytes':(O/'STATIC_SEMANTICS.json').stat().st_size,'sha256':sha((O/'STATIC_SEMANTICS.json').read_bytes())}))
