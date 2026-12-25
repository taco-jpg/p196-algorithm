from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re,zipfile
p=Path(__file__).resolve().parent;sha=lambda b:hashlib.sha256(b).hexdigest()
a=p/'artifact17814282946.zip';assert a.stat().st_size==8512155
assert sha(a.read_bytes())=='11954560e0584aaaed52bf03d3b25b9421121244661dc69b45743baef579791f'
ex=json.loads((p/'extraction_receipt.json').read_text());count=0
with zipfile.ZipFile(a) as z:
 assert len(z.namelist())==len(set(z.namelist()))==len(ex['members'])==559
 for item in ex['members']:
  b=z.read(item['path']);assert len(b)==item['bytes'] and sha(b)==item['sha256']
  if item['extracted']:assert b==(p/'evidence'/item['path']).read_bytes();count+=1
 raw=z.read('receipt.json');r=json.loads(raw);pins=json.loads(z.read('pins.json'))
 assert sha(raw)=='24aa7ad3077785efbc4630eda0122b3b4ac58be36c1e5e5e0dcab571a52a3ce2'
 assert r['status']=='FAILED' and r['workflow_commit']=='de0d6c209a2d0682ab293bf6ca00e8ac6af96a93'
 assert str(r['workflow_run'])=='51700223923' and str(r['workflow_attempt'])=='1'
 assert sha(z.read('pins.json'))==r['pins_sha256']=='1e0c166e82cd7d5c148e8472c50aada4af2eff044a14ad0f9904334dab195bb2'
 assert r['exact_transitive_dependency_count']==179 and len(pins['modules'])==10
 assert sum(len(x['audited_endpoints']) for x in pins['modules'])==21
 assert len(r['modules'])==4 and r['native_processes_started']==len(r['steps'])==10
 assert [s['exit'] for s in r['steps']]==[0]*9+[1]
 for key in ['dependency_proof_compilations','dependency_replays','accepted_research_native_stages_repeated','accepted_phase_native_stages_repeated','accepted_sharp_guard_native_stages_repeated','accepted_fourteenth_prefix_native_stages_repeated']:assert r[key]==0
 for i,st in enumerate(r['steps']):
  phase=['compile','replay','imported_audit'][i%3];module=pins['modules'][i//3]['module']
  assert st['label']==f'{i//3:02d}_{module}_{phase}' and not st['wall_timeout']
  assert st['limits']=={'address_space_bytes':8589934592,'cpu_seconds':1200,'kernel_processes':1,'wall_seconds':1200}
  assert sha(z.read('logs/'+st['label']+'.log'))==st['log_sha256']
  if phase=='replay':assert len(st['command'])==2 and Path(st['command'][0]).name=='lean4checker' and st['command'][1]==module
  else:assert '-j1' in st['command'] and '-DwarningAsError=true' in st['command'] and ('-o' in st['command'])==(phase=='compile')
 accepted=[]
 for i,state in enumerate(r['modules'][:3]):
  pin=pins['modules'][i];sb=z.read('frozen_packet/'+pin['source_file']);ab=z.read('frozen_packet/'+pin['audit_file']);ob=z.read('candidate_objects/'+pin['module'].replace('.','/')+'.olean')
  assert state['module']==pin['module'] and state['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
  assert state['same_object'] and sha(ob)==state['object_sha256_before_replay']==state['object_sha256_after_replay']==state['object_sha256_after_audit']
  assert sha(sb)==state['source_sha256']==pin['source_sha256'] and sha(ab)==pin['audit_sha256']
  src,aud=sb.decode(),ab.decode();norm=lambda t:re.sub(r'\s+','',t)
  th=re.findall(r'^theorem\s+(\w+)\s*([\s\S]*?)\s*:=',src,re.M);examples=re.findall(r'^example\b\s*([\s\S]*?)\s*:=',aud,re.M)
  assert len(th)==len(examples)==len(pin['audited_endpoints']) and all(norm(t)==norm(u) for (_,t),u in zip(th,examples))
  names=[pin['namespace']+'.'+n for n,_ in th];assert names==pin['audited_endpoints']
  assert re.findall(r'^#print axioms (\S+)\s*$',aud,re.M)==names
  log=z.read('logs/'+r['steps'][3*i+2]['label']+'.log').decode();pat=re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
  assert not pat.sub('',log).strip()
  ax={m[1]:[q.strip() for q in (m[2] or '').split(',') if q.strip()] for m in pat.finditer(log)}
  assert ax==state['axioms'] and set(ax)==set(names) and all(set(q)<={'propext','Classical.choice','Quot.sound'} for q in ax.values())
  assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',src)
  accepted.append({'module':pin['module'],'source_sha256':sha(sb),'object_sha256':sha(ob),'object_bytes':len(ob),'audit_sha256':sha(ab),'full_endpoints':len(names),'original_stages':r['steps'][3*i:3*i+3]})
 assert sum(x['full_endpoints'] for x in accepted)==8
 bad=r['modules'][-1];assert bad['status']=='STARTING' and bad['module']=='P196Research13.BThirteenthComplementaryCenterSpec'
 log=z.read('logs/'+r['steps'][-1]['label']+'.log');assert sha(log)=='d2f0da13bdd02733f10f9e4db415f7fe0f5aa17460ad0d12b0f892f684e2d3a1'
 assert 'change' in log.decode() and 'sorryAx' in log.decode()
out={'status':'THREE_MODULE_EIGHT_ENDPOINT_ORIGINAL_ACCEPTANCE_CONFIRMED','at_utc':datetime.now(timezone.utc).isoformat(),'run':51700223923,'source_commit':r['workflow_commit'],'aggregate_status':'FAILED','original_artifact':17814282946,'zip_sha256':sha(a.read_bytes()),'receipt_sha256':sha(raw),'members_rehashed':559,'extracted_compared':count,'accepted_modules':accepted,'accepted_endpoints':8,'passed_native_stages':9,'failed_native_stages':1,'failed_module':bad['module'],'failed_source_sha256':bad['source_sha256'],'failed_module_accepted':False,'remaining_modules':7,'remaining_endpoints':13,'new_native_processes':0,'P196_verdict':'UNRESOLVED'}
f=p/'root_partial_review.json';f.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'sha256':sha(f.read_bytes()),'native':0}))
