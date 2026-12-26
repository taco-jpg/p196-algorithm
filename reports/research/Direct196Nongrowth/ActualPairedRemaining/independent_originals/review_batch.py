#!/usr/bin/env python3
"""Bounded original evidence review; exact existing authorities are reused."""
import argparse,hashlib,importlib.util,json,re,sys
from pathlib import Path
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def core(d):return {k:d[k] for k in ['bytes','sha256','git_blob']}
def short(d):return {k:d[k] for k in ['bytes','sha256']}
def guard(e,a):
 if e in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect'}:raise RuntimeError('Data-only '+e)
sys.addaudithook(guard)
cp=Path(__file__).with_name('evidence_core.py');assert pin(cp.read_bytes())['git_blob']=='1a08193d613024cea0b6a82d972a3980cfcd0e31'
spec=importlib.util.spec_from_file_location('frozen_data_evidence_core',cp);mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
p=argparse.ArgumentParser();p.add_argument('--inputs',required=True);p.add_argument('--output',required=True);a0=p.parse_args();raw=Path(a0.inputs).read_bytes();x=json.loads(raw);assert x['schema']=='p196-bounded-remaining-originals-input-v1';out=Path(a0.output);out.mkdir(parents=True,exist_ok=True)
for index,v in x['cases'].items():
 r=mod.Review({'text_blobs':x['text_blobs'],'common':x['common'],'authorities':{}},raw);f=v['files'];b=r.body;j=r.js;r.group(f,'original-'+index);r.group(v['dependency_origins'],'copied-origin-'+index)
 a=j(f['ACTIVATION.json']);res=j(f['RESULT.json']);meta=j(f['ENDPOINTS.json']);reuse=j(f['evidence/dependency-reuse.json']);name=a['module'];rel=name.replace('.','/');source=b(f['work/'+rel+'.lean']);audit=b(f['ImportedAudit.lean']);sp=core(f['work/'+rel+'.lean']);op=core(f['work/'+rel+'.olean']);ap=core(f['ImportedAudit.lean']);ca=v['control_authority'];cr=v['controller_authority'];row=ca['projection']['module'];cv=cr['projection']
 r.ok('Actual original single target source identity',a['source_commit']==res['source_commit']=='4cc707354b55832949d3f0ed6aa1e784744ef79c' and a['status']=='AUTHORIZED_SINGLE_LOCAL_ORIGINAL' and res['activation_blob']==f['ACTIVATION.json']['git_blob'] and a['output']==str(Path(f['RESULT.json']['local_path']).parent))
 r.ok('Current source audit metadata exact',core(a['source'])==sp and core(a['audit'])==ap and core(a['endpoints'])==core(f['ENDPOINTS.json']) and res['source_sha256']==sp['sha256'] and res['audit_sha256']==ap['sha256'])
 r.ok('Existing reviewed controller reused by immutable identities',cr['git_blob']=='8de711f545b2d6e947ccda0e7e6cc5f02933731d' and cv['check_count']==2108 and cv['rejection_case_count']==8 and cv['finding_count']==22 and cv['prepared_control']==core(ca)==core(a['original_controller']['control']) and ca['whole_body_actually_read'] and cr['whole_body_actually_read'])
 r.ok('Exact selected original source row',row['module']==name and row['index']==a['original_controller']['module_index']==int(index) and {'bytes':row['source_bytes'],'sha256':row['source_sha256'],'git_blob':row['source_git_blob']}==sp and {'bytes':row['audit_bytes'],'sha256':row['audit_sha256'],'git_blob':row['audit_git_blob']}==ap and row['metadata_pin']==core(f['ENDPOINTS.json']))
 r.ok('Full type corresponds to reviewed authority',row['endpoints']==meta['endpoints']==a['endpoint_names'] and row['type_examples']==meta['type_examples']==[q['literal_type_example'] for q in cv['full_endpoint_table']] and [q['endpoint'] for q in cv['full_endpoint_table']]==row['endpoints'])
 r.ok('Actual complete audit regenerated exactly',audit==row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in row['endpoints']) and len(re.findall(r'^example(?:\s|:)',audit,re.M))==row['full_endpoint_count'] and re.findall(r'^#print axioms (\S+)',audit,re.M)==row['endpoints'])
 headers=[]
 for endpoint,example in zip(row['endpoints'],row['type_examples']):
  shortname=endpoint.split('.')[-1];m=re.search(r'^theorem\s+'+re.escape(shortname)+r'\b',source,re.M);r.ok('Public declaration present '+endpoint,m is not None);stop=source.index(':= by',m.start());headers.append({'endpoint':endpoint,'complete_public_header':source[m.start():stop].rstrip(),'complete_literal_audit':example})
 r.ok('Source strict options retained','set_option autoImplicit false' in source and 'set_option autoImplicit false' in audit and 'set_option maxHeartbeats 4000000' in source)
 r.runtime(j(x['common']['runtime_control']),a);r.exact(x['common']['driver'],'actual local driver');r.ok('Exact unchanged local driver',core(x['common']['driver'])==core(a['driver']) and a['driver']['git_blob']=='c67f92f0f24640dec5431268f8af2211831bee20')
 plans={q['path']:q for q in a['dependencies']};r.ok('Exact copy membership and zero old native',set(plans)==set(reuse['files'])==set(v['dependency_origins']) and reuse['old_native']==0)
 for path,plan in plans.items():
  now=f['work/'+path];origin=v['dependency_origins'][path];actual=reuse['files'][path];r.ok('Actual copied body '+path,core(now)==core(origin) and short(now)==short(actual)==short(plan) and actual['source']==origin['local_path']==plan['original_local_path'] and actual['destination']==now['local_path'])
 olds=sorted(p[:-5].replace('/','.') for p in plans if p.endswith('.lean'));edges={n:v['imports_from_actual_whole_sources']['work/'+n.replace('.','/')+'.lean'] for n in olds+[name]};seen=set();todo=[name]
 while todo:
  n=todo.pop()
  if n in seen:continue
  r.ok('Transitive copied import '+n,n in edges);seen.add(n);todo+=edges[n]
 r.ok('Minimal semantic closure exact',seen==set(olds+[name]) and len(olds)==a['scope']['old_modules'] and a['scope']['closure']==len(seen) and set(p for p in f if p.endswith('.olean'))=={'work/'+n.replace('.','/')+'.olean' for n in olds+[name]})
 authorities=ca['projection']['old_dependencies'];special=[]
 for prior in v['earlier_original_authorities']:
  if 'projection' in prior:
   q=prior['projection'];r.ok('Earlier AfterFirstFour completed-original authority',prior['git_blob']=='6bcfbc95cbfc6b68c95603db51508cd073bf5f18' and q['check_count']==1290 and q['finding_count']==22 and q['original_scope']['compile_repeats']==q['original_scope']['replay_repeats']==0);authorities[q['module']]={'source':q['source'],'object':q['object']};special.append({'kind':'Completed-original evidence; Root admission separate','report':core(prior),'module':q['module']})
  else:
   q=j(prior['result']);r.ok('Earlier same-lane original3 exact',q['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and q['native_processes']==3 and q['old_native']==0 and q['error'] is None and all(s['exit_code']==0 and s['object_sha256']==prior['object']['sha256'] for s in q['stages']));authorities[q['module']]={'source':core(prior['source']),'object':core(prior['object'])};special.append({'kind':prior['kind'],'result':core(prior['result']),'module':q['module']})
 r.ok('Every supplier has an exact existing authority',set(authorities)==set(olds))
 for n,q in authorities.items():
  path='work/'+n.replace('.','/');r.ok('Supplier source/object authority '+n,core(f[path+'.lean'])==q['source'] and core(f[path+'.olean'])==q['object'])
 work=a['output']+'/work';commands={'compile':[a['compiler'],'-DwarningAsError=true','-j1','-o',work+'/'+rel+'.olean',work+'/'+rel+'.lean'],'replay':[a['checker'],name],'audit':[a['compiler'],'-DwarningAsError=true','-j1',a['output']+'/ImportedAudit.lean']};stages=[]
 for stage in ['compile','replay','audit']:
  sr=j(f['evidence/'+stage+'.json']);r.ok('Exact result stage '+stage,[q for q in res['stages'] if q['stage']==stage]==[sr]);stages.append(r.stage(sr,f['evidence/'+stage+'.json'],f['evidence/'+stage+'.log'],stage,sp,ap,op,commands[stage],work,f['evidence/dependency-reuse.json']))
 axioms=r.parser(b(f['evidence/audit.log']),row['endpoints']);r.ok('Complete original standard axiom sets',axioms==res['axioms'] and all(set(q)<= {'propext','Classical.choice','Quot.sound'} for q in axioms.values()))
 r.ok('Original completion without admission credit',res['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and res['error'] is None and res['native_processes']==3 and res['old_native']==0 and res['acceptance_credit']==0 and res['github_run'] is None and res['full_endpoints']==row['full_endpoint_count']==a['scope']['full_endpoints'] and a['scope']['new_modules']==1 and a['scope']['max_native']==3 and a['scope']['old_native']==0)
 findings=['Only completed originals are credited; running targets are excluded.','Existing controller/source authorities are reused through their immutable hashes and actual projections.','No enormous historical controller packet was reconstructed.','Complete literal full-type audit and proof-delimited public header are retained.','Actual target object bytes were independently read whole.','Actual copied source/object/trace bodies were read from both origin and destination.','Literal imports establish the minimal semantic transitive closure.','Original compile, same-object replay and full audit bind identical current source/object bytes.','Runtime binaries and original export provenance remain exact.','Original limits remain8GiB/1200s/one thread/warningAsError.','autoImplicit=false is source-local, not an invented argv flag.','Axiom sets are parsed from the unchanged actual audit log.','Completed-original suppliers are distinguished from Root final admission.','Prior AfterFirstFour failures remain in its separately pinned completion record.','All original results and raw evidence remain unchanged.','No native process or provider original acquisition was performed by this reviewer.','Authority projections come from preserved whole-read collector code; pure replay does not claim an entire prior-controller reconstruction.','Final admission and count changes remain Root-owned.']
 report=r.report('p196-bounded-actual-remaining-original-review-v1',name,findings,original_index=int(index),source=sp,audit=ap,object=op,source_owner=a['source_commit'],original_activation=core(f['ACTIVATION.json']),original_result=core(f['RESULT.json']),source_controller_authority={'review':core(cr),'control':core(ca),'module_index':row['index'],'original_index':row['original_index']},full_endpoint_table=headers,original_stage_table=stages,axioms=axioms,scope=a['scope'],copied_files=len(plans),semantic_old_modules=olds,import_edges=edges,earlier_original_authorities=special)
 bb=(json.dumps(report,ensure_ascii=False,indent=2)+'\n').encode();fn='ORIGINAL_'+index+'_REVIEW.json';(out/fn).write_bytes(bb);print(json.dumps({'file':fn,'checks':report['check_count'],'findings':report['finding_count'],'pin':pin(bb),'new_native':0}))
