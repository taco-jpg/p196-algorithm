from pathlib import Path
import ast,hashlib,json,re
P=Path('/workspace/scratch/ffba608bf883/p196-runtime/accepted488-preparation')
F=P/'frozen';O=Path(__file__).parent/'intake488_root_review';O.mkdir(exist_ok=True)
checks=[]
def check(n,b):
 checks.append({'name':n,'pass':bool(b)})
 assert b,n
def sha(b):return hashlib.sha256(b).hexdigest()
def raw(n):return (F/n).read_bytes()
def obj(n):return json.loads(raw(n))
B=json.loads((P/'frozen_binding.json').read_text());C=obj('cohort_binding.json');M=obj('control_manifest.json')
rows=B['files'];by={r['relative_path']:r for r in rows}
check('scope',(len(rows),len(by),B['total_bytes'],B['prior_files'],B['new_files'])==(932,932,80007279,894,38))
check('all_files',{str(q.relative_to(F)) for q in F.rglob('*') if q.is_file()}==set(by))
check('manifest_paths',set(M['files'])==set(by)-{'control_manifest.json'})
total=0
for n,r in by.items():
 b=raw(n);total+=len(b)
 check('file:'+n,not (F/n).is_symlink() and len(b)==r['bytes'] and sha(b)==r['sha256'] and hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==r['git_blob_sha'])
 if n!='control_manifest.json':check('manifest:'+n,M['files'][n]=={'bytes':len(b),'sha256':sha(b)})
check('total',total==80007279)
base=obj('metadata_recovery/baseline486_publication_binding.json')['files']
check('prior_count',len(base)==len(C['prior486_files'])==894)
for r in base:
 n=r['relative_path'];check('prior:'+n,C['prior486_files'][n]=={'bytes':r['bytes'],'sha256':r['sha256']} and all(by['prior486/'+n][k]==r[k] for k in ['bytes','sha256','git_blob_sha']))
old=raw('prior486/intake_reuse486.py').decode();new=raw('intake_reuse488.py').decode()
def funcs(s):return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
of,nf=funcs(old),funcs(new)
repl={'486':'488','470':'486','461':'470','completion33':'completion34','Completion33':'Completion34','original33':'original34','Original33':'Original34','ORIGINAL33':'ORIGINAL34','activation33':'activation34','completion32':'completion33','Completion32':'Completion33','original32':'original33','Original32':'Original33','ORIGINAL32':'ORIGINAL33'}
def norm(s):
 saved=[]
 def save(m):saved.append(m[0]);return '@PIN'+str(len(saved)-1)+'@'
 s=re.sub(r'\b(?:[0-9a-f]{64}|[0-9a-f]{40})\b',save,s)
 s=re.sub('|'.join(re.escape(k) for k in repl),lambda m:repl[m[0]],s)
 return re.sub(r'@PIN(\d+)@',lambda m:saved[int(m[1])],s)
protected=['bootstrap_pin','json_pin','history','file_pin','copy_prior_history','verify_prior_history','verify_prior470_intake','check_context','evidence_pins','prepare','read_intake','main']
for n in protected:check('protected:'+n,norm(of[n])==nf[norm(n)])
check('correct_current_peer_path','activation33/review.json' not in new and 'activation34/review.json' in nf['intake_fields'])
check('one_line_pointer_repair',raw('author_history/initial_c1cd0252/intake_reuse488.py.txt').decode().replace('supplemental_git_evidence/activation33/review.json','supplemental_git_evidence/activation34/review.json')==new)
core=obj('accepted488_core.json');prev=obj('prior486/accepted486_core.json')
check('core_pin',sha(raw('accepted488_core.json'))=='910d97066c6dcccb92f58b4fb3bcd524320f50a17dff3e123452d26ff948e42c')
check('original486_unchanged',len(prev['pairs'])==486 and core['pairs'][:486]==prev['pairs'])
check('only_two_additions',len(core['pairs'])==488 and core['individual_passes']==2 and core['individual_endpoint_audits']==6 and core['whole_original_gate_passed'] is False)
check('prior_history_exact',C['prior_history_members']==obj('metadata_recovery/prior_history_pins.json') and len(C['prior_history_members'])==5439)
meta=obj('metadata_recovery/current_metadata_pins.json');aliases=C['cohort']['files'];check('alias_count',len(aliases)==511)
for n,pin in aliases.items():
 member=pin['member'];b=(P/'actual_metadata/recovered'/member).read_bytes()
 check('alias:'+n,len(b)==pin['bytes'] and sha(b)==pin['sha256'] and all(meta[member][k]==pin[k] for k in ['bytes','sha256']))
G=json.loads((P.parent/'root-pins34/original34_gate.json').read_text())
passed=[r for r in G['targets'] if r['status']=='PASSED'];failed=[r['module'] for r in G['targets'] if r['status']=='FAILED_NOT_ACCEPTED'];blocked=[r['module'] for r in G['targets'] if r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS']
check('partition',(len(passed),len(failed),len(blocked),sum(len(r['endpoints']) for r in passed))==(2,4,21,6))
check('exact_partition',C['cohort']['passed']==[r['module'] for r in passed] and C['cohort']['failed']==failed and C['cohort']['blocked']==blocked)
for i,r in enumerate(C['new_original_tuple_receipts']):
 g=passed[i];check('new_tuple:'+r['module'],all(r[k]==core['pairs'][486+i][k] for k in ['module','source_sha256','object_sha256','imports']) and r['endpoints']==g['endpoints'] and r['receipt_sha256']==g['builder_receipt_sha256'] and r['imported_audit_log_sha256']==g['imported_endpoint_audit']['log_sha256'])
check('not_a_whole_gate_pass',G['status']=='FAILED_INDIVIDUAL_RESULTS_PRESERVED' and C['source_commit']=='7dbb458041370d69ac7d9c9b98fcb3d6021eb12a')
for n,pin in C['supplemental_git_files'].items():check('supplemental:'+n,len(raw(n))==pin['bytes'] and sha(raw(n))==pin['sha256'])
check('root_final_review_contract',obj('supplemental_git_evidence/activation34/review.json')==C['peer_review_contract'])
check('cap_draft_review_contract',obj('supplemental_git_evidence/activation34/cap_draft_review.json')==C['narrow_peer_review_contract'])
check('controller_contract',obj('supplemental_git_evidence/activation34/controller_publication_binding.json')==C['controller_publication_contract'])
check('scope_current',(C['run'],C['job'],C['artifact']['id'],C['artifact']['bytes'])==(51794174954,160122233004,17852346797,496036075))
constants={}
for n in ast.parse(new).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
  try:constants[n.targets[0].id]=ast.literal_eval(n.value)
  except (ValueError,TypeError):pass
for k,n in [('CONFIG_SHA','cohort_binding.json'),('CORE488_SHA','accepted488_core.json'),('ORIGINAL_BINDINGS_SHA','original_completion34_bindings.json'),('BASE486_ADAPTER_SHA','prior486/intake_reuse486.py')]:check('constant:'+k,constants[k]==sha(raw(n)))
check('frozen_adapter_pin',sha(raw('intake_reuse488.py'))=='dd2f7e4f98fd0d1b99fc7fdcad9be8cba58b8326bffb95a95d3a6ca0f2652d11')
check('frozen_control_pin',sha(raw('control_manifest.json'))=='3ec2f655bdae2d5d901a975c1b8ad34338af0d95b26ee3adb7cb6f8f027fc763')
for name in ['load_cohort_controls','validate_peer_review','verify_prior486_intake']:
 for n in ast.walk(ast.parse(nf[name])):
  if isinstance(n,ast.Subscript) and isinstance(n.value,ast.Name) and n.value.id=='data' and isinstance(n.slice,ast.Constant):check('literal_metadata_key:'+name+':'+str(n.slice.value),n.slice.value in aliases)
report={'schema':'p196-accepted488-root-static-intake-review/v1','status':'PASS_INDEPENDENT_STATIC_SOURCE_AND_FROZEN_METADATA','checks':len(checks),'all_pass':True,'file_count':932,'file_bytes':total,'unchanged_prior_control_files':894,'current_files':38,'cohort_aliases':511,'accepted_pairs':488,'protected_functions':protected,'source_schema_review':['validate_source_tree','validate_peer_review','load_cohort_controls','accepted_rows','intake_fields'],'adapter_sha256':sha(raw('intake_reuse488.py')),'config_sha256':sha(raw('cohort_binding.json')),'manifest_sha256':sha(raw('control_manifest.json')),'original_peer_pointer_corrected':True,'archive_reads':0,'adapter_imported':False,'current_adapter_runtime_metadata_validated':False,'prepare_calls':0,'read_intake_calls':0,'compiler_calls':0,'checker_calls':0,'accepted_proof_reruns':0,'p196_decided':False,'immutable_publication_review':'PENDING_ACTUAL_COMMIT'}
(O/'checks.json').write_text(json.dumps(checks,indent=2)+'\n');(O/'review.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
