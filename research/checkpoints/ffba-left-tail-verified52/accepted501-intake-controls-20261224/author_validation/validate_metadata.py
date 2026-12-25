#!/usr/bin/env python3
"""Data and AST checks only: no adapter import/function, archive or proof execution."""
from pathlib import Path
import ast, hashlib, json, re
F=Path(__file__).resolve().parents[1]; P=F.parent; R=P/'actual_metadata/recovered'
def read(p):return json.loads(p.read_text())
def pin(p):
 b=p.read_bytes();return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def git(p):
 b=p.read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
counts={};stream=hashlib.sha256()
def check(group,label,ok):
 counts[group]=counts.get(group,0)+1
 stream.update(json.dumps([group,label,bool(ok)],separators=(',',':')).encode()+b'\n')
 if not ok:raise AssertionError((group,label))
c=read(F/'cohort_binding.json'); b=read(F/'metadata_recovery/baseline488_publication_binding.json')
m=read(F/'metadata_recovery/current_metadata_pins.json'); old=read(F/'prior488/cohort_binding.json')
core=read(F/'accepted501_core.json'); bindings=read(F/'original_completion35_bindings.json')
g=read(R/'new_target_gate/receipt.json'); manifest=read(R/'published_sources/manifest.json')
plan=read(R/'plan.json'); report=read(F/'metadata_recovery/report.json'); inputs=read(F/'metadata_recovery/inputs.json')
check('prior','count',len(b['files'])==len(c['prior488_files'])==932)
for row in b['files']:
 rel=row['relative_path'];p=F/'prior488'/rel
 check('prior',rel,pin(p)==c['prior488_files'][rel]=={k:row[k] for k in ['bytes','sha256']})
 check('prior_git',rel,git(p)==row['git_blob_sha'])
check('prior','path-set',{p.relative_to(F/'prior488').as_posix() for p in (F/'prior488').rglob('*') if p.is_file()}==set(c['prior488_files']))
check('history','full5995',len(c['prior_history_members'])==5995 and c['prior_history_members']==read(F/'metadata_recovery/prior_history_pins.json'))
for rel,v in old['prior_history_members'].items():check('old_history',rel,c['prior_history_members'].get(rel)==v)
check('current','full1725',len(m)==1725)
for rel,v in m.items():check('current_bytes',rel,pin(R/rel)==v)
for rel,v in inputs['expected_published_files'].items():check('publication_pin',rel,m[rel]==v)
for rel,v in inputs['original_receipt_pins'].items():check('original_receipt',rel,pin(R/rel)==v)
check('aliases','686',len(c['cohort']['files'])==686)
for rel,v in c['cohort']['files'].items():check('alias_pin',rel,{k:v[k] for k in ['bytes','sha256']}==m[v['member']])
check('aliases','partition',(sum(x.startswith('source_publication/') for x in c['cohort']['files']),sum(x.startswith('control_publication/') for x in c['cohort']['files']))==(633,35))
prior=read(R/'accepted488.json'); fields=['module','source_sha256','object_sha256','imports']
oldcore=read(F/'prior488/accepted488_core.json')
check('pairs','original488-prefix',[{k:r[k] for k in fields} for r in prior]==oldcore['pairs']==core['pairs'][:488])
check('pairs','501unique',len(core['pairs'])==len({r['module'] for r in core['pairs']})==501)
check('pairs','original-plan',plan['accepted']==prior and plan['new_targets']==manifest['targets'])
targets={r['module']:r for r in manifest['targets']}
passed=[r for r in g['targets'] if r['status']=='PASSED']
new=[{'module':r['module'],'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],
 'imports':targets[r['module']]['imports']} for r in passed]
check('pairs','original13',core['pairs'][488:]==new)
check('pairs','Root501-exact',core==read(P.parent/'root35/original35_acceptance/accepted501_core.json'))
check('partition','counts',(len(passed),len(g['failed_modules']),len(g['blocked_modules']))==(13,3,13))
check('partition','audits',sum(len(r['endpoints']) for r in passed)==24)
check('partition','passes',[r['module'] for r in passed]==c['cohort']['passed']==bindings['accepted_new_modules'])
check('partition','nonpasses',g['failed_modules']==c['cohort']['failed']==bindings['failed_modules'] and g['blocked_modules']==c['cohort']['blocked']==bindings['blocked_modules'])
available={r['module'] for r in prior}
for t,r in zip(manifest['targets'],g['targets']):
 check('target',t['module'],all(t[k]==r[k] for k in ['module','source_sha256','endpoints']))
 missing=[d for d in t['imports'] if d.startswith('P196.') and d not in available]
 check('dependency_status',t['module'],bool(missing) and missing==r['missing_imports'] if r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS' else not missing)
 if r['status']=='PASSED':available.add(t['module'])
for bound,r in zip(c['new_original_tuple_receipts'],passed):
 t=targets[r['module']]
 check('new_receipt',r['module'],all(bound[k]==t[k] for k in ['module','source_sha256','source_utf8_bytes','imports','endpoints']) and bound['object_sha256']==r['object_sha256'] and bound['receipt_sha256']==r['builder_receipt_sha256'] and bound['imported_audit_log_sha256']==r['imported_endpoint_audit']['log_sha256'])
tree=c['source_tree_contract']
check('source_tree','contract',tree==read(R/'published_controls/source_tree_binding.json'))
for r in tree['actual_tree_file_readbacks']:
 v=c['cohort']['files']['source_publication/'+r['relative_path']]
 check('source_tree',r['relative_path'],v['sha256']==r['source_sha256']==r['sha256'] and v['bytes']==r['utf8_bytes'] and git(R/v['member'])==r['git_blob_sha']==r['git_blob'] and r['exact'])
registry=read(R/'published_sources/registry.json')['Completion35']
check('source_tree','5-roots',len(c['new_registry_roots'])==5 and set(c['new_registry_roots'])==set(registry['modules'])-{d for t in manifest['targets'] for d in t['imports']})
pub=c['controller_publication_contract']
for r in pub['file_readbacks']:
 rel='workflow.yml.txt' if r['path']=='.github/workflows/ffba-completion35.yml' else r['path'][len(pub['prefix'])+1:]
 p=R/'published_controls'/rel
 check('controller',rel,pin(p)=={'bytes':r['utf8_bytes'],'sha256':r['sha256']} and git(p)==r['git_blob_sha']==r['git_blob'] and r['exact'])
check('supplemental','count',len(c['supplemental_git_files'])==20)
for rel,v in c['supplemental_git_files'].items():check('supplemental',rel,pin(F/rel)==v)
check('peer','Root-final',c['peer_review_contract']==read(F/'supplemental_git_evidence/activation35/review.json'))
check('peer','Cap-narrow',c['narrow_peer_review_contract']==read(R/'published_controls/independent_workflow_review/review.json'))
check('peer','local-metadata-boundary',c['peer_review_contract']['local_metadata_preflight']['invocations']==1 and c['peer_review_contract']['local_metadata_preflight']['returncode']==0)
for n,v in report['output_pins'].items():check('metadata',n,pin(F/'metadata_recovery'/n)==v)
check('metadata','scope',report['full_archive_sha256_verified'] and report['metadata_bytes_read']==196450813<192*1024*1024 and (report['zip_members'],report['prior_history_members'],report['current_metadata_members'],report['expected_published_files_matched'],report['stdout_receipts_matched'])==(9667,5995,1725,1600,21))
check('metadata','no-hosted-identity',all(c['metadata_recovery'][k] is None for k in ['run','job','head']))
check('metadata','forbidden-zero',all(report[k]==0 for k in ['compiler_calls','checker_calls','intake_calls','prepare_calls','read_intake_calls','accepted_rows_calls','object_member_reads','numeric_queries']))
check('metadata','Root-authorization',c['metadata_recovery']['root_actual_adoption_sha256']==pin(F/'metadata_recovery/root_actual_read_authorization.json')['sha256'])
check('metadata','Root-result',read(F/'metadata_recovery/root_result_adoption.json')['report_sha256']==pin(F/'metadata_recovery/report.json')['sha256'])
custody=read(F/'original_custody/custody_verified.json')
check('custody','same-original',custody['original']['id']==c['artifact']['id'] and custody['original']['bytes']==c['artifact']['bytes'] and custody['original']['sha256']==c['artifact']['sha256'])
check('custody','exact-library-carrier',custody['library']['library_file_id']==bindings['original35_library_file_id'] and custody['carrier']==bindings['carrier_artifact'])
check('custody','restore-bound',pin(F/'original_custody/native_restoration_receipt.json')==bindings['native_restore_receipt'])
check('custody','one-library-save',pin(F/'original_custody/library_save_receipt.json')==bindings['library_save_receipt'])
source=(F/'intake_reuse501.py').read_text();parsed=ast.parse(source)
constants={n.targets[0].id:ast.literal_eval(n.value) for n in parsed.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and isinstance(n.value,ast.Constant)}
for name,path in [('CONFIG_SHA','cohort_binding.json'),('CORE501_SHA','accepted501_core.json'),('BASE488_ADAPTER_SHA','prior488/intake_reuse488.py'),('ORIGINAL_BINDINGS_SHA','original_completion35_bindings.json')]:
 check('constant',name,constants[name]==pin(F/path)['sha256'])
oldsource=(F/'prior488/intake_reuse488.py').read_text()
oldparsed=ast.parse(oldsource)
oldconstants={n.targets[0].id:ast.literal_eval(n.value) for n in oldparsed.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and isinstance(n.value,ast.Constant)}
for key in ['PARSER_RELATIVE','BUILDER_RELATIVE']:
 check('helper',key,constants[key]=='prior488/'+oldconstants[key] and (F/constants[key]).is_file())
for n in ast.walk(parsed):
 if isinstance(n,ast.Constant) and isinstance(n.value,str) and n.value.startswith('supplemental_git_evidence/') and n.value.endswith('.json'):
  check('literal-current-pointer',n.value,n.value in c['supplemental_git_files'])
 if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='file_pin' and len(n.args)==1 and isinstance(n.args[0],ast.Constant):
  check('literal-alias',n.args[0].value,n.args[0].value in c['cohort']['files'])
check('source','own-filename','"intake_reuse501.py":sha(__file__)' in source)
def funcs(s):return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def normalize(s):
 saved=[]
 def protect(m):saved.append(m[0]);return '__PIN_'+str(len(saved)-1)+'__'
 s=re.sub(r'\b(?:[0-9a-f]{64}|[0-9a-f]{40})\b',protect,s)
 maps={'488':'501','486':'488','completion34':'completion35','Completion34':'Completion35',
  'original34':'original35','Original34':'Original35','ORIGINAL34':'ORIGINAL35','activation34':'activation35'}
 s=re.sub('|'.join(maps),lambda m:maps[m[0]],s)
 return re.sub(r'__PIN_(\d+)__',lambda m:saved[int(m[1])],s)
oldf,newf=funcs(oldsource),funcs(source)
for row in read(F/'prior488/author_validation/mechanism_comparison.json')['functions']:
 name=row['name'];check('protected',name,normalize(oldf[name])==newf[normalize(name)])
check('file_types','no-proof-objects',not any(p.suffix in ['.olean','.ilean','.pyc'] or '__pycache__' in p.parts for p in F.rglob('*')))
out={'schema':'p196-accepted501-author-data-validation/v1','status':'PASS_DATA_BINDINGS_AND_AST_ONLY',
 'checks':sum(counts.values()),'groups':counts,'all_pass':True,'ordered_check_stream_sha256':stream.hexdigest(),
 'failed_checks':[],'adapter':pin(F/'intake_reuse501.py'),'config':pin(F/'cohort_binding.json'),
 'python_AST_parsed':True,'adapter_imported':False,'accepted_rows_calls':0,'prepare_calls':0,'read_intake_calls':0,
 'archive_reads':0,'object_member_reads':0,'compiler_calls':0,'checker_calls':0,'numeric_queries':0,
 'current_adapter_runtime_metadata_validated':False,
 'limitations':['No adapter function was invoked. Exact local metadata recovery is separate and already completed once.',
 'No accepted proof execution or object access occurred. First full501 intake remains pending the reviewed Completion36 gate.']}
(F/'author_validation/validation.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps(out,indent=2))
