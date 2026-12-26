#!/usr/bin/env python3
"""Create a narrow data-review adaptation; never import or execute native drivers."""
import hashlib,json
from pathlib import Path
D=Path(__file__).resolve().parent
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
baseline={n:(D/n).read_text() for n in ['collect_batch.py','review_batch.py']}
assert pin(baseline['collect_batch.py'].encode())['git_blob']=='c0c67834b7f9eb78c3c7f1449de2cc482c00a60d'
assert pin(baseline['review_batch.py'].encode())['git_blob']=='b3c4d8cb7bdcc57ac712f3b45fb108f9a038159e'
recipes=[]
def swap(s,old,new,label):
 assert s.count(old)==1,(label,s.count(old))
 recipes.append({'label':label,'old':old,'new':new})
 return s.replace(old,new)
c=baseline['collect_batch.py']
c=swap(c,"assert re.fullmatch(r'\\d{2}',index);d=ROOT/'research_cache/actual_remaining_native'/index/'attempt1'","assert index=='11';d=ROOT/'research_cache/actual_remaining_native'/index/'attempt2'",'Select only the genuine repaired attempt')
c=swap(c,"out={'schema':",'''for index,case in cases.items():
 original=ROOT/'research_cache/actual_remaining_native'/index/'attempt1'
 original_module=json.loads((original/'ACTIVATION.json').read_bytes())['module'].replace('.','/')
 kept=['ACTIVATION.json','ENDPOINTS.json','ImportedAudit.lean','RESULT.json','evidence/compile.json','evidence/compile.log','evidence/dependency-reuse.json','work/'+original_module+'.lean']
 case['repair']={'source_review':read(ROOT/'research_cache/remaining11_delimiter_review/REVIEW.json'),'source_packet':read(ROOT/'research_cache/remaining11_delimiter_r1/SOURCE_PACKET.json',False),'failed_original':{n:read(original/n) for n in kept},'actual_absent_original_paths':{n:not (original/n).exists() for n in ['work/'+original_module+'.olean','evidence/replay.json','evidence/replay.log','evidence/audit.json','evidence/audit.log']},'original_dependency_bodies_unchanged':json.loads((original/'evidence/dependency-reuse.json').read_bytes())['files']}
out={'schema':''','Collect exact prior failure and existing source-delta authority')
r=baseline['review_batch.py']
r=swap(r,"for index,v in x['cases'].items():","for index,v in x['cases'].items():\n assert index=='11'",'Fixed one-module review scope')
r=swap(r,"a['source_commit']==res['source_commit']=='4cc707354b55832949d3f0ed6aa1e784744ef79c'","a['source_commit']==res['source_commit']=='b5f3d0c751eb982ebaa24cb14e8e4848a0ae6c1a'",'Actual repaired source owner')
start=r.index(" r.ok('Exact selected original source row'")
end=r.index(" headers=[]",start)
old=r[start:end]
new=''' repair=v['repair'];prior=repair['failed_original'];failedfiles=prior;peer=j(repair['source_review']);r.group(prior,'failed-attempt1');r.exact(repair['source_review'],'existing delimiter-only source review')
 oldsp=core(prior['work/'+rel+'.lean']);oldap=core(prior['ImportedAudit.lean']);oldmeta=j(prior['ENDPOINTS.json']);oldsource=b(prior['work/'+rel+'.lean']);oldaudit=b(prior['ImportedAudit.lean'])
 r.ok('Existing genuine source-delta authority',repair['source_review']['git_blob']=='ab27368a46096424e5c9111e87845ee2e9a5afd2' and peer['status']=='PASS_EXACT_SOURCE_AUDIT_DELTA' and peer['check_count']==91 and peer['finding_count']==10 and peer['source']==sp and peer['audit']==ap and peer['original']=={'source':oldsp,'audit':oldap} and peer['packet']==core(repair['source_packet'])==core(a['source_packet']) and repair['source_packet']['git_blob']=='a3271d5b5110044c5a171f9570c0462ee167c4d2')
 oldlet='(let i := ((x+2)+n)\\n';newlet='(let i := ((x+2)+n);\\n'
 r.ok('Exact source and audit delimiter inverses',oldsource.count(oldlet)==oldaudit.count(oldlet)==source.count(newlet)==audit.count(newlet)==1 and source==oldsource.replace(oldlet,newlet,1) and audit==oldaudit.replace(oldlet,newlet,1))
 r.ok('Original reviewed row remains historical authority',row['module']==name and row['index']==a['original_controller']['module_index']==int(index) and {'bytes':row['source_bytes'],'sha256':row['source_sha256'],'git_blob':row['source_git_blob']}==oldsp and {'bytes':row['audit_bytes'],'sha256':row['audit_sha256'],'git_blob':row['audit_git_blob']}==oldap and row['metadata_pin']==core(prior['ENDPOINTS.json']))
 r.ok('Current metadata differs only in exact repaired pins and type delimiter',meta==dict(oldmeta,source=sp,audit=ap,type_examples=[q.replace(oldlet,newlet,1) for q in oldmeta['type_examples']]) and row['endpoints']==meta['endpoints']==a['endpoint_names'])
 r.ok('Full repaired type corresponds to exact old authority',row['type_examples']==oldmeta['type_examples']==[q['literal_type_example'] for q in cv['full_endpoint_table']] and [q['endpoint'] for q in cv['full_endpoint_table']]==row['endpoints'] and meta['type_examples']==[q.replace(oldlet,newlet,1) for q in row['type_examples']])
 r.ok('Actual complete repaired audit regenerated exactly',audit==meta['audit_header']+'\\n'.join(meta['type_examples'])+'\\n'+''.join('#print axioms '+n+'\\n' for n in row['endpoints']) and len(re.findall(r'^example(?:\\s|:)',audit,re.M))==row['full_endpoint_count'] and re.findall(r'^#print axioms (\\S+)',audit,re.M)==row['endpoints'])
 failed=j(prior['RESULT.json']);failedstage=j(prior['evidence/compile.json']);failedreuse=j(prior['evidence/dependency-reuse.json']);failedactivation=j(prior['ACTIVATION.json'])
 r.ok('Original failed attempt preserved without replacement',failed['status']=='FAILED' and failed['native_processes']==1 and failed['old_native']==0 and failed['axioms'] is None and failed['acceptance_credit']==0 and failed['stages']==[failedstage] and failedstage['exit_code']==1 and failedstage['source_sha256']==oldsp['sha256'] and failedstage['audit_source_sha256']==oldap['sha256'] and failedstage['log_sha256']==prior['evidence/compile.log']['sha256'] and failedstage['dependency_reuse_sha256']==prior['evidence/dependency-reuse.json']['sha256'] and failed['activation_blob']==prior['ACTIVATION.json']['git_blob'] and core(a['prior_failure']['result'])==core(prior['RESULT.json']) and core(a['prior_failure']['raw_log'])==core(prior['evidence/compile.log']))
 r.ok('Original parser diagnostic exactly retained',b(prior['evidence/compile.log'])==peer['complete_original_log'] and failedstage==peer['original_receipt'] and "expected ';' or line break" in b(prior['evidence/compile.log']) and 'unknown constant' in b(prior['evidence/compile.log']))
 r.ok('Original failure has no object replay or audit',all(repair['actual_absent_original_paths'].values()) and len(repair['actual_absent_original_paths'])==5 and 'object_sha256' not in failedstage)
 r.ok('Original copied supplier identities remain unchanged',set(failedreuse['files'])==set(reuse['files']) and all(short(failedreuse['files'][q])==short(reuse['files'][q]) for q in reuse['files']) and failedactivation['scope']['old_modules']==a['scope']['old_modules']==74)
'''
r=swap(r,old,new,'Bind current source through exact reviewed delimiter delta and preserve failure')
r=swap(r,"for endpoint,example in zip(row['endpoints'],row['type_examples']):","for endpoint,example in zip(row['endpoints'],meta['type_examples']):",'Retain current complete audit header')
r=swap(r," report=r.report("," findings += ['The original controller row and raw ENDPOINTS source pins remain historical; current source and audit are authenticated through the exact91+10 delimiter review.','The first failed parser attempt remains immutable with no object/replay/audit; current success belongs only to attempt2.','A single semicolon in both source and expanded type is the only current source/audit change.','Reviewer-only first serialization failed after all substantive guards because a local supplier-loop variable shadowed the failed-file map; the map alias was made explicit, with the failed checker and error preserved.']\n report=r.report(",'Disclose exact repair and history scope')
r=swap(r,"earlier_original_authorities=special)","earlier_original_authorities=special,current_source_authority=core(repair['source_review']),source_repair_packet=core(repair['source_packet']),prior_failed_original={k:core(z) for k,z in failedfiles.items()},prior_failure_absences=repair['actual_absent_original_paths'],historical_endpoint_source_pin=oldmeta['source'])",'Publish complete old-failure and current-authority bindings')
(D/'collect_repaired11.py').write_text(c)
(D/'review_repaired11.py').write_text(r)
raw=(json.dumps({'schema':'p196-remaining11-evidence-review-adaptation-v1','baseline':{n:pin(t.encode()) for n,t in baseline.items()},'current':{'collect_repaired11.py':pin(c.encode()),'review_repaired11.py':pin(r.encode())},'exact_replacements':recipes,'native':0},ensure_ascii=False,indent=2)+'\n').encode()
(D/'REPAIRED11_REVIEW_RECIPES.json').write_bytes(raw)
print(json.dumps({'collector':pin(c.encode()),'reviewer':pin(r.encode()),'recipes':pin(raw)}))
