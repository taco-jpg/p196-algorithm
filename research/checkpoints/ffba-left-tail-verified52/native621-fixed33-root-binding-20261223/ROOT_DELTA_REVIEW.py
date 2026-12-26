from pathlib import Path
import ast,hashlib,json
root=Path('/workspace/scratch/ffba608bf883/ffba_pending_research')
base=root/'native621_prepared32'
cur=root/'native621_prepared33'
name='native621-k7-same-c-runtime-controls-20261223'
checks=[]
def check(label,ok):
 checks.append({'label':label,'pass':bool(ok)})
 if not ok: raise AssertionError(label)
def ident(b): return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
rev=json.loads((cur/'METADATA_REVISION.json').read_text())
for x in rev['changed_files']:
 before=(base/x['path']).read_bytes();after=(cur/x['path']).read_bytes();inverse=(cur/x['inverse_source']).read_bytes()
 check('changed before '+x['path'],ident(before)==x['before'])
 check('changed after '+x['path'],ident(after)==x['after'])
 check('exact inverse '+x['path'],inverse==before)
for group in ['unchanged_files','added_files']:
 for x in rev[group]:
  b=(cur/x['path']).read_bytes()
  check(group+' '+x['path'],all(ident(b)[k]==x[k] for k in ['bytes','sha256','git_blob']))
  if group=='unchanged_files':check('literal baseline '+x['path'],b==(base/x['path']).read_bytes())
check('all141 baseline paths accounted',len(rev['changed_files'])+len(rev['unchanged_files'])==141)
delta=json.loads((cur/name/'control_delta.json').read_text())
for x in delta['changed_files']:
 before=(cur/name/x['before_path']).read_text();after=(cur/name/x['after_path']).read_text();forward=before;inverse=after
 for e in x['edits']:
  check('forward count '+x['after_path']+' '+e['label'],forward.count(e['before'])==e['occurrences'])
  forward=forward.replace(e['before'],e['after'])
 for e in reversed(x['edits']):
  check('inverse count '+x['after_path']+' '+e['label'],inverse.count(e['after'])==e['occurrences'])
  inverse=inverse.replace(e['after'],e['before'])
 check('full forward '+x['after_path'],forward==after)
 check('full inverse '+x['after_path'],inverse==before)
 check('historical baseline '+x['after_path'],before==(base/name/x['after_path']).read_text())
plan=json.loads((cur/name/'target_plan.json').read_text());old=json.loads((base/name/'target_plan.json').read_text())
check('prior32 complete target records',plan['targets'][:-1]==old['targets'])
check('exact33 count',len(plan['targets'])==33)
check('127 audit names',sum(len(x['expected_audits']) for x in plan['targets'])==127)
check('430343 source bytes',sum(x['source_bytes'] for x in plan['targets'])==430343)
check('exact new source',plan['targets'][-1]['source_sha256']=='b8479090b9adda5017fce1e66aff4eec8a505fcc80bdedbf8463d4c400330af3')
for k in ['resources','paths','acceptance','activation_branch']:
 check('unchanged '+k,plan[k]==old[k])
for f in ['accepted285_closure.json','provider_catalog.json','trusted_build.py','validate_static.py','install_runtime36.py','core620.json']:
 check('literal critical '+f,(cur/name/f).read_bytes()==(base/name/f).read_bytes())
for x in plan['targets']:
 b=(cur/name/x['source_file']).read_bytes()
 check('all target source '+x['module'],ident(b)=={'bytes':x['source_bytes'],'sha256':x['source_sha256'],'git_blob':x['source_git_blob']})
m=json.loads((cur/name/'controls_manifest.json').read_text())
for x in m['files']:
 i=ident((cur/name/x['path']).read_bytes())
 check('execution manifest '+x['path'],i['bytes']==x['bytes'] and i['sha256']==x['sha256'])
for f in m['python_asts']:ast.parse((cur/name/f).read_text(),filename=f);check('AST syntax only '+f,True)
report={'schema':'p196-native621-root-fixed33-delta-review/v1','status':'PASS_STATIC_DELTA_ACTUAL_CANDIDATE_TRIGGER_REVIEW_PENDING','reviewer':'Root','author':'left_tail_research','prior_complete_independent_control_review':'b6264c5c5af0a7fd0c2e20af61dba6e275b5dd22e69ceb3319c5a3e6ec35873f','source_peer':'2eda619b4a1b240c3eae1eb2f283cf53ec7bebd10c1e3c01b417f049e372bce6','scope':{'targets':33,'audits':127,'accepted_pairs':285,'new_source_bytes':430343},'findings':['All thirteen replaced files have an exact retained inverse to reviewed32; all128 unchanged files retain literal bytes.','The complete prior32 target records and ordering are unchanged; only the exact reviewed b847 target and its eight audits are appended.','Executable changes are the enumerated cardinalities, audit counts, plan pin and report labels. Runtime restoration changes only the plan hash. The full forward and reverse edits were independently reproduced.','Resource, provider, builder, checker, first-failure retention and acceptance rules remain exact. No accepted module becomes a compile or checker target.','All actual execution-manifest inputs and target source bytes match. Six Python texts parse as syntax only; none was imported or executed.','The new workflow text was read completely; only its execution-manifest pin and step count label differ from reviewed32. Final candidate and all inherited trigger bodies remain a separate Root action.'],'checks':checks,'total_checks':len(checks),'all_pass':all(x['pass'] for x in checks),'execution':{'project_code':0,'provider':0,'compiler':0,'checker':0,'native':0,'ref':0}}
out=cur/'ROOT_DELTA_REVIEW.json';out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'report':ident(out.read_bytes()),'checks':len(checks),'all_pass':report['all_pass']}))
