from pathlib import Path
import hashlib,json
R=Path(__file__).resolve().parent
OLD=Path('/home/agent/cap_eighteenth_review_0001')
SEV=Path('/home/agent/cap_carry_modulo_source_review_0001/seventeenth')
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,b):
 p=R/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def j(v):return (json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode()
env=json.loads((R/'REMOTE_DATA_ENVELOPE.json').read_bytes());put('CURRENT_RAW.json',j(env['raw']));put('WHOLE_CURRENT_READBACK.json',j(env['readback']))
for n in ['INDEPENDENT_DATA_REPORT.json','COMPLETE_REVIEW_BINDINGS.json','CURRENT_PUBLIC_TYPES.json','INDEPENDENT_INPUT_RECIPE.json','MATHEMATICAL_READING.md','CURRENT_REVIEW_BLOCKER.json']:
 put('input/prior_reading/'+n,(OLD/'review_progress_packet'/n).read_bytes())
for n in ['EXACT_SOURCE_CLOSURE.json','SOURCE_SCOPE.json','DEPENDENCY_COMPATIBILITY.json','PUBLIC_TYPES.json']:
 put('input/prior_source/'+n,(OLD/'input/candidate'/n).read_bytes())
put('input/prior_reading/AUTHENTICATED_FAILURE_BINDING.json',(OLD/'progress_readback_packet/AUTHENTICATED_FAILURE_BINDING.json').read_bytes())
for n in ['INDEPENDENT_SOURCE_REVIEW.json','INDEPENDENT_DATA_REPORT.json','REVIEW_MANIFEST.json']:
 put('input/current_supplier/'+n,(SEV/'review_packet'/n).read_bytes())
for n in ['REPAIR_SPEC.json','OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.lean.txt','FullTypeAudit.lean.txt']:
 put('input/current_supplier/'+n,(SEV/'input/current'/n).read_bytes())
for n in ['accepted_imports.json','EXACT_SOURCE_CLOSURE.json','ROOT_NATIVE_ACCEPTANCE.json']:
 put('input/current_context/'+n,(SEV/'input/current_context'/n).read_bytes())
put('input/actual_failure/OriginalRun.json',(SEV/'input/actual_failure/OriginalRun.json').read_bytes())
prior_recipe=json.loads((OLD/'INDEPENDENT_INPUT_RECIPE.json').read_bytes());reuses=[]
for row in prior_recipe['whole_candidate_files']:
 b=(OLD/'input/candidate'/row['file']).read_bytes();assert fp(b)=={k:row[k] for k in ('bytes','sha256','git_blob_sha1','mode')}
 reuses.append({'commit':'49c66fa9e6c084765de52b7c2507eb26c0e3f5bd','root':'research/checkpoints/f86-fourteen-three-nine-eighteenth-normalization-source-20261225','path':row['file'],**fp(b),'prior_complete_reading_reused':True,'fresh_remote_read_this_delta':False})
put('REUSED_COMPLETE_BODY_BINDINGS.json',j({'schema':1,'prior_review_progress':'69cc520ae24f087069fee54e895321b6eef0c51c','prior_readback':'590892c743359c1d630608de0b488dd7439760a3','count':len(reuses),'rows':reuses,'qualification':'Complete prior mathematical and 1603-DATA reading is reused; the old packet was blocked, never approved.'}))
rows=[{'file':p.relative_to(R).as_posix(),**fp(p.read_bytes())} for p in sorted((R/'input').rglob('*')) if p.is_file()]
put('DATA_INPUT_RECIPE.json',j({'schema':1,'candidate':'725d5ddd1cad3c1553a2a5fb36d4d4c069a438ad','files':rows,'prior_whole_body_reuses':80,'current_fresh_whole_bodies':14,'reproduction':'python INDEPENDENT_DATA_CHECKER.py REVIEW_PACKET OUTPUT_JSON','not_executed':'No author arithmetic enumeration, model, Lean, project helper, controller, native, original endpoint or ref action.'}))
print(json.dumps({'current':14,'whole_inputs':len(rows),'prior_whole_reuses':len(reuses),'input_bytes':sum(r['bytes'] for r in rows)}))
