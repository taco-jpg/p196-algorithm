from pathlib import Path
import json,hashlib,difflib
HERE=Path(__file__).resolve().parent
OLD=Path('/tmp/p196_completion26_source_preparation/frozen')
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda o:(json.dumps(o,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
cfg=json.loads((HERE/'plan_config.json').read_text())
idx=json.loads((HERE/'inputs/source_index.json').read_text())
current={r['module']:r for r in idx}
old=json.loads((OLD/'manifest.json').read_text())
before={r['module']:r for r in old['targets']}
gate=json.loads((HERE/'inputs/context/completion26_gate.json').read_text())
plan={'accepted394_core_sha256':'fcec92cacf4a0db559cabac91920ca4c217ade69a22e54cae9b285d470c06477',
 'original_completion26_source_commit':cfg['original_source_commit'],
 'previous_targets':[],'new_targets':[],'lineage_files':[]}
def review_rows(short):
 result=[]
 for key in cfg['reviews'][short]:
  p=HERE/'inputs/reviews'/f'{key}.json';pin=cfg['review_metadata'][key]['sha256']
  assert sha(p.read_bytes())==pin
  result.append({'path':str(p),'sha256':pin})
 return result
def add_history(module,oldpath,newpath,scope):
 short=module.rsplit('.',1)[1];dest=HERE/'inputs/generated_history'/short
 dest.mkdir(parents=True,exist_ok=True)
 a=Path(oldpath).read_bytes();b=Path(newpath).read_bytes()
 (dest/'source.before.lean.txt').write_bytes(a)
 diff=''.join(difflib.unified_diff(a.decode().splitlines(True),b.decode().splitlines(True),fromfile='before/'+short+'.lean',tofile='after/'+short+'.lean'))
 (dest/'proof_only.diff').write_text(diff)
 record={'module':module,'classification':scope,'old_source_sha256':sha(a),'new_source_sha256':sha(b),'own_execution_in_this_preparation':False,'new_proof_checks':'PENDING'}
 (dest/'binding.json').write_bytes(enc(record))
 return [{'path':str(p),'archive_path':p.name,'sha256':sha(p.read_bytes())} for p in sorted(dest.iterdir()) if p.is_file()]
for rec in gate['targets']:
 if rec['status']=='PASSED':continue
 module=rec['module'];short=module.rsplit('.',1)[1];prior=before[module]
 changed=module in current
 row=current.get(module,prior)
 path=row['source_path'] if changed else str(OLD/row['source_path'])
 item={'module':module,'source_path':path,'source_sha256':row['source_sha256'],
  'reviews':review_rows(short) if changed else [],
  'origin':{'authoritative_source_sha256':row['source_sha256'],'original_source_commit':cfg['original_source_commit'],'original_source_path':prior['source_path']},
  'history_files':[]}
 if rec['status']=='FAILED_NOT_ACCEPTED':
  assert changed and row['source_sha256']!=prior['source_sha256']
  item['history_files']=add_history(module,OLD/prior['source_path'],path,'ACTUAL_FAILURE_SOURCE_ONLY_SUCCESSOR')
 elif changed:
  assert short=='RootEightPhaseEighteenPhysical'
  item['preventive_delta']=True
  item['history_files']=add_history(module,OLD/prior['source_path'],path,'PREVENTIVE_ORIGINALLY_BLOCKED_NO_OWN_FAILURE')
 else:assert row['source_sha256']==prior['source_sha256']
 plan['previous_targets'].append(item)
for module,row in current.items():
 if module in before:continue
 short=module.rsplit('.',1)[1]
 reviews=review_rows(short)
 assert any(row['source_sha256'] in Path(r['path']).read_text() for r in reviews),('No current hash review',short)
 item={k:row[k] for k in ['module','source_path','source_sha256','endpoints']}
 item.update({'scope':'new_reviewed_same_Q_or_word_source','origin':{'current_source_sha256':row['source_sha256'],'author_original_path':cfg['current_sources'][short]['path'],'review_source_locators':{k:cfg['review_metadata'][k] for k in cfg['reviews'][short]}},'reviews':reviews})
 if short in cfg['new_preventive_originals']:
  item['scope']='reviewed_preventive_new_source'
  item['origin']['own_compile_failure_observed']=False
  for f in add_history(module,cfg['new_preventive_originals'][short],row['source_path'],'PREVENTIVE_NEW_SOURCE_NO_OWN_FAILURE'):
   plan['lineage_files'].append({**f,'archive_path':'new_preventive/'+short+'/'+f['archive_path']})
 plan['new_targets'].append(item)
assert len(plan['previous_targets'])==14 and len(plan['new_targets'])==14
assert sum(len(before[r['module']]['endpoints']) for r in plan['previous_targets'])+sum(len(r['endpoints']) for r in plan['new_targets'])==56
(HERE/'selection_plan.json').write_bytes(enc(plan))
binding={'schema':'p196-completion27-staged-source-context/v1','status':'DATA_ONLY','old_source_commit':cfg['original_source_commit'],'old_manifest_sha256':sha((OLD/'manifest.json').read_bytes()),'selection_plan_sha256':sha(enc(plan)),'current_source_count':len(current),'selected_count':28,'endpoint_count':56,'review_bindings':cfg['review_metadata'],'compiler_calls':0,'checker_calls':0,'queries':0}
(HERE/'context_binding.json').write_bytes(enc(binding))
print(json.dumps({'selected':28,'endpoints':56,'previous':14,'new':14}))
