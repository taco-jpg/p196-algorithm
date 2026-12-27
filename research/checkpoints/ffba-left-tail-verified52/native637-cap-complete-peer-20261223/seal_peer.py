"""Seal complete local peer evidence; metadata/file operations only."""
from pathlib import Path
import hashlib,json

B=Path('/workspace/scratch/ffba608bf883/ffba_recovery91')
A=B/'native637';O=B/'native637_cap_peer'
def ident(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob_computed':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}
def dump(path,value):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n')

source_map={
 'subjects/copy_original636_selected318.py':'provider/copy_original636_selected318.py',
 'subjects/copy636_spec.json':'provider/copy636_spec.json',
 'subjects/copy_original614_pair.py':'provider614/copy_original614_pair.py',
 'subjects/copy614_spec.json':'provider614/copy614_spec.json',
 'subjects/run_new_targets.py':'controls/run_new_targets.py',
 'subjects/restore_runtime36.py':'controls/restore_runtime36.py',
 'subjects/validate_static.py':'controls/validate_static.py',
 'subjects/workflow.template.yml.txt':'controls/workflow.template.yml.txt',
 'subjects/target_plan.json':'controls/target_plan.json',
 'subjects/controls_manifest.json':'controls/controls_manifest.json',
 'subjects/execution_delta.json':'preparation/execution_delta.json',
 'subjects/provider_source_delta.json':'provider/source_delta.json',
 'current_authority/core653.json':'controls/core653.json',
 'current_authority/ROOT_SCOPE.json':'controls/root_authority/ROOT_SCOPE.json',
 'current_authority/accepted319_closure.json':'controls/accepted319_closure.json',
 'current_authority/inherited69_workflow_inventory.json':'controls/inherited69_workflow_inventory.json',
 'current_authority/publication_authentication.json':'controls/adopted_authority/publication_authentication.json',
 'adopted_reports/native636_review.json':'controls/adopted_peers/native636_cap_review.json',
 'adopted_reports/next40_review.json':'controls/adopted_plan/review.json',
 'adopted_reports/original614_review.json':'controls/adopted_peers/original614_cap505_review.json',
 'author_evidence/LOCAL_BINDING.json':'LOCAL_BINDING.json',
 'author_evidence/FRESH_READBACK.json':'FRESH_READBACK.json',
 'author_evidence/source_option_adapter_history.json':'preparation/history/initial_option_adapter/finding.json',
}
copies=[]
for dest,source in source_map.items():
    data=(A/source).read_bytes();q=O/dest;q.parent.mkdir(parents=True,exist_ok=True)
    if q.exists():assert q.read_bytes()==data,(dest,'changed existing peer copy')
    else:q.write_bytes(data)
    assert q.read_bytes()==data
    copies.append({'path':dest,'author_path':source,**ident(data),'full_readback_exact':True})
dump(O/'complete_copy_readback.json',{'schema':'p196-native637-cap-complete-copy-readback/v1','files':copies,'all_pass':True})

author_binding=json.loads((A/'LOCAL_BINDING.json').read_text())
author_rows=[]
for row in author_binding['files']:
    data=(A/row['path']).read_bytes();actual=ident(data)
    assert actual['bytes']==row['bytes'] and actual['sha256']==row['sha256'] and actual['git_blob_computed']==row['git_blob']
    author_rows.append({'path':row['path'],**actual,'full_readback_exact':True})
dump(O/'author_unchanged_readback.json',{'schema':'p196-native637-cap-final-author-readback/v1','author_map':ident((A/'COMPLETE_AUTHOR_MAP.json').read_bytes()),'author_binding':ident((A/'LOCAL_BINDING.json').read_bytes()),'files':author_rows,'file_count':len(author_rows),'subject_change':False,'all_pass':True})

report=json.loads((O/'review.json').read_text());validation=json.loads((O/'independent_validation.json').read_text())
assert report['independent_validation']['checks']==validation['passed']==validation['checks']==5471 and validation['all_pass']
assert len(report['findings'])==30
exclude={'LOCAL_BINDING.json','FRESH_READBACK.json','COMPLETE_PEER_MAP.json','FINAL_PINS.json'}
paths=sorted(p for p in O.rglob('*') if p.is_file() and p.relative_to(O).as_posix() not in exclude)
files={p.relative_to(O).as_posix():p.read_text() for p in paths}
rows=[{'path':name,**ident(value.encode())} for name,value in files.items()]
binding={'schema':'p196-native637-cap-complete-local-binding/v1','status':'FULL_INDEPENDENT_STATIC_PASS_NATIVE_PENDING','file_count':len(rows),'bytes':sum(r['bytes'] for r in rows),'files':rows,'author_map':ident((A/'COMPLETE_AUTHOR_MAP.json').read_bytes()),'review':ident((O/'review.json').read_bytes()),'independent_checks':5471,'complete_code_findings':30,'accepted_authority':653,'subject_execution':False,'Git_or_ref_action':False}
dump(O/'LOCAL_BINDING.json',binding)
fresh_rows=[]
for row in rows:
    data=(O/row['path']).read_bytes();assert ident(data)=={k:row[k] for k in ['bytes','sha256','git_blob_computed']}
    assert data==files[row['path']].encode()
    fresh_rows.append({**row,'full_readback_exact':True})
fresh={'schema':'p196-native637-cap-fresh-full-readback/v1','binding':ident((O/'LOCAL_BINDING.json').read_bytes()),'review':ident((O/'review.json').read_bytes()),'file_count':len(rows),'bytes':binding['bytes'],'files':fresh_rows,'all_pass':True,'author_files_unchanged':208,'subject_execution':False,'native_or_ref_action':False}
dump(O/'FRESH_READBACK.json',fresh)
for name in ['LOCAL_BINDING.json','FRESH_READBACK.json']:files[name]=(O/name).read_text()
packet={'schema':'p196-native637-cap-complete-peer-map/v1','status':'FULL_INDEPENDENT_STATIC_REVIEW_PASS','files':files,'file_count':len(files),'accepted_authority':653,'independent_checks':5471,'complete_code_findings':30,'binding':ident((O/'LOCAL_BINDING.json').read_bytes()),'review':ident((O/'review.json').read_bytes()),'fresh_readback':ident((O/'FRESH_READBACK.json').read_bytes()),'author_map':ident((A/'COMPLETE_AUTHOR_MAP.json').read_bytes()),'subject_execution':False,'no_native_or_ref_action':True}
dump(O/'COMPLETE_PEER_MAP.json',packet)
readback=json.loads((O/'COMPLETE_PEER_MAP.json').read_text())
assert readback==packet
for name,value in readback['files'].items():assert (O/name).read_bytes()==value.encode()
pins={name:ident((O/name).read_bytes()) for name in ['review.json','LOCAL_BINDING.json','FRESH_READBACK.json','COMPLETE_PEER_MAP.json']}
pins.update({'independent_checks':5471,'complete_code_findings':30,'payload_files':len(rows),'complete_map_entries':len(files),'author_files_unchanged':208,'subject_execution':False})
dump(O/'FINAL_PINS.json',pins)
print(json.dumps(pins,indent=2))
