from pathlib import Path
import json,hashlib,os,runpy
R=Path('/tmp/p196-2fda-cp162-hosted');P=R/'local-shared-pool/p196-2fda-native162';D=Path('/tmp/p196-repository.nQnRwl/main-integration/research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/attempt013/full-originals/shared-eight-zero-compatibility')
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
row=json.loads((R/'historical-eightzero-provider.json').read_bytes());a=json.loads((R/'historical-eightzero-acceptance.json').read_bytes());rawresult=(D/'result.json').read_bytes();assert pin(rawresult)==a['original_result'];result=json.loads(rawresult)
assert result['status']=='PASSED' and len(result['stages'])==3 and all(x['exit_code']==0 and x['status']=='passed' for x in result['stages']);assert result['same_object_unchanged'] and result['input_files_unchanged'];assert result['object']==row['object'] and result['target']['source']==row['source']
assert all(set(x)<=set(['propext','Classical.choice','Quot.sound']) for x in result['imported_axioms'].values())
rows=json.loads((R/'accepted-parents-through058.json').read_bytes());assert len(rows)==336 and not any(x['module']==row['module'] for x in rows);known={x['module']:x for x in rows};plan=json.loads((D/'plan.json').read_bytes())
for path,p in plan['input_files'].items():
 rel=path.split('/parents/',1)[1];role='source' if rel.startswith('sources/') else 'object';module=rel.split('/',1)[1].rsplit('.',1)[0].replace('/','.');assert known[module][role]==p
source=(D/'source.lean.txt').read_bytes();assert pin(source)==row['source'];c=R/'public-blob-cache'/row['source']['blob']
if not c.exists():c.write_bytes(source);c.chmod(0o444)
for p in (row['source'],row['locators']['object']['opaque']):
 cache=P/'wire'/p['blob']
 if not cache.exists():cache.symlink_to(R/'public-blob-cache'/p['blob'])
os.environ['RUNNER_TEMP']=str(R/'local-shared-pool');os.environ['GIT_NO_LAZY_FETCH']='1'
m=runpy.run_path(str(R/'local058-control/native162_driver.py'));rel=row['module'].replace('.','/')
for role,sub,suffix in [('source','sources','.lean'),('object','lib','.olean')]:
 dst=P/'parents'/sub/(rel+suffix);assert not dst.exists();raw=m['restore'](row['locators'][role],row[role]);m['write_exact'](dst,raw,row[role])
 if role=='source':assert m['imports'](raw.decode())==row['imports']
row['accepted_native']=True;row['authority']={'original_result':a['original_result'],'original_attempt':'013','historical_compatibility':True,'new_mathematical_credit':0,'recovered_from_selected_pool_omission':True}
rows.append(row);(R/'accepted-parents-through058-restored337.json').write_text(json.dumps(rows,indent=2)+'\n')
receipt={'schema':'p196.cp162.historical-eightzero-provider-restoration.v1','status':'PASSED','source':row['source'],'object':row['object'],'existing_transport':row['locators']['object']['opaque'],'original_result':a['original_result'],'original_gate_elapsed_seconds':[x['elapsed_seconds'] for x in result['stages']],'original_import_snapshot_matched':True,'new_source_compilations':0,'new_replays':0,'new_audits':0,'new_object_encodings':0,'object_restorations':1,'new_accepted_pairs':0,'new_mathematical_credit':0,'selected_provider_pool':337,'correction':'Selected336 omission did not mean source-only. Full through058 acceptance retained original013. Corrected before any new native invocation.'}
(R/'historical-eightzero-restoration.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
