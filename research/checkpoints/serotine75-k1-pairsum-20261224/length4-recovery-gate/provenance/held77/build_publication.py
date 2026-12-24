from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;P='research/ci/serotine77_length4'
def info(path):
 b=path.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
names=['controller.py','bounded.py','manifest.json','input_plan.json','existing_blob_bindings.json','existing_blob_tree_entries.json','required_blobs.txt','README.md','static_validation.json','controller-delta.diff']
names+=sorted(str(p.relative_to(D)) for folder in ['source','provenance','pending'] for p in (D/folder).glob('*') if p.is_file())
files=[{'local_file':str(D/name),'repository_path':P+'/'+name,**info(D/name)} for name in names]
existing=json.loads((D/'existing_blob_tree_entries.json').read_text())
paths=[x['repository_path'] for x in files]+[x['path'] for x in existing];assert len(paths)==len(set(paths))
report={'schema':'p196.lengthtransport4.held-publication-files.v1','status':'LOCAL_HELD_NOT_PUBLISHED','repository':'taco-jpg/p196-algorithm',
 'new_files':files,'existing_tree_entries':existing,'existing_tree_entry_count':len(existing),'new_file_count':len(files),
 'original_source_checkpoint':'ddc6c77fcec175b8dc3ca8c49c32a204e5c61c8c',
 'pending_dependency':'P196.K1WindowRetention.LoadedTables','pending_object_transport':None,'pending_acceptance_receipt_transport':None,
 'workflow_files':[],'workflow_created':False,'ready_to_execute':False,'launch_enabled':False,
 'native_outputs_included':False,'new_object_encodings':0,'native_invocations':0,
 'note':'Only known source/control metadata and existing six-input transport refs are mapped. No LoadedTables object or acceptance receipt is invented. Root owns any later complete intake, reviewed control revision, and workflow.'}
(D/'publication_files.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'local_files':len(files),'existing_refs':len(existing),'publication_map':info(D/'publication_files.json')},indent=2))
