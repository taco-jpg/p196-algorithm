import pathlib,json,hashlib,shutil,stat
ROOT=pathlib.Path('/home/agent/uniform_eight18_tenth44_gate_0001')
P=ROOT/'packet'; P.mkdir(exist_ok=True)
O=pathlib.Path('/home/agent/cap_eight18_original_custody_0001')
M=json.loads((O/'AUTHENTICATED_GIT_METADATA.json').read_text())
def rec(path,rel):
 b=path.read_bytes();return {'path':rel,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
records=[]
for r in M['packet_tree']['tree']:
 if r['type']!='blob':continue
 src=O/'original/r64-eight18-bootstrap'/r['path']; a=rec(src,r['path'])
 assert r['mode']=='100644' and a['bytes']==r['size'] and a['git_blob_sha1']==r['sha'],r['path']
 dst=P/'original43'/r['path'];dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst);dst.chmod(0o644);assert dst.read_bytes()==src.read_bytes();records.append(a)
assert len(records)==1143
(ROOT/'ORIGINAL43_BYTE_BINDINGS.json').write_text(json.dumps(records,indent=2)+'\n')
shutil.copyfile(O/'AUTHENTICATED_GIT_METADATA.json',ROOT/'AUTHENTICATED_ORIGINAL43_METADATA.json')
for c in sorted((ROOT/'input_chunks').glob('*.json')):
 for name,body in json.loads(c.read_text()).items():
  dst=P/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(body.encode());dst.chmod(0o644)
for r in json.loads((ROOT/'AUTHENTICATED_SOURCE_TREE.json').read_text())['tree']:
 if r['type']=='blob':
  a=rec(P/'current_source'/r['path'],r['path']);assert a['bytes']==r['size'] and a['git_blob_sha1']==r['sha'],r['path']
selected=['r64-eight18-native-export-manifest.json','r64-eight18-native/evidence/run.json','r64-eight18-native/evidence/imports/intake.json','r64-eight18-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineEighteen.lean','r64-eight18-native/lean/Audits/OuterElevenTenEightFourNineEighteen.lean','r64-eight18-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineEighteen.olean']
selected += ['r64-eight18-native/evidence/OuterElevenTenEightFourNineEighteen.'+s+'.log' for s in ['compile','official_replay','imported_audit']]
rb=json.loads((P/'eight18_admission/SOURCE_READBACK.json').read_text()); old={r['path']:r for r in rb['publication']['all_complete_remote_body_reads']}
selected_records=[]
for name in selected:
 src=O/'original'/name;a=rec(src,name);expected=old['original/'+name]
 assert all(a[k]==expected[k] for k in ['bytes','sha256','git_blob_sha1','mode']),name
 dst=P/'eight18_original'/name;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst);dst.chmod(0o644);assert dst.read_bytes()==src.read_bytes();selected_records.append(a)
(ROOT/'SELECTED_ORIGINAL18_BINDINGS.json').write_text(json.dumps(selected_records,indent=2)+'\n')
for name in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json']:
 shutil.copyfile(P/'original43'/name,P/name)
for src,dst in [('draft/OuterElevenTenEightEighteenTenthSupport.lean.txt','sources/OuterElevenTenEightEighteenTenthSupport.lean.txt'),('draft/FullTypeAudit.lean.txt','audits/OuterElevenTenEightEighteenTenthSupport.lean.txt')]:
 target=P/dst;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(P/'current_source'/src,target)
summary={'status':'PASS_EXACT_DATA_MATERIALIZATION','original43_files':len(records),'original43_bytes':sum(x['bytes'] for x in records),'source_and_review_files':95,'selected_original18_files':len(selected_records),'selected_original18_object_rehosted':False,'native_helper_model_provider_actions':0}
(ROOT/'MATERIALIZATION.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary))
