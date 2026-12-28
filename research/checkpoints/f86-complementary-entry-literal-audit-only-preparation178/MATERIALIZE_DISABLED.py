from pathlib import Path
import hashlib,json,ast,stat,os
root=Path('/workspace/scratch/cap-complementary-literal-audit-only178')
expected=json.loads(r'''{"verify_literal_audit_only.py":{"bytes":16140,"sha256":"61edda792b56c9914bf47197be08bebe368465d14d23ee864784a31fbfc63266","git_blob_sha1":"a2acc2c10f46cd8aba3874cb101b7cba8ad794b6","mode":"100644"},"INPUT_BINDINGS.json":{"bytes":635922,"sha256":"b1c2070514a8a341c7f8bc7556aac54778ddabb8e1e4205fef18c6d99d66a33e","git_blob_sha1":"c7c16afdaa51b9e92363cd4e70cec7d1acf4d2dc","mode":"100644"},"PRIOR_ATTEMPT_HISTORY.json":{"bytes":1122,"sha256":"33b7527a6aaac1e9a0e6a6b80403d5c1f679bffddd924005ae1568625c36d746","git_blob_sha1":"155f3f04490be495e27b7ceabd71ad8e168c3022","mode":"100644"},"PRELAUNCH_AUTHORITY.json":{"bytes":1718,"sha256":"787a68cbd5b1015a0d4d3ee982cbe0ecf8561d6319d1afab0e9eb329534fe64f","git_blob_sha1":"85a2b259587bc7b5fc4e86a627660a5bf4d55c6d","mode":"100644"},"PRELAUNCH_PUBLICATION.json":{"bytes":1187,"sha256":"f3bf17a905230df28e622327541ce478c0f6a50baded3c8dc7b7ae43a834d560","git_blob_sha1":"23943d45e49002c5f164526df41a627fde951cd6","mode":"100644"},"CURRENT_CLAIM_SNAPSHOT.json":{"bytes":516,"sha256":"ed8dbe7ab003f7175f621ec865a63d8ca488faf364a9611874840856053d24c3","git_blob_sha1":"dcbc86c11530534404e58368bf0791e563dfedd8","mode":"100644"},"RUNNER_DELTA.json":{"bytes":4981,"sha256":"b21f6939df20eba65ae6c84e2f5a7a4bd7bd717dd87e337a28da23473c29d493","git_blob_sha1":"af0c46c60cb09f3f6553ca14c6fb8a0ca5663eb1","mode":"100644"},"INPUT_BINDING_DELTA.json":{"bytes":6672,"sha256":"e1ca7b4c8c060b410eb5e34b4664f2a6c9f5dfd85c784c98c04a8cecc071197b","git_blob_sha1":"a37b562b714751893ed1c067c9411d8c7a14758b","mode":"100644"},"source/NormalSixteenHighBoundaryComplementaryEntry.lean":{"bytes":32016,"sha256":"2c87641a552a43334f43aecc0e41ade4ec5e75c3dc7c690fd97737dd699f5923","git_blob_sha1":"e5c77ba2ccc9c21fbb0c32de75b91c8a4e5a726f","mode":"100644"},"source/NormalSixteenHighBoundaryComplementaryEntryAudit.lean":{"bytes":77389,"sha256":"3006f5dd6aa8918fa98b7415a449922d1e5a09832a9bfd2a9ad53aba321822fa","git_blob_sha1":"c34134ff5dd7866b6f79b5f2aef00ca0cb04d637","mode":"100644"},"reference/PRIOR_SUCCESSFUL_AUDIT_RUNNER.py":{"bytes":15734,"sha256":"b245ec6b354cf88b0b8fb1b12a0960ea0a93639d22ce9096d3b88222b0b5a8ae","git_blob_sha1":"235f446413acf5e3fff2c2d6f627a9224c9e13fd","mode":"100644"},"reference/FAILED_LEAN_VERIFICATION.json":{"bytes":37616,"sha256":"97a78338571753d7d2333e9758e7bb7a7bf0cccee1c2fd2964f1ec132ef011a1","git_blob_sha1":"c21e12071e70ae8bbe3243b27686d5564680ad73","mode":"100644"},"reference/FAILURE_SCOPE.json":{"bytes":908,"sha256":"b7fe1041dc75f1da7c558779dda1cc1a4eaf614a30597147a23a1ecbd09e2499","git_blob_sha1":"d5ad966482fc67e3352a77381bc74ce71f1913a0","mode":"100644"},"reference/FAILURE_CUSTODY_READBACK.json":{"bytes":13201,"sha256":"ccc43d6611ae60b932e292a846f5f8405a4d58aa4a1cf07a3bf11c4618f26385","git_blob_sha1":"a710e0212afbf07f2c699efffec915ed7fd2219e","mode":"100644"},"reference/ROOT_SOURCE_REVIEW.json":{"bytes":6352,"sha256":"bb6a620cbb0c51422e98fc22a926440760a1bfa483d494fc899e8408c37fc75f","git_blob_sha1":"b64474f1baf7011277f44e054e1acbce18f84c90","mode":"100644"},"reference/ROOT_SOURCE_REVIEW_READBACK.json":{"bytes":2130,"sha256":"f3784745aa49394871757a0879f7c93f60152c13f64573b3ce6a63c82c65c25a","git_blob_sha1":"c3e7b4c8f5eb08894359255c2b2dc59e516b1eb9","mode":"100644"},"reference/01_compile.log":{"bytes":496,"sha256":"8ea949839f5b1549d0b268a2f459067458ba89cc121961aa71fdac7373801cf0","git_blob_sha1":"69c9c037f2fd4c8c207e83a333c81c7150098502","mode":"100644"},"reference/02_official_replay.log":{"bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","git_blob_sha1":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","mode":"100644"},"reference/03_literal_audit.log":{"bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","git_blob_sha1":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","mode":"100644"},"reference/01_compile.resource.json":{"bytes":137,"sha256":"bf04dc5474d021419e50f030878f915725289e328381dea049a4b0aeae113e81","git_blob_sha1":"2a143fb8ca170ef7f89101fc14b9809ac86c22ab","mode":"100644"},"reference/02_official_replay.resource.json":{"bytes":137,"sha256":"bf04dc5474d021419e50f030878f915725289e328381dea049a4b0aeae113e81","git_blob_sha1":"2a143fb8ca170ef7f89101fc14b9809ac86c22ab","mode":"100644"},"reference/03_literal_audit.resource.json":{"bytes":137,"sha256":"bf04dc5474d021419e50f030878f915725289e328381dea049a4b0aeae113e81","git_blob_sha1":"2a143fb8ca170ef7f89101fc14b9809ac86c22ab","mode":"100644"},"PROVENANCE.json":{"bytes":4632,"sha256":"6829925dd5ea98670705374dba70622285781969a83b43065288571044480d31","git_blob_sha1":"aea62b9ce278766e4ad229c1ffd7ca1f813797bf","mode":"100644"}}''')
def pin(path):
 p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as stream:
  for b in iter(lambda:stream.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
local=[]
for rel,want in expected.items():
 path=root/rel
 if pin(path)!=want:
  b=path.read_bytes()
  assert b.endswith(b'\n') and len(b)==want['bytes']+1 and hashlib.sha256(b[:-1]).hexdigest()==want['sha256'],rel
  before=pin(path);path.write_bytes(b[:-1]);local.append({'file':rel,'preimage':before,'current':want,'delta':'Remove one locally appended final LF; frozen proposal bytes unchanged.'})
 assert pin(path)==want,rel
(root/'LOCAL_MATERIALIZATION_OBSERVATIONS.json').write_text(json.dumps({'local_only_final_lf_corrections':local,'native_calls':0},indent=2)+'\n')
for rel in ['source/NormalSixteenHighBoundaryComplementaryEntry.lean','source/NormalSixteenHighBoundaryComplementaryEntryAudit.lean']:os.chmod(root/rel,0o444)
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
old=json.loads(Path('/workspace/scratch/root468-complementary-carry-alias-retry178/INPUT_BINDINGS.json').read_text())
assert inputs['objects']==old['objects'] and inputs['runtime_and_standard']==old['runtime_and_standard'] and inputs['search_path']==old['search_path']
assert len(inputs['objects'])==70 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==2
for x in inputs['objects']:
 assert stat.S_ISREG(Path(x['path']).lstat().st_mode) and pin(x['path'])==x['binding'],x['path']
 assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
for x in inputs['runtime_and_standard']:
 assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
 assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
for x in inputs['sources'].values():
 assert pin(x['path'])==x['binding'] and Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
reuse=inputs['reused_compiled_object']
assert stat.S_ISREG(Path(reuse['path']).lstat().st_mode) and pin(reuse['path'])==reuse['binding']
for x in inputs['saved_stage_evidence']:
 assert stat.S_ISREG(Path(x['path']).lstat().st_mode) and pin(x['path'])==x['binding'],x['path']
assert pin(root/'reference/FAILED_LEAN_VERIFICATION.json')==inputs['saved_report_binding']
tree=ast.parse((root/'verify_literal_audit_only.py').read_text())
stages=next(n.value for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='stages' for t in n.targets))
assert isinstance(stages,ast.List) and len(stages.elts)==1
stage=stages.elts[0];assert isinstance(stage,ast.Tuple) and stage.elts[2].value=='literal_audit'
calls=[n for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='Popen']
assert len(calls)==1
queries=ast.literal_eval(stage.elts[4])
assert len(queries)==3 and all(q.startswith('P196.Research.NormalSixteenHighBoundaryComplementaryEntryAudit.literal_') for q in queries)
assert not (root/'LEAN_VERIFICATION.json').exists() and not (root/'ACTIVATION_CONSUMED.json').exists()
receipt={'schema':1,'status':'PASS_CAP_PHYSICAL_MATERIALIZATION_ROOT_REVIEW_PENDING','input_bindings':pin(root/'INPUT_BINDINGS.json'),'runner':pin(root/'verify_literal_audit_only.py'),'reused_object':reuse['binding'],'reused_object_permissions':Path(reuse['path']).stat().st_mode&0o777,'object_whole_body_verified':True,'all_saved_stage_files_verified':True,'all_70_inputs_and_1476_runtime_and_2_sources_verified':True,'input_count':70,'standard_objects':1471,'runtime_components':5,'source_files':2,'saved_stage_files':6,'native_calls':0,'source_compile_calls':0,'official_replay_calls':0,'literal_audit_calls':0,'ast_single_literal_stage':True,'ast_query_names':queries,'local_packet_files':len(expected),'local_materialization_corrections':len(local),'current_object_unadmitted':True}
(root/'MATERIALIZATION_READBACK.json').write_text(json.dumps(receipt,indent=2)+'\n')
template=dict(receipt);template['status']='PENDING_ROOT_PHYSICAL_RESTORATION';template['root_review_complete']=False
(root/'RESTORATION_READBACK.json').write_text(json.dumps(template,indent=2)+'\n')
print(json.dumps(receipt))

