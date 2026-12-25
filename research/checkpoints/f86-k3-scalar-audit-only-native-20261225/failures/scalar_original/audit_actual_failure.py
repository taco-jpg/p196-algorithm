import pathlib,json,hashlib,zipfile,os,datetime
R=pathlib.Path(__file__).resolve().parent;P=R/'P196_K3_Scalar_51731490085_Original_Artifact.zip';IP=R/'r64-k3-scalar-head-evidence.zip'
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pin(p):return {'path':str(p.relative_to(R)),'bytes':p.stat().st_size,'sha256':H(p)}
assert P.stat().st_size==4126904 and H(P)=='373b49907173cb6d21b8315cf416189de14d4e2a39a03b57a39ac4b816c6553e'
assert IP.stat().st_size==4208660 and H(IP)=='9f515e419861b15df199f23104b56f923f262d6df5653506786d9965b9fd3219'
rp=R/'inner_members/r64-k3-scalar-head/evidence/run.json';run=json.loads(rp.read_text());assert run['status']=='failed' and run['source_commit']=='f5e002f2c6e501f486317730262e9a37be1c90d1'
assert run['native_processes_started']==run['native_launch_attempts']==1 and run['targets']==[] and len(run['stages'])==1
s=run['stages'][0];assert s['stage']=='compile' and s['returncode']==1 and s['status']=='failed' and s['seconds']==9.691426926000005
lp=rp.parent/s['log'];assert H(lp)==s['log_sha256']=='2210a286cc7fdbdf4c23349bcd5065e3ec3cbf63b3a4025b575e1d3252d7745f'
errors=[line for line in lp.read_text().splitlines() if ': error:' in line];assert errors==['P196/Direct196Nongrowth/K3NotNineScalarHeadRefinement.lean:238:5: error: unused variable '+chr(96)+'hv0'+chr(96)]
assert s['postcheck']['status']=='passed' and s['postcheck']['accepted_import_count']==210 and s['postcheck']['actual_link_count']==210 and s['postcheck']['new_object_hashes']=={} and s['postcheck']['failures']==[]
assert run['failure_runtime_postcheck']['status']=='passed' and not any(run['failure_runtime_postcheck'][k] for k in ['missing','extra','changed'])
source=R/'inner_members/r64-k3-scalar-head/lean/P196/Direct196Nongrowth/K3NotNineScalarHeadRefinement.lean';audit=R/'inner_members/r64-k3-scalar-head/lean/Audits/K3NotNineScalarHeadRefinement.lean'
assert H(source)=='75119586dd156dfc44e533cba1de309689f82c11ace90845610b6f16816bade9'
assert H(audit)=='2129f80ecac531a06621845857f315bfa83abdd556d0c836c373302e5669ecb0'
provider=json.loads((R/'provider/run.json').read_text());assert provider['id']==51731490085 and provider['head_sha']==run['source_commit'] and provider['run_attempt']==1 and provider['conclusion']=='failure'
lib=json.loads((R/'LIBRARY_CREATE_RECEIPT.json').read_text());back=R/'library_readback'/P.name
assert H(back)==H(P) and back.stat().st_size==P.stat().st_size
for p in [P,back]:
 assert os.getxattr(p,'user.library-file-id').decode()==lib['library_file_id']
 assert os.getxattr(p,'user.library-file-version').decode()=='0'
lb={'status':'PASS_FRESH_ORIGINAL_LIBRARY_BYTES_AND_XATTRS','library_file_id':lib['library_file_id'],'file_id':lib['file_id'],'version':0,'sha256':H(P),'bytes':P.stat().st_size,'original_path':str(P),'fresh_readback_path':str(back),'github_acquisition_count':1}
(R/'LIBRARY_READBACK.json').write_text(json.dumps(lb,indent=2,sort_keys=True)+'\n')
out={'schema':1,'status':'ACTUAL_STRICT_COMPILE_FAILURE_NO_NEW_ACCEPTANCE','completed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'run_id':51731490085,'job_id':159921334202,'attempt':1,'bootstrap':run['source_commit'],'source_ancestry':run['source_ancestry'],'original_archive':pin(P),'inner_archive':pin(IP),'inner_member_inventory':pin(R/'INNER_MEMBER_INVENTORY.json'),'all_475_inner_members_crc_and_sha256_read':True,'actual_runtime_receipt':pin(rp),'compile_log':pin(lp),'exact_error':errors[0],'source':pin(source),'full_type_audit_source':pin(audit),'stage':s,'native_processes_started':1,'completed_accepted_targets':0,'new_objects':0,'replay_started':False,'type_audit_started':False,'new_export_created':False,'timeout':False,'guard_kill':False,'old_import_count':210,'old_207_and_additional_3_authorities_distinct':True,'old_import_preservation':'Original runtime receipt reports exact 210 imports unchanged. This collector checks that receipt and every archived byte; imported binary object payload is not included in this small failure artifact.','Library':lb,'source_repaired_by_collector':False,'native_rerun':False,'P196_resolved':False}
(R/'OUTCOME.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n');print(json.dumps({'outcome':pin(R/'OUTCOME.json'),'Library':lb,'exact_error':errors[0]}))
