from pathlib import Path,PurePosixPath
import sys,json,zipfile,hashlib
cfg=json.load(sys.stdin);root=Path('/tmp/p196_publication_even_strict_hosted01');zp=root/'P196_NeutralEvenStrict_Hosted01_51693297155.zip';H=lambda b:hashlib.sha256(b).hexdigest();zb=zp.read_bytes();assert len(zb)==583871 and H(zb)=='2629c4d6c8dc4f7cff078c622349df9ced63fe8fe94dc565c2c28b0c4299a23e'
z=zipfile.ZipFile(zp);names=z.namelist();assert len(names)==len(set(names))==146
members={}
for n in names:
 pn=PurePosixPath(n);assert not pn.is_absolute() and '..' not in pn.parts
 b=z.read(n);members[n]={'sha256':H(b),'bytes':len(b)};p=root/'extracted'/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
R=lambda n:json.loads(z.read(n));r=R('verification.json');w=R('wrapper_receipt.json');i=R('inputs.json');c=R('input_check.json');target='P196.NeutralNineLeftOpening.Prefix17413EvenStrict';head='c2b91a7e6c25b9656b36deb4b7f4fa1bd7953c95'
assert r['source_commit']==head and c['head']==head
assert r['requested_build_modules']==i['target_modules']==[target]
assert H(z.read('inputs.json'))=='3b3f60408a8de52efff3544305b3e678559835b54e07682840aee8eaa134e1b7'
assert c['status']=='INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION' and c['module_count']==128
assert i['source_closure']==c['modules'] and len(i['source_closure'])==128
assert r['phases']['rules']['status']=='passed' and r['phases']['build']['status']=='failed'
assert r['phases']['build']['returncode']==1 and 'kernel_replay' not in r['phases'] and 'axioms' not in r['phases']
assert w['status']=='NOT_ACCEPTED' and w['exit_code']==1 and not w['objects'][target]['object_exists']
assert w['official_report_sha256']==members['verification.json']['sha256']=='7712db857991694c77056e4d31db86804851d9018ec6103116dace8af09a7687'
assert w['log_sha256']==members['verification.log']['sha256']=='e742b61e2600e33ef32893f8fab2f44ab8c33b7c4a65a6423f6a917784c5ecf4'
assert i['unchanged_policy_sha256']==c['policy_sha256']==cfg['policy_pins']
sources={}
for m,v in i['source_closure'].items():
 b=z.read('source/'+v['path']);assert H(b)==v['sha256']==r['source_modules_sha256'][m];sources[m]={'path':v['path'],'sha256':H(b),'bytes':len(b)}
for m,v in cfg['parents'].items():assert sources[m]['sha256']==v['sha256'] and sources[m]['path']==v['path']
assert len(cfg['parents'])==127 and sources[target]['sha256']=='531bf03eb276292073e7ef014161466a30bfe605327210725f319ce94d98043b'
assert not any(n.endswith('.olean') for n in names)
job=cfg['job'].encode();assert H(job)=='550ea4986d67283548d16f4ce96feaaf8119333b0e6ab9f58695a04c084dfe53';(root/'job.log').write_bytes(job)
intake={'schema':'p196-even-strict-hosted01-actual-byte-intake-v1','status':'ACTUAL_FAILURE_BYTES_VERIFIED_NOT_MATHEMATICAL_ACCEPTANCE','head':head,'run_id':51693297155,'job_id':159796746621,'seconds':w['seconds'],'artifact':{'id':17812355736,'file_id':'file_0000000076f891f5a6222ce6048070f5','file_name':zp.name,'sha256':H(zb),'bytes':len(zb),'members':len(names)},'all_member_bytes_verified':146,'source_pins_verified':128,'unchanged_actual_parent_sources':127,'target_object_exists':False,'official_replay_reached':False,'endpoint_audit_phase_reached':False,'rules':'passed','build':'failed','original_report':members['verification.json'],'original_log':members['verification.log'],'wrapper':members['wrapper_receipt.json'],'original_job_sha256':H(job),'primary_error':'Unknown tactic at line265 by_contra; strict inequality remains unsolved','source_sha256':sources[target]['sha256'],'failed_build_sorryAx_prints_not_acceptance':True,'original_download_count':1,'compiler_or_query_repeated':False}
for name,obj in [('ACTUAL_BYTE_INTAKE.json',intake),('MEMBER_SHA256.json',members),('SOURCE_BINDINGS.json',sources)]: (root/name).write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'intake':intake,'saved_files':{n:{'sha256':H((root/n).read_bytes()),'bytes':(root/n).stat().st_size} for n in ['ACTUAL_BYTE_INTAKE.json','MEMBER_SHA256.json','SOURCE_BINDINGS.json']}}))
