from pathlib import Path
import hashlib,json,re,zipfile

P=Path(__file__).resolve().parent
E=P/'extracted'
checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def check(name,value):
    checks.append({'check':name,'pass':bool(value)})
    if not value:raise AssertionError(name)
def read(n):return json.loads((E/n).read_text())
archive=(P/'original_artifact.zip').read_bytes()
check('exact original archive',len(archive)==18823554 and sha(archive)=='38f4cdf4a36b94c9f062a437fb963111f6a713ebfbbee078bb168251b71bfb1a')
with zipfile.ZipFile(P/'original_artifact.zip') as z:
    infos=z.infolist();names=[x.filename for x in infos]
    check('original115 unique safe members',len(infos)==115 and len(set(names))==115 and all(not n.startswith('/') and '..' not in Path(n).parts for n in names))
    check('complete original CRC',z.testzip() is None)
    for n in names:check('exact original member '+n,(E/n).read_bytes()==z.read(n))
r=read('result.json');s=read('01-compile.json');before=read('before-bindings.json');after=read('after-bindings.json');d=read('dependency-bindings.json')
module='P196.K1WindowRetention.LengthTransport'
check('actual source carrier',r['carrier_commit']=='ba6b9eaffefaf09db30f087f1bfc8e9321a3922d')
check('actual allocation attempt1',r['allocation']=='github-actions:51688138269:1')
check('failed compile only',r['status']=='FAILED_OR_INCOMPLETE' and r['stages']==r['native_processes_started']==1 and len(r['stage_receipts'])==1)
check('actual strict flags',s['command'][1:6]==['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true'])
check('actual target output',s['command'][6:]==['-o','P196/K1WindowRetention/LengthTransport.olean','P196/K1WindowRetention/LengthTransport.lean'])
check('actual exit and time',s['exit_code']==1 and not s['timed_out'] and abs(s['seconds']-0.768152795)<1e-10)
check('receipt exact',sha((E/'01-compile.json').read_bytes())=='d9e2ad3ec023bab40603cf1086c31a73575c05f587bbe79087f4e0c0902289b2')
log=(E/'logs/01-compile.log').read_bytes()
check('actual log identity',sha(log)=='cfdc34e3d2fccea14f8dc60f4af9d0e161c2ebf62f00edb15fe84da53b7235ab')
check('exact three original errors',re.findall(r'LengthTransport\.lean:(\d+):(\d+): error: unsolved goals',log.decode())==[('152','67'),('207','60'),('195','61')])
check('no target acceptance',r['target_object_sha256'] is None and r['imported_axioms'] is None and module not in after['objects'])
check('no target object or later stages',not (E/'objects/P196/K1WindowRetention/LengthTransport.olean').exists() and not any((E/n).exists() for n in ['02-replay.json','03-imported-audit.json','length4-acceptance.json','axiom-audit.json']))
check('all input bindings unchanged',before==after)
check('seven accepted pairs only',len(after['objects'])==7 and after['objects']==d['objects'] and set(d['sources'])==set(d['objects']))
check('zero prior native',r['dependency_compilations']==r['dependency_replays']==d['dependency_compilations']==d['dependency_replays']==0)
check('original loaded predecessor',r['predecessor']['run_id']==51680732175 and r['predecessor']['accepted_serotine_event']==4806)
check('frozen original source',after['sources'][module]=='eaa69dfbbdfe9085bf2e6defbca82900ca777cb6305f31d9fdd5fe48cde144fa')
check('original full executed audit',after['audit_sha256']=='4e395c0a63cf7376210a2451d2cce16356c7e2edf3e5b752ebd7fe6a4d21de31')
check('actual owner fence',r['verification_owner']==88 and r['verification_fence']==2 and r['owner_assignment_event']==5045)
check('raw job fully retained',len((P/'RAW_JOB_LOG.txt').read_bytes())==81699 and len((P/'RAW_JOB_LOG.txt').read_text())==81653 and sha((P/'RAW_JOB_LOG.txt').read_bytes())=='957c6891c1f4576db74c8fad4d68663e183c52e29cb8719024f7c47b79b9e443')
ind=json.loads((P/'INDEPENDENT_FAILURE_REVIEW.json').read_text())
check('independent original review exact',sha((P/'INDEPENDENT_FAILURE_REVIEW.json').read_bytes())=='bfa28419e30f9a9d6f9ec2e11a76d5ede491385f886bb707a1486d0d2c81ba80')
check('still unresolved',r['original_decimal_196_status']=='UNDECIDED' and r['canonical_integration'] is False)
review={'status':'PASS_ROOT_GENUINE_FAILURE_INTAKE','source_commit':r['carrier_commit'],'run_id':51688138269,'job_id':159779689120,'artifact_id':17810360874,'checks_passed':len(checks),'checks':checks,'compile_receipt_sha256':sha((E/'01-compile.json').read_bytes()),'compile_log_sha256':sha(log),'native_compile_processes':1,'native_checker_processes':0,'native_audit_processes':0,'accepted_target_endpoints':0,'accepted_lane_total':86,'error_locations':[152,207,195],'failure_classification':'Three unsolved goals in two private proof helpers. The compiler recovery sorryAx reports are failure diagnostics; no source placeholder or partial acceptance.','root_cumulative_accounting':{'lean_processes':7,'official_checker_processes':2,'finite_workflows':5,'prior_dependency_native_processes':0,'main_mutations':0},'original_decimal_196_status':'UNDECIDED'}
(P/'ROOT_FAILURE_REVIEW.json').write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({k:v for k,v in review.items() if k!='checks'},indent=2))
