import argparse,hashlib,importlib.util,json,os,pathlib,sys
root=pathlib.Path('/workspace/scratch/ab208c869d0b')
parser=argparse.ArgumentParser();parser.add_argument('--execute-local',action='store_true',required=True);parser.parse_args()
activation_path=root/'recovery/ONE_LOW_TWO_BACK_ACTIVATION.json'
activation=json.loads(activation_path.read_bytes())
assert hashlib.sha256(activation_path.read_bytes()).hexdigest()=='e3c17f9f7820d4f07a6fac74408b55a09ec002eb84e859c1a34034ee467cc3d8'
packet=root/'original_artifacts/generic_six_original_full/r91-mirrored-boundary-six-prepare/packet'
control=json.loads((packet/'control.json').read_bytes());helper=packet/'successor_gate.py'
assert hashlib.sha256(helper.read_bytes()).hexdigest()==activation['stage_helper_sha256']
spec=importlib.util.spec_from_file_location('unchanged_one_low_two_back_helper',helper);h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
assert h.NATIVE_PROCESSES==0 and h.LIMITS=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
output=pathlib.Path(activation['output']);assert not output.exists();(output/'evidence').mkdir(parents=True)
work=output/'work';foundation=packet/'work/P196/Foundations';reuse={}
for name,key in [('LychrelDigitSums.lean','source_sha256'),('LychrelDigitSums.olean','object_sha256'),('LychrelDigitSums.trace','trace_sha256')]:
 old=foundation/name;assert h.digest(old)==activation['foundation'][key]
 new=work/'P196/Foundations'/name;h.install(new,old.read_bytes())
 reuse[name]={'source':str(old),'destination':str(new),'bytes':new.stat().st_size,'sha256':h.digest(new)}
src=root/'new_sources/one_low_two_back';source=work/'P196/Direct196Nongrowth/OneLowTwoBackBoundary.lean';obj=source.with_suffix('.olean');audit=output/'ImportedAudit.lean'
assert h.digest(src/'OneLowTwoBackBoundary.lean.txt')==activation['source']['sha256'];assert h.digest(src/'ImportedAudit.lean.txt')==activation['audit']['sha256']
h.install(source,(src/'OneLowTwoBackBoundary.lean.txt').read_bytes());h.install(audit,(src/'ImportedAudit.lean.txt').read_bytes())
h.install(output/'ACTIVATION.json',activation_path.read_bytes());h.install(output/'ENDPOINTS.json',(src/'ENDPOINTS.json').read_bytes())
h.save(output/'evidence/dependency-reuse.json',{'old_native':0,'files':reuse,'scope':'Exact previously accepted Foundation copies only'})
args=argparse.Namespace(output=output,compiler=root/'runtime_recovery/runtime36/lean4/bin/lean',checker=root/'runtime_recovery/runtime36/checker/.lake/build/bin/lean4checker',runtime_receipt=root/'original_artifacts/actual20_r1_original_full/runtime-provenance/export_receipt.json')
h.validate_runtime(args,control)
assert json.loads((root/'runtime_recovery/replacement36/RESTORATION.json').read_bytes())['status']=='PASS_ALL_RUNTIME_BYTES'
snapshots={str(p):h.digest(p) for p in [source,audit,helper,activation_path,output/'ACTIVATION.json',output/'ENDPOINTS.json',output/'evidence/dependency-reuse.json',args.compiler,args.checker,args.runtime_receipt,args.runtime_receipt.parent/'runtime_manifest.json']}
for item in reuse.values():snapshots[item['destination']]=item['sha256']
env=dict(os.environ,PATH=str(args.compiler.parent)+os.pathsep+os.environ.get('PATH',''),LEAN_PATH=str(work),LEAN_NUM_THREADS='1');os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
stages=[('compile',[str(args.compiler),'-DwarningAsError=true','-j1','-o',str(obj),str(source)]),('replay',[str(args.checker),activation['module']]),('audit',[str(args.compiler),'-DwarningAsError=true','-j1',str(audit)])]
error=None;axioms=None
try:
 for stage,command in stages:h.run_stage(stage,command,work,args,env,source,obj,audit,snapshots)
 names=[activation['module']+'.'+x['name'] for x in json.loads((output/'ENDPOINTS.json').read_bytes())]
 axioms=h.parse_axioms((output/'evidence/audit.log').read_text(),names)
except Exception as e:error=repr(e)
h.check_snapshots(snapshots);h.validate_runtime(args,control)
actual_records=[json.loads(p.read_bytes()) for p in sorted((output/'evidence').glob('*.json')) if p.name in {'compile.json','replay.json','audit.json'}]
result={'schema':'p196-root-one-low-two-back-original-native-v1','status':'PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' if error is None else 'FAILED','source_commit':activation['source_commit'],'activation_blob':'73b9f719788cb513cb3e8aa7154a8406b6cdde2f','source_sha256':h.digest(source),'audit_sha256':h.digest(audit),'old_native':0,'native_processes':h.NATIVE_PROCESSES,'stages':actual_records,'axioms':axioms,'error':error,'github_run':None,'full_endpoints':6,'acceptance_credit':0}
h.save(output/'RESULT.json',result);print(json.dumps(result))
if error:
 for stage in ['compile','replay','audit']:
  p=output/'evidence'/(stage+'.log')
  if p.exists():print(p.read_text()[-16000:])
