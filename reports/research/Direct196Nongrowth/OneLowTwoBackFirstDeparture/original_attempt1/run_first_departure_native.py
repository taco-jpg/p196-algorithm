import argparse,hashlib,importlib.util,json,os,pathlib,sys
root=pathlib.Path('/workspace/scratch/ab208c869d0b')
parser=argparse.ArgumentParser();parser.add_argument('--execute-local',action='store_true',required=True);parser.parse_args()
activation_path=root/'recovery/FIRST_DEPARTURE_ACTIVATION_1.json'
activation=json.loads(activation_path.read_bytes())
assert hashlib.sha256(activation_path.read_bytes()).hexdigest()=='238bbd40a0a8a11e2ad9ee20896fb3fe9b2018e8d1058190417a8dcf4614cd6d'
packet=root/'original_artifacts/generic_six_original_full/r91-mirrored-boundary-six-prepare/packet'
control=json.loads((packet/'control.json').read_bytes());helper=packet/'successor_gate.py'
assert hashlib.sha256(helper.read_bytes()).hexdigest()==activation['stage_helper_sha256']
spec=importlib.util.spec_from_file_location('unchanged_first_departure_stage_helper',helper);h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
assert h.NATIVE_PROCESSES==0 and h.LIMITS=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
output=pathlib.Path(activation['output']);assert not output.exists();(output/'evidence').mkdir(parents=True)
work=output/'work';foundation=packet/'work/P196/Foundations';reuse={}
for name,key in [('LychrelDigitSums.lean','source_sha256'),('LychrelDigitSums.olean','object_sha256'),('LychrelDigitSums.trace','trace_sha256')]:
 old=foundation/name;assert h.digest(old)==activation['foundation'][key]
 new=work/'P196/Foundations'/name;h.install(new,old.read_bytes())
 reuse['P196/Foundations/'+name]={'source':str(old),'destination':str(new),'bytes':new.stat().st_size,'sha256':h.digest(new)}
boundary=root/'research_cache/one_low_two_back_native/attempt2/work/P196/Direct196Nongrowth'
for name,key in [('OneLowTwoBackBoundary.lean','source'),('OneLowTwoBackBoundary.olean','object')]:
 old=boundary/name;assert h.digest(old)==activation['boundary'][key]['sha256']
 new=work/'P196/Direct196Nongrowth'/name;h.install(new,old.read_bytes())
 reuse['P196/Direct196Nongrowth/'+name]={'source':str(old),'destination':str(new),'bytes':new.stat().st_size,'sha256':h.digest(new)}
for dep in activation['additional_dependencies']:
 for suffix,key in [('.lean','source'),('.olean','object')]:
  old=pathlib.Path(dep['directory'])/(dep['name']+suffix);assert h.digest(old)==dep[key]['sha256']
  new=work/'P196/Direct196Nongrowth'/(dep['name']+suffix);h.install(new,old.read_bytes())
  reuse['P196/Direct196Nongrowth/'+new.name]={'source':str(old),'destination':str(new),'bytes':new.stat().st_size,'sha256':h.digest(new),'dependency_status':dep['status']}
src=root/'research_cache/first_departure_reduced';source=work/'P196/Direct196Nongrowth/OneLowTwoBackFirstDeparture.lean';obj=source.with_suffix('.olean');audit=output/'ImportedAudit.lean'
assert h.digest(src/'OneLowTwoBackFirstDeparture.lean')==activation['source']['sha256']
assert h.digest(src/'ImportedAudit.lean')==activation['audit']['sha256']
assert h.digest(src/'ENDPOINTS.json')==activation['endpoints']['sha256']
h.install(source,(src/'OneLowTwoBackFirstDeparture.lean').read_bytes());h.install(audit,(src/'ImportedAudit.lean').read_bytes())
h.install(output/'ACTIVATION.json',activation_path.read_bytes());h.install(output/'ENDPOINTS.json',(src/'ENDPOINTS.json').read_bytes())
h.save(output/'evidence/dependency-reuse.json',{'old_native':0,'files':reuse,'scope':'Foundation/Boundary/Nine accepted; Eight/Odd original3-pass exact copies, independent original admission pending; old5/native0'})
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
 names=activation['endpoint_names']
 assert [activation['module']+'.'+x['name'] for x in json.loads((output/'ENDPOINTS.json').read_bytes())]==names
 axioms=h.parse_axioms((output/'evidence/audit.log').read_text(),names)
except Exception as e:error=repr(e)
h.check_snapshots(snapshots);h.validate_runtime(args,control)
records=[json.loads(p.read_bytes()) for p in sorted((output/'evidence').glob('*.json')) if p.name in {'compile.json','replay.json','audit.json'}]
result={'schema':'p196-root-first-departure-original-v1','status':'PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' if error is None else 'FAILED','source_commit':activation['source_commit'],'activation_blob':'d5e011ec31883aac8c9ffdc819a0f3657f53b33c','source_sha256':h.digest(source),'audit_sha256':h.digest(audit),'old_native':0,'native_processes':h.NATIVE_PROCESSES,'stages':records,'axioms':axioms,'error':error,'github_run':None,'full_endpoints':2,'acceptance_credit':0}
h.save(output/'RESULT.json',result);print(json.dumps(result))
if error:
 for stage in ['compile','replay','audit']:
  p=output/'evidence'/(stage+'.log')
  if p.exists():print(p.read_text()[-16000:])
 sys.exit(1)
