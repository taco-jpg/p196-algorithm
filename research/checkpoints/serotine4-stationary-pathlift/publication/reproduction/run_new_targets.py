from pathlib import Path
import importlib.util,json,hashlib,os,sys,shutil,re,traceback

ROOT=Path(__file__).resolve().parent
GATE=ROOT/'evidence/original_d13_gate.py'
sha=lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(GATE)=='03f52a5d38d67f7a3a090a33a768d691238b4abed164cae2b7f263858e96ebd8'
spec=importlib.util.spec_from_file_location('original_gate',GATE)
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
out=ROOT/'evidence/attempt01'
assert not out.exists()
out.mkdir(parents=True)
payload=out/'payload'
(payload/'sources').mkdir(parents=True)
(payload/'lib').mkdir(parents=True)
dependencies={
 'P196.UniformSixRelaxationProbe.StationaryTripleCycle':('cef26be5d5ddd9430bff5b48c74fa9695f33dceb5589ea63e0f2cadc769a8240','d3f77a72816dbfafbf3dc425d39dc3213a2a7b863300aae8dfa1512c517940ba'),
 'P196.UniformSixRelaxationProbe.StationaryTripleProjection':('6416105e56316c14f0a2c14c8688c9e19a06d0d475a302fa2e09252a0968e78a','45a47693288a9ebbf661b67f53c8546dc10c102f3bf9f7c5dd27339835a6310a')}
selected={
 'P196.UniformSixRelaxationProbe.StationaryTriplePathLift':('4a03c56ad091cf78e7be50bf4ba04a83755e22f092f5b57679297cbaeab3b91e',['step_replace_target','functional_edge_lift','functional_edge_lift_iff','filters_replace','functional_certificate_lift','functional_certificate_lift_iff']),
 'P196.UniformSixRelaxationProbe.StationaryTripleFiniteLift':('65e0d2b89a5e52c8d4e81aae96ee8f63f36dc07cebe409c8cede4b5921eeb371',['finite_edge_lift_to','finite_edge_lift','finite_edge_lift_iff','finite_certificate_lift'])}
c={'modules':{},'targets':{},'target_order':list(selected),'files':{}}
for name,(source_hash,object_hash) in dependencies.items():
 rel=Path(*name.split('.'))
 b={'source':'sources/'+str(rel.with_suffix('.lean')),'object':'lib/'+str(rel.with_suffix('.olean')),'source_sha256':source_hash,'object_sha256':object_hash,'new_compilation':False}
 for k,h,ext in [('source',source_hash,'.lean'),('object',object_hash,'.olean')]:
  src=ROOT/rel.with_suffix(ext);assert sha(src)==h
  dst=payload/b[k];dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst);dst.chmod(0o444)
  c['files'][b[k]]={'sha256':h,'bytes':dst.stat().st_size}
 b['imports']=g.imports((payload/b['source']).read_bytes());c['modules'][name]=b
ready=set(dependencies)
for name,(source_hash,endpoints) in selected.items():
 rel=Path(*name.split('.'));src=ROOT/rel.with_suffix('.lean');assert sha(src)==source_hash
 text=src.read_text()
 assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|run_cmd|run_elab|run_meta|addDecl|implemented_by|unsafe)\b',text)
 assert not re.search(r'#eval|@\[extern\]|set_option\s+debug\.',text)
 b={'source':'sources/'+str(rel.with_suffix('.lean')),'object':'lib/'+str(rel.with_suffix('.olean')),'source_sha256':source_hash,'imports':g.imports(src.read_bytes()),'new_compilation':True,'endpoints':[name.removeprefix('P196.')+'.'+e for e in endpoints]}
 assert all(i in ready for i in b['imports'] if i.startswith('P196.'))
 dst=payload/b['source'];dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst);dst.chmod(0o444)
 c['files'][b['source']]={'sha256':source_hash,'bytes':dst.stat().st_size}
 c['targets'][name]=b;ready.add(name)
compiler=Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean')
checker=Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker')
assert sha(compiler)==g.COMPILER_SHA
assert sha(checker)==g.CHECKER_SHA
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=str(payload/'lib')+os.pathsep+str(compiler.parent.parent/'lib/lean'),LEAN_SYSROOT=str(compiler.parent.parent))
receipt=out/'strict-object-verification.json'
record={'status':'running','source_commit':sys.argv[1],'source_scope':'Two new stationary coherence modules only; canonical main verification is separate.','actions':[],'targets':{},'completed_targets':[],'dependency_compilation':False,'dependency_replays_repeated':False,'old_receipts_rebound':False,'compiler_sha256':sha(compiler),'checker_sha256':sha(checker),'checker_source_commit':g.CHECKER_COMMIT,'unchanged_gate_sha256':sha(GATE),'wrapper_sha256':sha(__file__),'dependencies':c['modules'],'targets_bound':c['targets']}
g.atomic(out/'plan.json',c);g.atomic(receipt,record)
generated={}
def check_inputs():
 assert sha(GATE)==record['unchanged_gate_sha256']
 assert sha(compiler)==record['compiler_sha256'] and sha(checker)==record['checker_sha256']
 for name,(h,_) in dependencies.items():assert sha(ROOT/Path(*name.split('.')).with_suffix('.lean'))==h
 for name,(h,_) in selected.items():assert sha(ROOT/Path(*name.split('.')).with_suffix('.lean'))==h
 g.verify_input_files(c,payload,generated)
try:
 check_inputs()
 g.run_targets(c,out,payload,compiler,checker,env,receipt,record,generated,check_inputs)
 check_inputs();record['status']='passed';record['strict_objects_and_replayed_objects_identical']=True
except BaseException as e:
 record['status']='failed';record['error']=repr(e);record['traceback']=traceback.format_exc();raise
finally:g.atomic(receipt,record)
print(json.dumps({'status':record['status'],'completed_targets':record['completed_targets'],'receipt_sha256':sha(receipt)}))
