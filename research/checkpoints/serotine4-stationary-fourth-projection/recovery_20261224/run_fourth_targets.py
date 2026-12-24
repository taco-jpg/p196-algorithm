from pathlib import Path
import importlib.util,json,hashlib,os,sys,shutil,re,traceback

ROOT=Path(__file__).resolve().parent
GATE=ROOT/'evidence/original_d13_gate.py'
sha=lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(GATE)=='03f52a5d38d67f7a3a090a33a768d691238b4abed164cae2b7f263858e96ebd8'
spec=importlib.util.spec_from_file_location('original_gate',GATE)
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
intake_path=ROOT/'fourth_evidence/dependencies/intake.json'
assert sha(intake_path)=='4d5c5d6bb9cebf3bb3ca22f0d4954f8d297628db958b3fb949df04f72559236a'
intake=json.loads(intake_path.read_text())
assert intake['status']=='COMPLETE_EXACT_ACCEPTED_DEPENDENCY_INTAKE' and not intake['missing']
out=ROOT/'fourth_evidence/attempt01'
assert not out.exists()
out.mkdir(parents=True)
payload=out/'payload'
(payload/'sources').mkdir(parents=True)
(payload/'lib').mkdir(parents=True)
selected={
 'P196.UniformSixRelaxationProbe.StationaryFourthScalar':('46af94a1da280ebb4961300c957083cac9fb9bd4ad171074151ca2e5719779f5',['ports_of_domain','ports_iff_domain']),
 'P196.UniformSixRelaxationProbe.StationaryFourthProjection':('abcba689eb9a8b1c18409e3addf58793c0b57392b4b372ffb1d1d4f8d4bf632b',['four_tail_projection_iff']),
 'P196.UniformSixRelaxationProbe.StationaryFourthStream':('cd8c2636f8a8785ecf19bd21e27bc2524c0318b4e0f6455c05ff97bd80356d8b',['coherent_fourth_iff_projected','fields_projected_fourth_up_to','first228_projected_fourth_up_to'])}
c={'modules':{},'targets':{},'target_order':list(selected),'files':{}}
for name,old in intake['modules'].items():
 rel=Path(*name.split('.'))
 b={'source':'sources/'+str(rel.with_suffix('.lean')),'object':'lib/'+str(rel.with_suffix('.olean')),'source_sha256':old['source_sha256'],'object_sha256':old['object_sha256'],'new_compilation':False,'original_acceptance':old.get('origin',old.get('status','EXACT_ACCEPTED_PAIR_REUSED'))}
 for k,ext in [('source','.lean'),('object','.olean')]:
  src=ROOT/rel.with_suffix(ext);assert sha(src)==b[k+'_sha256']
  dst=payload/b[k];dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst);dst.chmod(0o444)
  c['files'][b[k]]={'sha256':b[k+'_sha256'],'bytes':dst.stat().st_size}
 b['imports']=g.imports((payload/b['source']).read_bytes())
 assert b['imports']==old['imports'],name
 c['modules'][name]=b
ready=set(c['modules'])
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
record={'status':'running','source_commit':sys.argv[1],'source_scope':'Three new exact fourth-transition modules only; canonical main verification is separate.','actions':[],'targets':{},'completed_targets':[],'dependency_compilation':False,'dependency_replays_repeated':False,'old_receipts_rebound':False,'compiler_sha256':sha(compiler),'checker_sha256':sha(checker),'checker_source_commit':g.CHECKER_COMMIT,'unchanged_gate_sha256':sha(GATE),'wrapper_sha256':sha(__file__),'dependency_intake_sha256':sha(intake_path),'dependencies':c['modules'],'targets_bound':c['targets'],'historical_raw_receipt_archival_gaps':'Preserved as recorded in original_author_pair_recovery.json; no fresh original-dependency replay is claimed.'}
assert sys.argv[1]=='d32a08afe08c6194efec922c26955c2fe84fcd9c'
g.atomic(out/'plan.json',c);g.atomic(receipt,record)
generated={}
def check_inputs():
 assert sha(GATE)==record['unchanged_gate_sha256']
 assert sha(compiler)==record['compiler_sha256'] and sha(checker)==record['checker_sha256']
 assert sha(intake_path)==record['dependency_intake_sha256']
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
