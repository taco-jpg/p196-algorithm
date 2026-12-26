from pathlib import Path
import hashlib,json,os,resource,subprocess,time
B=Path(__file__).resolve().parent;W=B/'work';P=B/'width31_marked_diagnostic_v2';P.mkdir(exist_ok=True)
assert not (P/'PREPARATION.json').exists()
module='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne'
raw=(W/(module.replace('.','/')+'.lean')).read_text();sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(raw.encode())=='d9f41c844a7630617339594f827bf74fd9d8e5c993b25898d4dc0cfa125681c7'
source="import Lean\n"+raw
for needle,tag in [('private theorem thirty_center_eleven_excluded','BEFORE_FIXED_CENTER'),('private theorem width_thirty_center_eleven_excluded','BEFORE_WIDTH_ADAPTER'),('theorem actual196_five_four_nine_width_thirty_one','BEFORE_ACTUAL')]:
 assert source.count(needle)==1;source=source.replace(needle,f'#eval IO.eprintln "WIDTH31:{tag}"\n\n'+needle)
for needle,tag in [('  have hFirst :=','FIRST_EXIT'),('  by_cases hL31 :','WIDTH_SPLIT'),('    have hExitTheta :','EXIT_THETA'),('    have hL30 :','WIDTH_THIRTY'),('    have hQ14 :','Q_FOURTEEN'),('    let S := nextColumns Q L\n    let Z := nextColumns S (L+1)\n    change carry S','SUCCESSOR_ROWS'),('    have hGeneric :=','GLOBAL_SMALL'),('    have hMirror14 :=','MIRROR_STEP'),('    exact width_thirty_center_eleven_excluded','FINAL_ADAPTER')]:
 assert source.count(needle)==1,needle
 indent=needle[:len(needle)-len(needle.lstrip())]
 source=source.replace(needle,indent+f'run_tac do liftIO (IO.eprintln "WIDTH31:{tag}")\n'+needle)
probe=P/'Marked.lean';probe.write_text(source);(P/'original.lean.txt').write_text(raw)
expected=json.loads((B/'EXPECTED_IMPORTS.json').read_text());records=json.loads((B/'RUN_PROGRESS.json').read_text())['module_records'];pins={}
for name,r in expected.items():
 for ext,k in [('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')]:
  if k in r:pins[str(W/(name.replace('.','/')+ext))]=r[k]
for name,r in records.items():
 if r['status']in ['PASS_LOCAL_FULL_TYPE_DIAGNOSTIC','REUSED_EXACT_R1_LOCAL_FULL2_DIAGNOSTIC']:
  for ext,k in [('.lean','source_sha256'),('.olean','object_sha256')]:pins[str(W/(name.replace('.','/')+ext))]=r[k]
def verify():
 for p,h in pins.items():assert sha(Path(p).read_bytes())==h,p
verify();R=Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime');lean=R/'toolchain/bin/lean'
assert sha(lean.read_bytes())=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
env=os.environ.copy();env.update(LEAN_PATH=str(W),LEAN_SYSROOT=str(R/'toolchain'),LEAN_NUM_THREADS='1',PATH=str(lean.parent)+os.pathsep+env.get('PATH',''))
def caps():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592));resource.setrlimit(resource.RLIMIT_CPU,(120,120))
cmd=[str(lean),'-DwarningAsError=true','-j1',str(probe)]
prep={'status':'MARKED_DIAGNOSTIC_ONLY_NO_OBJECT_NO_ACCEPTANCE','module':module,'source_sha256':sha(raw.encode()),'probe_sha256':sha(source.encode()),'input_pins':pins,'command':cmd,'memory_bytes':8589934592,'cpu_seconds':120,'wall_seconds':120,'threads':1,'old_native':0,'instrumentation':'Import Lean to expose diagnostic TacticM, plus three top-level stderr markers and nine proof-local stderr markers; original project imports, proof statements and tactics otherwise unchanged.'}
(P/'PREPARATION.json').write_text(json.dumps(prep,indent=2)+'\n');log=P/'marked.log';start=time.monotonic()
with log.open('wb')as out:
 p=subprocess.Popen(cmd,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=caps)
 try:code=p.wait(timeout=120)
 except subprocess.TimeoutExpired:p.kill();p.wait();code=124
verify();result={**prep,'status':'MARKED_DIAGNOSTIC_FINISHED_NO_ACCEPTANCE','exit_code':code,'seconds':time.monotonic()-start,'log_bytes':log.stat().st_size,'log_sha256':sha(log.read_bytes()),'children_peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'inputs_unchanged':True}
(P/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items()if k!='input_pins'}),flush=True)
