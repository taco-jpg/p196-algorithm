"""Recovery of interrupted unaccepted d7db source against accepted588; preserve prior run and reuse accepted bytes read-only."""
from pathlib import Path
import hashlib,importlib.util,json,os,re,shutil,sys
base=Path('/workspace/library-files/.p196-ffba-runtime39-private')
project=Path('/workspace/scratch/ffba608bf883')
accepted=base/'accepted588_original_annex'
work=base/'tail_zero_terminal_d7db_recovery59'
source=base/'root57/tail_zero_terminal_control/RootEightPhaseThirtyFiveZeroTerminalControl.lean'
module='P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveZeroTerminalControl'
wanted='d7dbfa58e3096bb3bc8b79da4769bfdcf5d611e4d60c4be8cdf1d0a91fb97cd1'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert not work.exists(),'Fresh original attempt required'
assert sha(source)==wanted
assert sha(base/'root57/tail_zero_terminal_control/root_peer.json')=='e22901a784dfec72b1adbde1f4a9aab140c1979d58ee35a61cac4bac91df26a0'
assert sha(accepted/'core588.json')=='175b0af650ec47437a7af684d0d6a331b67c1fb41c79aec7ba2ee71ec9480414'
assert sha(accepted/'accepted588_origins.json')=='c5f71e1a055f4786e93b44663ecb9c46d5ef4baeb88b2c1ad712c92e2fc6709b'
assert sha(accepted/'review.json')=='f6bcf1986dca95cbd50444cf24721b697525efd0bb178f89640994777fad6024'
core=json.loads((accepted/'core588.json').read_text())
rows={r['module']:r for r in core['pairs']}
origins={r['module']:r for r in json.loads((accepted/'accepted588_origins.json').read_text())}
assert len(rows)==len(origins)==588 and set(rows)==set(origins) and module not in rows
closure=set()
def visit(n):
 if not n.startswith('P196.') or n in closure:return
 r=rows[n];closure.add(n)
 for dep in r['imports']:visit(dep)
for n in re.findall(r'^import (\S+)',source.read_text(),re.M):visit(n)
work.mkdir()
context={'accepted_core_sha256':sha(accepted/'core588.json'),'count':588,
 'closure':sorted(closure),'accepted_compilations':0,'accepted_replays':0,
 'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT','cpu_slot':7,
 'source_sha256':wanted,'one_native_attempt_only':True}
(work/'accepted_context.json').write_text(json.dumps(context,indent=2)+'\n')
for n in sorted(closure):
 r=rows[n];o=origins[n]
 for ext,key,origin_key in [('.lean','source_sha256','source'),('.olean','object_sha256','object')]:
  origin=Path(o[origin_key]);target=work/(n.replace('.','/')+ext)
  assert o[key]==r[key] and sha(origin)==r[key]
  target.parent.mkdir(parents=True,exist_ok=True)
  # Reuse immutable accepted bytes without allocating another closure copy.
  if origin.stat().st_dev==work.stat().st_dev and not (origin.stat().st_mode & 0o222):
   os.link(origin,target)
   assert target.stat().st_ino==origin.stat().st_ino
  else:
   shutil.copyfile(origin,target);target.chmod(0o444)
  assert sha(target)==r[key] and not (target.stat().st_mode & 0o222)
target=work/(module.replace('.','/')+'.lean');target.parent.mkdir(parents=True,exist_ok=True)
shutil.copyfile(source,target);assert sha(target)==wanted;target.chmod(0o444)
builder=base/'continuation40/trusted_build.py'
assert sha(builder)=='28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00'
binding=base/'continuation40/runtime_binding.json'
assert sha(binding)=='fde0b6e598ef68297a32e2eda46392abb9f522718e72c0d842739486dc206ddd'
runtime=json.loads(binding.read_text())
assert 7 in os.sched_getaffinity(0)
os.environ['P196_BUILD_CPU_SLOT']='7';sys.argv=['build.py']
spec=importlib.util.spec_from_file_location('p196_tail_zero_terminal_d7db_57_original_builder',builder)
b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
b.ROOT=work;b.LEAN=Path(runtime['lean']);b.CHECKER=Path(runtime['checker'])
b.ENV=dict(os.environ,LEAN_PATH=str(work),LEAN_SYSROOT=runtime['lean_sysroot'],LEAN_NUM_THREADS='1')
assert sha(b.LEAN)==runtime['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(b.CHECKER)==runtime['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
print(json.dumps({'new_module':module,'closure':len(closure),'source_sha256':wanted,'accepted_compilations':0,'accepted_replays':0}),flush=True)
b.build(module)
latest=json.loads((work/'verification'/module.replace('.','_')/'latest.json').read_text())
receipt=Path(latest['receipt']);rec=json.loads(receipt.read_text())
assert rec['passed'] and rec['source_sha256']==wanted and rec['source_unchanged']
assert rec['axiom_audit_passed'] and set(rec['axioms'])=={'UniformCapLeftTailDynamics.PhaseThirtyFiveZeroTerminalControl.zero_phase36_phase38_control', 'UniformCapLeftTailDynamics.PhaseThirtyFiveZeroTerminalControl.zero_phase34_residual_control', 'UniformCapLeftTailDynamics.PhaseThirtyFiveZeroTerminalControl.zero_control_actual_ports', 'UniformCapLeftTailDynamics.PhaseThirtyFiveZeroTerminalControl.zero_local_terminal_trace'}
assert all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in rec['axioms'].values())
assert [x['name'] for x in rec['steps']]==['compile','official_kernel_replay'] and all(x['exit_code']==0 for x in rec['steps'])
for n in closure:
 for ext,key in [('.lean','source_sha256'),('.olean','object_sha256')]:assert sha(work/(n.replace('.','/')+ext))==rows[n][key]
obj=target.with_suffix('.olean');assert sha(obj)==rec['olean_sha256'];obj.chmod(0o444)
(work/'original_result.json').write_text(json.dumps({
 'status':'PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_4_IN_MODULE_AXIOM_AUDITS',
 'module':module,'source_sha256':wanted,'object_sha256':sha(obj),
 'receipt':str(receipt),'receipt_sha256':sha(receipt),'axioms':rec['axioms'],
 'accepted_context':context,'separate_imported_audit_claimed':False,'p196_decided':False},indent=2)+'\n')
