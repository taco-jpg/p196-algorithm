from pathlib import Path
import hashlib,json,shutil
ROOT=Path('/workspace/scratch/ab208c869d0b')
BASE=Path('/tmp/serotine-direct-return-followups/swapped_r_return_diagnostic')
R1=BASE/'revisions/r1'
def pin(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def expected(r):return {k:r[k]for k in ['bytes','sha256']}
events=[]
def cp(src,dst,want):
 assert pin(src)==want,{'origin':str(src),'expected':want,'actual':pin(src)}
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():assert pin(dst)==want,str(dst)
 else:shutil.copyfile(src,dst)
 assert pin(dst)==want
 events.append({'origin':str(src),'restored':str(dst),**want,'method':'exact_copy'})
def ln(src,dst,want):
 assert pin(src)==want
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists() or dst.is_symlink():assert dst.is_symlink() and dst.resolve()==src.resolve()
 else:dst.symlink_to(src.resolve())
 assert pin(dst)==want
 events.append({'origin':str(src.resolve()),'restored':str(dst),**want,'method':'read_only_object_symlink'})
previous=json.loads((ROOT/'research_cache/swapped_r_nine_run/diagnostics/v1/PREPARATION.json').read_text())
for module,row in previous['imports'].items():
 for ext,item in row['files'].items():
  cp(Path(row['source_origin']).with_suffix(ext),Path(item['path']),expected(item))
source=ROOT/'research_cache/swapped_r_nine_run/ElevenSixFourteenSwappedRNineRun.lean.txt'
object_backup=ROOT/'research_cache/swapped_r_nine_run/diagnostics/audit_r2/ElevenSixFourteenSwappedRNineRun.olean'
source_dest=Path(previous['source']['path'])
cp(source,source_dest,{'bytes':51722,'sha256':'b152915a56d9e3a3963c3b0df4547edf98c01955965d82bb2538b5981dd16446'})
cp(object_backup,source_dest.with_suffix('.olean'),{'bytes':6917328,'sha256':'34753af4daf92e0df0f14f37eba809d1f07f67e82cb5e0b89b476b80ea31a776'})
p0=json.loads((BASE/'PREPARATION.json').read_text())
for module,row in p0['reused_imports'].items():
 for ext,f in row['files'].items():
  if ext=='.olean':ln(Path(f['origin']),Path(f['path']),expected(f))
  else:cp(Path(f['origin']),Path(f['path']),expected(f))
for i,t in enumerate(p0['new_targets_topological']):
 short=t['module'].split('.')[-1]
 cp(BASE/'new_targets'/f'{i:02d}-{short}.lean.txt',Path(t['source']['path']),expected(t['source']))
 cp(BASE/'new_targets'/f'{i:02d}-ImportedAudit.lean.txt',Path(t['audit']['path']),expected(t['audit']))
 assert pin(Path(t['metadata']['path']))==expected(t['metadata'])
p=json.loads((R1/'PREPARATION.json').read_text())
for module,row in p['reused_imports'].items():
 for ext,f in row['files'].items():
  if ext=='.olean':ln(Path(f['origin']),Path(f['path']),expected(f))
  else:cp(Path(f['origin']),Path(f['path']),expected(f))
for i,t in enumerate(p['new_targets_topological']):
 src=Path('/tmp/serotine-direct-return-followups/uniform_nine_run_r1/ElevenSixFourteenUniformNineRun.r1.lean.txt')if i==0 else Path(p0['new_targets_topological'][i]['source']['path'])
 cp(src,Path(t['source']['path']),expected(t['source']))
 cp(Path(p0['new_targets_topological'][i]['audit']['path']),Path(t['audit']['path']),expected(t['audit']))
 cp(Path(p0['new_targets_topological'][i]['metadata']['path']),Path(t['metadata']['path']),expected(t['metadata']))
 assert not Path(t['source']['path']).with_suffix('.olean').exists()
assert pin(R1/'PREPARATION.json')=={'bytes':55496,'sha256':'3bff7daf9945a5a94765bf6b954f0e7575ef0450d59f3e2688e4ca35d4e3c0aa'}
assert pin(R1/'run_diagnostic.py')=={'bytes':5253,'sha256':'d88620ef68a142117b241c26ce02c31989928fab9881e3b28526eb5b24582ddb'}
assert not(R1/'RESULT.json').exists()
report={'status':'EXACT_PRE_OUTAGE_TREES_RESTORED_NO_NATIVE','events':events,
 'original_swapped_object':pin(object_backup),'recovered_swapped_object':pin(source_dest.with_suffix('.olean')),
 'old_native_executions':0,'recovery_compilations':0,'recovery_replays':0,
 'accepted_dependency_rebuilds':0,'new_target_processes_started':0,'canonical_acceptance_claim':False,
 'r1_preparation':pin(R1/'PREPARATION.json'),'runner':pin(R1/'run_diagnostic.py')}
(BASE/'recovery/RECOVERY.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'file_operations':len(events),'r1_preparation':report['r1_preparation'],'runner':report['runner'],'old_native':0,'new_native_started':0},indent=2))
