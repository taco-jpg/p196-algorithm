#!/usr/bin/env python3
"""Restore the accepted pilot and frozen sources; no proof invocation."""
import hashlib, importlib.util, json, os, stat, zipfile
from pathlib import Path, PurePosixPath
ROOT=Path('/workspace/scratch/41adaf5a294f');D=ROOT/'post_v13_defect_delta'
OUT=D/'first_pattern19463_instances';BASE=D/'local_lean';P=Path(__file__).resolve().parent
def need(x,m):
 if not x:raise RuntimeError(m)
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def exact(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():need(p.is_file() and not p.is_symlink() and p.read_bytes()==b,'Existing bytes differ: '+str(p));return
 with p.open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
def main():
 need(__debug__ and os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1','First hosted attempt only')
 dispatch=json.loads((P/'dispatch.json').read_text())
 need(sha(P/'plan.json')==dispatch['plan_sha256'],'Plan changed')
 plan=json.loads((P/'plan.json').read_text())
 for name,pin in plan['files'].items():
  q=P/name;need(q.stat().st_size==pin['bytes'] and sha(q)==pin['sha256'],'Package changed')
 b=json.loads((D/'pattern24507_hosted_bootstrap/bootstrap_receipt.json').read_text())
 h=json.loads((D/'pattern24507_hosted_bootstrap/completed_increment_restoration.json').read_text())
 need(b['status']=='READY_EXACT_TOOLS_AND_40_IMPORTS_NOT_A_PROOF' and h['status']=='READY_ACCEPTED_CORE_ASSEMBLYCORE_PARTS000_021_NOT_A_NEW_PROOF' and h['official_replays_repeated']==0,'Original restoration incomplete')
 manifest=json.loads((P/'source_manifest.json').read_text())
 need(sha(P/'source_manifest.json')=='35bf4a313ad52427ee4a09802d76317912404fde5620416353c1ba7940a89808' and len(manifest['modules'])==212 and manifest['owned_count']==1683,'Frozen source scope')
 need(sha(P/'payload/accepted_pilot.zip')=='c423036ab0f3f28b226ea28772db39f1db86bd3c0c81ce5f997e82b0829c8f30','Original pilot ZIP')
 ex=OUT/'original_pilot';ex.mkdir(parents=True,exist_ok=False)
 with zipfile.ZipFile(P/'payload/accepted_pilot.zip')as z:
  seen=set()
  for i in z.infolist():
   n=i.filename.rstrip('/');q=PurePosixPath(n)
   need(not q.is_absolute() and q.parts and '..'not in q.parts and chr(92)not in n and q.as_posix()==n and n not in seen and not stat.S_ISLNK(i.external_attr>>16),'Unsafe ZIP')
   seen.add(n)
  need(z.testzip() is None,'ZIP integrity');z.extractall(ex)
 archive=ex/'home/runner/work/p196-algorithm/p196-algorithm/reproduction/actual196_first19463_pilot_41ada'
 need(sha(archive/'run_pilot.py')=='05606e2e02b885a3daf78f2ddf57ea28bf90c2574d0a110ad4860ae5debb684a','Original restoration functions')
 spec=importlib.util.spec_from_file_location('original_pilot_functions',archive/'run_pilot.py')
 F=importlib.util.module_from_spec(spec);spec.loader.exec_module(F)
 pp=json.loads((archive/'pilot_plan.json').read_text())
 need(sha(archive/'pilot_plan.json')=='8da500869ea4b376aad410faa70a0dfc1de3292e41e27435f2b921f04600b5bf','Original pilot plan')
 for key,suffix in [('source','.lean'),('object','.olean')]:
  F.copy_exact(F.bound(archive,pp['accepted_supplement'][key]),F.module_path(pp['accepted_supplement']['module'],suffix))
 oldhist=D/'transport_kernel_verification/FirstPatternReuse/attempt_0001'
 for name in ['receipt.json','official_kernel_replay.log','imported_axiom_audit.log']:
  exact(oldhist/name,(archive/'accepted'/name).read_bytes())
 ws=ex/'workspace/scratch/41adaf5a294f'
 result=json.loads((ws/'post_v13_defect_delta/first19463_hosted_pilot_result/receipt.json').read_text())
 need(result['status']=='PASS_TWO_NEW_MODULES_FIVE_ENDPOINTS_EIGHT_SAVED_BINDINGS' and result['source_commit']=='7d9504c47e4a211addbaa58cfefeaea9eb330ba2','Pilot verdict')
 for row in result['completed_modules']:
  for key in ['compile_receipt','official_receipt']:
   p=ex/row[key].lstrip('/')
   need(sha(p)==row[key+'_sha256'],'Original receipt differs')
   for src in p.parent.iterdir():
    need(src.is_file(),'Unexpected receipt directory')
    exact(ROOT/src.relative_to(ws),src.read_bytes())
  stem=row['module'].replace('.','/')
  for suffix,key in [('.lean','source_sha256'),('.olean','object_sha256')]:
   src=ws/'post_v13_defect_delta/local_lean'/(stem+suffix)
   need(sha(src)==row[key],'Accepted object/source differs');exact(BASE/(stem+suffix),src.read_bytes())
 for index,row in enumerate(manifest['modules']):
  expected='P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.'+('Core'if index==0 else 'Part'+str(index-1).zfill(3))
  need(row['module']==expected,'Source order')
  rel=row['module'].replace('.','/')+'.lean';src=P/'sources'/rel;dst=BASE/rel
  need(Path(row['path'])==dst and src.stat().st_size==row['bytes'] and sha(src)==row['sha256'],'Frozen literal source')
  if index>=2:need(not dst.with_suffix('.olean').exists(),'Unexpected prior unaccepted object')
  exact(dst,src.read_bytes())
 for name,src in [('manifest.json',P/'source_manifest.json'),('run_queue.py',P/'run_queue.py'),('save_increment.py',P/'save_increment.py'),('hosted_independent_review.json',P/'independent_review.json'),('pilot_intake.json',P/'pilot_intake.json')]:
  exact(OUT/name,src.read_bytes())
 helper=D/'run_first_transport_replay.py'
 need(sha(helper)=='623ee63fdbbd34b4ccf09038344bdfe8c06d96fadda71d2156e14ecd3570a359','Original proof helper')
 spec=importlib.util.spec_from_file_location('readonly_original_closure',helper);H=importlib.util.module_from_spec(spec);spec.loader.exec_module(H)
 for short in ['FirstPatternReuse','FirstPattern19463Instances.Core','FirstPattern19463Instances.Part000']:
  rp=D/'transport_kernel_verification'/short/'attempt_0001/receipt.json';r=json.loads(rp.read_text())
  F.check_completed_steps(rp,r)
  need(r['status']=='PASS' and r['before']==r['after']==H.closure('P196.FoldedDFAMonitor.Native22Refutation.'+short),'Accepted whole closure')
 for row in result['completed_modules']:
  cp=Path(row['compile_receipt']);c=json.loads(cp.read_text())
  need(c['status']=='COMPILER_SUCCESS' and c['returncode']==0 and sha(cp.parent/'source.lean.snapshot')==row['source_sha256'] and sha(cp.parent/'module.olean')==row['object_sha256'] and sha(cp.parent/'compiler.log')==c['compiler_log_sha256'],'Original compile evidence')
 F.check_old_imports(pp);F.check_source_closure(pp)
 exact(OUT/'hosted_restoration.json',(json.dumps({'status':'PASS_ACCEPTED_PILOT_AND_FROZEN_212_SOURCES','accepted_modules':2,'accepted_endpoints':5,'remaining_modules':210,'remaining_endpoints':420,'remaining_bindings':1675,'old_proof_replays':0,'new_Lean_invocations':0,'environment_part022_executed':False},indent=2)+'\n').encode())
 print('PASS_ACCEPTED_PILOT_AND_FROZEN_212_SOURCES')
if __name__=='__main__':main()
