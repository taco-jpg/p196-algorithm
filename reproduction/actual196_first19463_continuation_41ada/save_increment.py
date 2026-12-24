#!/usr/bin/env python3
"""Freeze completed stages; no proof execution."""
from pathlib import Path
import argparse,hashlib,json,zipfile
if not __debug__:raise RuntimeError('Python optimization forbidden')
R=Path('/workspace/scratch/41adaf5a294f');D=R/'post_v13_defect_delta';P=R/'post_v13_defect_delta/first_pattern19463_instances';B=D/'local_lean'
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def req(b,m):
 if not b:raise RuntimeError(m)
a=argparse.ArgumentParser();a.add_argument('first',type=int);a.add_argument('last',type=int);x=a.parse_args();req(1<=x.first<=x.last<=210,'range')
req(sha(P/'manifest.json')=='35bf4a313ad52427ee4a09802d76317912404fde5620416353c1ba7940a89808','input manifest')
partrows=json.loads((P/'manifest.json').read_text())['modules'][1:];files=set();rows=[];imports={}
for i in range(x.first,x.last+1):
 row=partrows[i];src=R/row['path'];obj=src.with_suffix('.olean');short='FirstPattern19463Instances.Part'+str(i).zfill(3);req(sha(src)==row['sha256'],'source')
 passes=[q for q in sorted((D/'transport_kernel_verification'/short).glob('attempt_*/receipt.json')) if json.loads(q.read_text()).get('status')=='PASS'];req(bool(passes),'PASS missing '+short)
 op=passes[-1];o=json.loads(op.read_text());req(o['before']==o['after'],'changed input');req(o['endpoints']==row['endpoints'],'endpoints');req(o['before'][row['module']]=={'source':sha(src),'object':sha(obj)},'target')
 for m,pins in o['before'].items():
  if m in imports:req(imports[m]==pins,'inconsistent imports')
  imports[m]=pins
 req([s['stage']for s in o['steps']]==['official_kernel_replay','imported_axiom_audit'],'gate set')
 for s in o['steps']:req(s['returncode']==0 and sha(op.parent/(s['stage']+'.log'))==s['log_sha256'],'official log')
 cps=sorted((D/('first_pattern19463_part'+str(i).zfill(3)+'_verification')).glob('attempt_*/receipt.json'));req(bool(cps),'compile receipt')
 cp=cps[-1];c=json.loads(cp.read_text());req(c['status']=='COMPILER_SUCCESS' and c['returncode']==0,'compile verdict')
 req(c['source_sha256']==sha(src)==sha(cp.parent/'source.lean.snapshot'),'compiler source');req(c['object_sha256']==sha(obj)==sha(cp.parent/'module.olean'),'compiler object');req(c['compiler_log_sha256']==sha(cp.parent/'compiler.log'),'compiler log')
 files.update([src,obj]);files.update(p for p in cp.parent.iterdir()if p.is_file());files.update(p for p in op.parent.iterdir()if p.is_file())
 rows.append({'index':i,'module':row['module'],'saved_ids':row['saved_ids'],'learned_indices':[j-19463 for j in row['saved_ids']],'source_sha256':sha(src),'object_sha256':sha(obj),'compile_receipt':str(cp.relative_to(R)),'compile_receipt_sha256':sha(cp),'official_receipt':str(op.relative_to(R)),'official_receipt_sha256':sha(op),'endpoints':o['endpoints'],'compile_seconds':c['wall_seconds'],'compile_max_rss_kib':c['max_rss_kib'],'replay_seconds':o['steps'][0]['seconds']})
for m,pins in imports.items():
 q=B.joinpath(*m.split('.'));req(sha(q.with_suffix('.lean'))==pins['source'] and sha(q.with_suffix('.olean'))==pins['object'],'import closure changed '+m)
for name in ['manifest.json','run_queue.py','hosted_independent_review.json','pilot_intake.json','save_increment.py']:files.add(P/name)
files=sorted(files);inventory={str(f.relative_to(R)):{'sha256':sha(f),'bytes':f.stat().st_size}for f in files};name='accepted_increment_'+str(x.first).zfill(3)+'_'+str(x.last).zfill(3)
m={'schema':'p196-first19463-accepted-increment-v1','status':'COMPILE_OFFICIAL_REPLAY_AXIOM_PASS','first_part':x.first,'last_part':x.last,'modules':rows,'saved_instances':sum(len(r['saved_ids']) for r in rows),'source_preparation_commit':'890327bf9d3d4700699ba22766a1c9b74339ebf2','dependency_pilot_intake_sha256':'2c992c4dfad8a0843114040027e98188aeb846df8c5f4a3fb132e46dcd65d5be','snapshot_closure':imports,'old_dependency_proof_executions':0,'full_saved_refutation':'UNPROVED','files':inventory}
mp=P/(name+'.json');req(not mp.exists(),'immutable manifest exists');mp.write_text(json.dumps(m,indent=2)+'\n')
zp=Path('/tmp')/('P196_First19463_Accepted_Parts'+str(x.first).zfill(3)+'_'+str(x.last).zfill(3)+'.zip');req(not zp.exists(),'immutable archive exists')
with zipfile.ZipFile(zp,'w',zipfile.ZIP_DEFLATED,compresslevel=6)as z:
 for f in files:z.write(f,str(f.relative_to(R)))
 z.write(mp,str(mp.relative_to(R)))
with zipfile.ZipFile(zp)as z:
 for rel,pin in inventory.items():req(hashlib.sha256(z.read(rel)).hexdigest()==pin['sha256'],'archive payload')
out={'archive':str(zp),'archive_sha256':sha(zp),'archive_bytes':zp.stat().st_size,'manifest':str(mp),'manifest_sha256':sha(mp),'modules':len(rows),'instances':sum(len(r['saved_ids']) for r in rows),'payloads':len(files)+1}
(P/(name+'_archive.json')).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
