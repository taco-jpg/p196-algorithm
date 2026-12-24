#!/usr/bin/env python3
"""Metadata-only preparation; no compiler, checker, solver, or trajectory."""
import argparse,ast,hashlib,json,pathlib,zipfile
ROOT=pathlib.Path('/workspace/scratch/41adaf5a294f')
P=pathlib.Path(__file__).resolve().parent
REC=ROOT/'defect_library_restore/v5_sources'
I=pathlib.Path('/tmp/p196_41ada_first19463_intake')
O=ROOT/'first19463_assembly_hosted'
PRE='P196.FoldedDFAMonitor.Native22Refutation.'
OLD='reproduction/actual196_first19463_continuation_41ada'
BOOT='reproduction/actual196_pattern24507_bootstrap_41ada'
def need(x,m):
 if not x:raise ValueError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def keep(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():need(p.read_bytes()==b,'Frozen output differs '+str(p))
 else:p.write_bytes(b)
def load(p,h):
 b=p.read_bytes();need(sha(b)==h,'Frozen input differs '+str(p));return json.loads(b)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--freeze',action='store_true');args=ap.parse_args()
 s=load(REC/'first_pattern19463_instances/manifest.json','35bf4a313ad52427ee4a09802d76317912404fde5620416353c1ba7940a89808')
 a=load(REC/'first_pattern19463_instances/assembly_manifest.json','904531041623846a918891bc5b8f28f67553918bfd36e6f68bffe6a5ab243026')
 pilot=load(I/'pilot_receipt.json','af6c9179202c6b6cdbdf9ae8eae599ee03b9ba1cb96117d97f24adfd2d455b81')
 bm=load(P/'original_bootstrap_manifest.json','bee9c44557f71653098a5a20b6563d2cd9bfa70c41586c0f78a02c943d0bb059')
 bp=load(P/'original_bootstrap_plan.json','9b22b852146bf5492213cf30f7e7183839dcfa07241e1fa639196fb8cf4649d4')
 old=load(P/'original_continuation_plan.json','26c447b3fce65be0cb68cb7d5ad1a67315a0848a40567d9cadbd3edce2515042')
 for n in ['restore_accepted.py','run_assembly.py','preflight.py','save_increment.py','operational_derivation.json']:keep(P/n,(O/n).read_bytes())
 for f in sorted((O/'history').iterdir()):
  if f.is_file():keep(P/'history'/f.name,f.read_bytes())
 for n in ['manifest.json','assembly_manifest.json','frontier_independent_source_review.json','assembly_environment_independent_review.json']:
  keep(P/'original_sources'/n,(REC/'first_pattern19463_instances'/n).read_bytes())
 op=ROOT/'post_v13_environment_delta/first19463_assembly_operational_review.json'
 need(sha(op.read_bytes())=='00a456182ad4dfe398c538840cc095334116547c98c5e83c22d35a168230afda','Review pin')
 keep(P/'reviews/operational_independent_review.json',op.read_bytes());keep(P/'accepted_pilot_receipt.json',(I/'pilot_receipt.json').read_bytes())
 need(pilot['status']=='PASS'and pilot['before']==pilot['after'],'Pilot status')
 base=dict(pilot['before']);del base[pilot['module']];need(len(base)==41,'Base41');accepted=dict(pilot['before'])
 with zipfile.ZipFile(ROOT/'defect_library_restore/P196_Native22_RUP_Transport_First_Replays.zip')as z:
  b=z.read('shared_dependencies/transport_kernel_verification/Pattern24507Instances.AssemblyCore/attempt_0001/receipt.json')
  need(sha(b)=='fe958477768361e0c09095260239fa22bd0b34f368fe6671d3633643d50d8884','AssemblyCore acceptance');q=json.loads(b)
  need(q['status']=='PASS'and q['before']==q['after'],'Shared acceptance')
  keep(P/'accepted_assembly_core_receipt.json',b)
  for k,v in q['before'].items():
   if k.endswith('.AssemblyCore'):accepted[k]=v
   else:need(accepted.get(k)==v,'Shared import')
 modules=[]
 for row in a['modules']:
  rel='sources/'+row['module'].replace('.','/')+'.lean.txt';b=(REC/'pending_sources'/pathlib.Path(*row['module'].split('.')).with_suffix('.lean')).read_bytes()
  need(sha(b)==row['sha256']and len(b)==row['bytes'],'Unchanged source');keep(P/rel,b)
  modules.append({'module':row['module'],'source':{'path':rel,'bytes':len(b),'sha256':sha(b)},'endpoints':row['endpoints'],'compile_group':'first19463_assembly_'+row['module'].rsplit('.',1)[1].lower()+'_verification'})
 inputs=[];pending=[]
 for first in range(1,211,16):
  last=min(first+15,210);d=I/f'parts{first:03d}_{last:03d}';rp=d/'readback.json';mp=d/'increment_manifest.json'
  if not rp.exists()or not mp.exists():pending.append([first,last]);continue
  raw=rp.read_bytes();r=json.loads(raw);mr=mp.read_bytes();m=json.loads(mr)
  need(r['status']=='PASS_ALL_SOURCE_OBJECT_LOG_RECEIPT_AND_CLOSURE_PINS'and r['proof_executions']==0 and r['run_id']==51663973705 and r['source_commit']=='5008d3cdaad35af23701e223198b6a77834e2ee5'and r['increment_manifest_sha256']==sha(mr),'Intake')
  need(m['status']=='COMPILE_OFFICIAL_REPLAY_AXIOM_PASS'and(r['first'],r['last'])==(first,last)and[v['index']for v in m['modules']]==list(range(first,last+1)),'Coverage')
  for row in m['modules']:
   original=s['modules'][row['index']+1];need(row['module']==original['module']and row['source_sha256']==original['sha256']and row['saved_ids']==original['saved_ids']and row['endpoints']==original['endpoints'],'Saved row')
   pin={'source':row['source_sha256'],'object':row['object_sha256']};need(row['module']not in accepted or accepted[row['module']]==pin,'Object collision');accepted[row['module']]=pin
  rel=f'owner_readbacks/parts{first:03d}_{last:03d}.json';keep(P/rel,raw)
  inputs.append({'first':first,'last':last,'artifact_id':r['artifact_id'],'artifact_bytes':r['artifact_bytes'],'artifact_sha256':r['artifact_sha256'],'run_id':r['run_id'],'source_commit':r['source_commit'],'inner_name':r['inner_archive_name'],'inner_bytes':r['inner_archive_bytes'],'inner_sha256':r['inner_archive_sha256'],'increment_manifest_sha256':sha(mr),'owner_readback_path':rel,'owner_readback_sha256':sha(raw)})
 all_sources={k:v['source']for k,v in base.items()}
 for row in s['modules']+a['modules']:
  need(row['module']not in all_sources or all_sources[row['module']]==row['sha256'],'Source union');all_sources[row['module']]=row['sha256']
 sn=PRE+'Pattern24507Instances.AssemblyCore';all_sources[sn]=accepted[sn]['source']
 need(len(modules)==15 and sum(len(r['endpoints'])for r in modules)==64 and len(all_sources)==268,'Scope15/64/268')
 bf=[{'path':BOOT+'/'+r['path'],'bytes':r['bytes'],'sha256':r['sha256']}for r in bm['files']]
 bf +=[{'path':OLD+'/'+n,**v}for n,v in old['files'].items()]
 for prefix,path,n in [(BOOT,'package_manifest.json','original_bootstrap_manifest.json'),(OLD,'plan.json','original_continuation_plan.json'),(OLD,'dispatch.json','original_continuation_dispatch.json'),(OLD,'independent_review.json','original_continuation_review.json')]:
  b=(P/n).read_bytes();bf.append({'path':prefix+'/'+path,'bytes':len(b),'sha256':sha(b)})
 dedup={}
 for r in bf:need(r['path']not in dedup or dedup[r['path']]==r,'Duplicate pin');dedup[r['path']]=r
 files=[]
 for f in sorted(P.rglob('*')):
  if not f.is_file()or'__pycache__'in f.parts or f.name in {'assembly_plan.draft.json','assembly_plan.json','workflow_draft.yml','preparation_controls.json'}or f.suffix in {'.part1','.part2'}:continue
  need(not f.is_symlink(),'Packet symlink');b=f.read_bytes()
  if f.suffix=='.py':ast.parse(b)
  files.append({'path':str(f.relative_to(P)),'bytes':len(b),'sha256':sha(b)})
 plan={'schema':'p196-first19463-hosted-assembly-plan-v1','status':'PENDING_ACCEPTED_INCREMENT_INPUTS'if pending else'FROZEN_READY_ALL211_ACCEPTED','parent_commit':'5008d3cdaad35af23701e223198b6a77834e2ee5','branch':'research/41ada-first19463-assembly','workflow_path':'.github/workflows/research-41ada-first19463-assembly.yml','bootstrap_commit':'bd813a009ba48b43310a428e26507a07291ec9c7','bootstrap_package':'.','bootstrap_files':list(dedup.values()),'bootstrap_plan_sha256':'9b22b852146bf5492213cf30f7e7183839dcfa07241e1fa639196fb8cf4649d4','pilot_restoration_package':OLD,'original_source_manifest_sha256':'35bf4a313ad52427ee4a09802d76317912404fde5620416353c1ba7940a89808','assembly_manifest_sha256':'904531041623846a918891bc5b8f28f67553918bfd36e6f68bffe6a5ab243026','modules':modules,'endpoints':64,'base_imports':base,'accepted_imports':accepted,'all_source_pins':all_sources,'increment_inputs':inputs,'pending_intervals':pending,'compiler_sha256':bp['compiler_sha256'],'checker_sha256':bp['checker_sha256'],'compile_helper_sha256':'6ee27e9c234503df175b952861ae528f1b2b3b89b6dadf0afe4766c3976a045d','replay_helper_sha256':'623ee63fdbbd34b4ccf09038344bdfe8c06d96fadda71d2156e14ecd3570a359','phases':[[0,0],[1,7],[8,13],[14,14]],'files':files,'old_import_builds':0,'old_proof_replays':0,'new_formula_checks':0,'saved_instances_assembled':1683,'full_saved_refutation':'UNPROVED'}
 b=(json.dumps(plan,indent=2)+'\n').encode();target=P/('assembly_plan.json'if args.freeze else'assembly_plan.draft.json')
 if args.freeze:need(not pending and len(accepted)==253 and len(inputs)==14,'Completed input required');keep(target,b)
 else:target.write_bytes(b)
 print(json.dumps({'status':plan['status'],'sha256':sha(b),'bytes':len(b),'accepted_imports':len(accepted),'pending':pending,'files':len(files),'bootstrap_files':len(bf),'proof_executions':0}))
if __name__=='__main__':main()
