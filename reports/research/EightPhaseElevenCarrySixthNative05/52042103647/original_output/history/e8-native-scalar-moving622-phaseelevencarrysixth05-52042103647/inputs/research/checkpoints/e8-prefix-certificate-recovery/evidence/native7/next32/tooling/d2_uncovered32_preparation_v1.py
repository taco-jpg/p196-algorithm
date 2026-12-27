#!/usr/bin/env python3
"""One authorized source-only emission; no certificate predicate is evaluated."""
from pathlib import Path
import hashlib,json,os,re,resource,shutil,subprocess,sys,time,traceback
BASE=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OUT=BASE/'generated/d2-source-next32-pending-native6'
EVIDENCE=BASE/'generated/d2-source-next32-pending-native6-generation'
GEN=BASE/'tooling/depth2_generator256_source_v1.py'
REUSE=BASE/'generated/native6-source256-calibration/manifest.json'
INTAKE=BASE/'intakes/native243'
PINS={
 'generator':'a703e3a917b9b6b16da129904bd33dfb1d43ace10489d55333f9effb67fb9d66',
 'reuse':'8f7ad7d6d0288b85e39087c3edabb2c1ee1d16d5c441890e0989e195065daa32',
 'source_pins.json':'a25008faf4be43eb26bd1d13e3804b074ef9526615da242659e3c9be6fb843ff',
 'intake_receipt.json':'156e16e5f07ecc7bdcb4867813776c48778da9029be667ed14a598bb0df63cc3',
 'modules.json':'3016668e46179909af633c590f18e2c5bfb83f4b1fe580ce221693d13c74e657',
 'data':'0774f49dca6f1cfadfc37f778c6ee0ccc9b7221d6bc716508068d63351eebf74',
 'production':'556a4bf505cd3932eebf7f9c3642466615f3d6b9279a9f2cbf6fad6eaccfedc4',
}
TOTAL=219488
STATUS='UNCOMPILED_PENDING_NATIVE6_CALIBRATION'
def sha(b):return hashlib.sha256(b).hexdigest()
def pin(p,h):
 assert p.is_file() and not p.is_symlink()
 b=p.read_bytes();assert sha(b)==h,(str(p),sha(b),h)
 return b
def write_json(p,x):
 with p.open('x') as f:json.dump(x,f,indent=2,sort_keys=True);f.write('\n')
def file_pin(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
def complement(ranges):
 pos=0;g=[]
 for a,b in sorted(ranges):
  assert 0<=pos<=a<b<=TOTAL
  if pos<a:g.append([pos,a])
  pos=b
 if pos<TOTAL:g.append([pos,TOTAL])
 return g
def record_slices(raw):
 text=raw.decode();i=text.index('  "all_blocks": [')+len('  "all_blocks": [')
 dec=json.JSONDecoder();items=[]
 while True:
  while text[i].isspace() or text[i]==',':i+=1
  if text[i]==']':return items
  _,end=dec.raw_decode(text,i);items.append(text[i:end]);i=end
def main():
 assert not sys.flags.optimize
 assert not os.path.lexists(OUT) and not os.path.lexists(EVIDENCE)
 EVIDENCE.mkdir(parents=True)
 started=time.monotonic();rec={'status':'PREPARING','generator_invocations':0,'compiler_invocations':0,'checker_invocations':0,'predicate_evaluations':0,'data_queries':0,'graph_queries':0,'root_repo_mutations':0}
 try:
  gen=pin(GEN,PINS['generator']);prior=pin(REUSE,PINS['reuse']);old=json.loads(prior)
  pinned={n:pin(INTAKE/n,PINS[n]) for n in ['source_pins.json','intake_receipt.json','modules.json']}
  modules=json.loads(pinned['modules.json']);assert len(modules)==243
  assert old['schema']=='e8-depth2-production-blocks-v1' and len(old['all_blocks'])==78
  data=INTAKE/'payload'/modules['P196.NeutralNineCap.RankDataRecovered.Depth2']['source']
  prod=INTAKE/'payload'/modules['P196.NeutralNineCap.EightBulkDepthTwoProduction']['source']
  assert len(pin(data,PINS['data']))==1884894 and len(pin(prod,PINS['production']))==4684
  accepted=[]
  for name,b in modules.items():
   q=re.fullmatch(r'P196.NeutralNineCap.DepthTwoProduction.Source([0-9]{6})Count([0-9]{6})',name)
   if q:
    accepted.append({'start':int(q[1]),'count':int(q[2]),'module':name,'source_sha256':b['source_sha256'],'object_sha256':b['object_sha256'],'target_receipt_sha256':b['provenance']['target_receipt_sha256']})
  accepted.sort(key=lambda x:x['start'])
  assert len(accepted)==11 and sum(x['count'] for x in accepted)==704
  reserved=[x for x in old['all_blocks'] if x['kind']=='source' and x['module'] not in modules]
  assert [(x['start'],x['count'])for x in reserved]==[(2496,256),(11008,256)]
  for x in reserved:pin(REUSE.parent/x['path'],x['source_sha256'])
  for x in old['all_blocks'][:76]:
   assert x['module'] in modules and x['source_sha256']==modules[x['module']]['source_sha256']
  assert old['all_blocks'][76:]==reserved
  excluded=[(x['start'],x['start']+x['count'])for x in accepted+reserved]
  gaps=complement(excluded);blocks=[]
  for a,b in gaps:
   while a<b and len(blocks)<32:
    n=min(256,b-a);blocks.append({'kind':'source','start':a,'count':n});a+=n
   if len(blocks)==32:break
  assert len(blocks)==32
  newly=sum(x['count']for x in blocks)
  assert newly==7872 and blocks[-1]['start']+blocks[-1]['count']==8320
  remaining=complement(excluded+[(x['start'],x['start']+x['count'])for x in blocks])
  assert sum(b-a for a,b in remaining)==TOTAL-704-512-newly==210400
  argv=[sys.executable,str(GEN),'--data-source',str(data),'--production-source',str(prod),'--reuse-manifest',str(REUSE),'--reuse-sha256',PINS['reuse'],'--out',str(OUT)]
  for x in blocks:argv+=['--block',f"source:{x['start']}:{x['count']}"]
  plan={'status':STATUS,'accepted_intake':{k:{'sha256':PINS[k],'bytes':len(v)}for k,v in pinned.items()},'generator':file_pin(GEN),'reuse_manifest':file_pin(REUSE),'data':file_pin(data),'production':file_pin(prod),'accepted_source_intervals':accepted,'reserved_native6_intervals':reserved,'proposed':blocks,'remaining_unassigned_intervals':remaining,'counts':{'total':TOTAL,'accepted':704,'reserved_pending_native6':512,'new_uncompiled':newly,'remaining_unassigned':210400,'not_yet_accepted':TOTAL-704},'argv':argv,'new_gate_staging_permitted':False}
  write_json(EVIDENCE/'PLAN.json',plan)
  with (EVIDENCE/'prior_native6_manifest.json').open('xb')as f:f.write(prior)
  rec.update(status='GENERATOR_STARTED',argv=argv,input_pins=PINS,started_monotonic=time.monotonic())
  write_json(EVIDENCE/'invocation_started.json',rec)
  def limits():
   os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
   resource.setrlimit(resource.RLIMIT_CORE,(0,0))
   resource.setrlimit(resource.RLIMIT_CPU,(30,30))
   resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
  env=dict(os.environ);env.update(PYTHONDONTWRITEBYTECODE='1',PYTHONNOUSERSITE='1')
  with (EVIDENCE/'stdout.log').open('xb')as so,(EVIDENCE/'stderr.log').open('xb')as se:
   rec['generator_invocations']=1
   p=subprocess.run(argv,stdout=so,stderr=se,env=env,preexec_fn=limits,timeout=60,check=False)
  rec['exit_code']=p.returncode;assert p.returncode==0
  generated_raw=(OUT/'manifest.json').read_bytes();generated=json.loads(generated_raw)
  assert generated['generator_sha256']==PINS['generator'] and generated['reused_manifest']=={'sha256':PINS['reuse'],'bytes':len(prior)}
  assert generated['all_blocks'][:78]==old['all_blocks'] and len(generated['all_blocks'])==110 and len(generated['new_blocks'])==32
  assert record_slices(generated_raw)[:78]==record_slices(prior)
  assert [(x['start'],x['count'])for x in generated['new_blocks']]==[(x['start'],x['count'])for x in blocks]
  for x in generated['new_blocks']:
   assert len(pin(OUT/x['path'],x['source_sha256']))==x['bytes'] and x['status']=='SOURCE_READY_NOT_RUN'
  assert {p.relative_to(OUT).as_posix()for p in OUT.rglob('*.lean')}=={x['path']for x in generated['new_blocks']}
  pin(GEN,PINS['generator']);pin(REUSE,PINS['reuse']);pin(data,PINS['data']);pin(prod,PINS['production'])
  for n in pinned:pin(INTAKE/n,PINS[n])
  write_json(OUT/'STATUS.json',{'status':STATUS,'generator_manifest':file_pin(OUT/'manifest.json'),'prior78_records_preserved_exactly':True,'prior78_raw_JSON_record_texts_preserved_exactly':True,'accepted_source_indices':704,'reserved_native6_indices':512,'new_uncompiled_source_indices':newly,'remaining_unassigned_source_indices':210400,'all_source_indices':TOTAL,'new_sources':[{**x,'status':STATUS}for x in generated['new_blocks']],'staging_condition':'Both native6 source256 intervals require actual strict/replay/audit PASS before any next gate is staged.','generator_manifest_unchanged':True,'predicate_evaluations':False,'data_or_graph_queries':False,'compiler_or_checker_invoked':False})
  rec.update(status='SOURCE_GENERATION_PASS',source_status=STATUS,manifest=file_pin(OUT/'manifest.json'),status_record=file_pin(OUT/'STATUS.json'),plan=file_pin(EVIDENCE/'PLAN.json'),prior_manifest_copy=file_pin(EVIDENCE/'prior_native6_manifest.json'),new_files=generated['new_blocks'],new_source_bytes=sum(x['bytes']for x in generated['new_blocks']),prior78_records_preserved_exactly=True,newly_assigned_indices=newly,remaining_unassigned_indices=210400)
 except BaseException as error:
  rec.update(status='SOURCE_GENERATION_FAILED',error_type=type(error).__name__,error=str(error),traceback=traceback.format_exc());raise
 finally:
  rec['seconds']=time.monotonic()-started
  for name in ['stdout.log','stderr.log']:
   if (EVIDENCE/name).exists():rec[name]=file_pin(EVIDENCE/name)
  write_json(EVIDENCE/'invocation_receipt.json',rec)
 print(json.dumps({'status':rec['status'],'source_status':STATUS,'manifest':rec['manifest'],'receipt':file_pin(EVIDENCE/'invocation_receipt.json'),'new_files':len(rec['new_files']),'new_indices':rec['newly_assigned_indices'],'remaining_unassigned_indices':rec['remaining_unassigned_indices']}))
if __name__=='__main__':main()
