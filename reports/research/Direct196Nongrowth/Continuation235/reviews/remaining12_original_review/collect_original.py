#!/usr/bin/env python3
import argparse,hashlib,json,re,sys
from pathlib import Path
ROOT=Path('/workspace/scratch/ab208c869d0b')
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def guard(e,a):
 if e in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect'}:raise RuntimeError('Data-only '+e)
sys.addaudithook(guard)
p=argparse.ArgumentParser();p.add_argument('--indices',nargs='+',required=True);p.add_argument('--output',required=True);args=p.parse_args();blobs={}
def read(p,body=True):
 p=Path(p);raw=p.read_bytes();d={'local_path':str(p),**pin(raw),'whole_body_actually_read':True}
 if body:blobs[d['git_blob']]=raw.decode();d['text_blob']=d['git_blob']
 return d
def projection(p,fn):
 raw=Path(p).read_bytes();return {'local_path':str(p),**pin(raw),'whole_body_actually_read':True,'projection':fn(json.loads(raw)),'projection_role':'Exact subset of whole-read immutable authority; unchanged authority reused, not re-proved.'}
paths={'helper':'original_artifacts/generic_six_original_full/r91-mirrored-boundary-six-prepare/packet/successor_gate.py','runtime_control':'original_artifacts/generic_six_original_full/r91-mirrored-boundary-six-prepare/packet/control.json','runtime_receipt':'original_artifacts/actual20_r1_original_full/runtime-provenance/export_receipt.json','runtime_manifest':'original_artifacts/actual20_r1_original_full/runtime-provenance/runtime_manifest.json','runtime_restoration':'runtime_recovery/replacement36/RESTORATION.json','compiler':'runtime_recovery/runtime36/lean4/bin/lean','checker':'runtime_recovery/runtime36/checker/.lake/build/bin/lean4checker','driver':'recovery/run_bound_local_original.py'}
common={k:read(ROOT/v,k not in {'compiler','checker'}) for k,v in paths.items()};cases={}
for index in args.indices:
 assert index=='12';d=ROOT/'research_cache/actual_remaining_native'/index/'attempt2';a=json.loads((d/'ACTIVATION.json').read_bytes());result=json.loads((d/'RESULT.json').read_bytes());assert result['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION';module=a['module'];rel=module.replace('.','/');files={};imports={}
 for f in sorted(d.rglob('*')):
  if not f.is_file():continue
  name=f.relative_to(d).as_posix();files[name]=read(f,not name.startswith('work/') or name=='work/'+rel+'.lean')
  if name.startswith('work/') and name.endswith('.lean'):imports[name]=re.findall(r'^import\s+(P196\.\S+)\s*$',f.read_text(),re.M)
 reuse=json.loads((d/'evidence/dependency-reuse.json').read_bytes());origins={k:read(v['source'],False) for k,v in reuse['files'].items()};cp=Path(a['original_controller']['control']['local_path']);needed={k[:-5].replace('/','.') for k in reuse['files'] if k.endswith('.lean')}
 ca=projection(cp,lambda v:{'scope':v['scope'],'module':v['modules'][a['original_controller']['module_index']],'old_dependencies':{k:q for k,q in v['dependencies'].items() if k in needed},'new_order':v['new_order'],'limits':v['limits']})
 cr=projection(ROOT/'research_cache/suffix13_independent/REVIEW.json',lambda v:{k:v[k] for k in ['verdict','check_count','rejection_case_count','finding_count','prepared_control','whole_native_block','run_stage']}|{'full_endpoint_table':[q for q in v['full_endpoint_table'] if q['module']==module]})
 earlier=[]
 if 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour' in needed:earlier.append(projection(ROOT/'research_cache/original_completion_reviews/AFTER_FOUR_REVIEW.json',lambda v:{k:v[k] for k in ['module','status','source','object','corrected_audit','original_stage_table','check_count','finding_count','original_scope']}))
 for prior in range(1,int(index)):
  q=ROOT/'research_cache/actual_remaining_native'/f'{prior:02d}'/('attempt2' if prior==11 else 'attempt1');qj=json.loads((q/'RESULT.json').read_bytes())
  if qj['module'] in needed:earlier.append({'kind':'Earlier new original result; Root admission separate','result':read(q/'RESULT.json'),'activation':read(q/'ACTIVATION.json'),'source':read(q/'work'/(qj['module'].replace('.','/')+'.lean'),False),'object':read(q/'work'/(qj['module'].replace('.','/')+'.olean'),False)})
 cases[index]={'files':files,'imports_from_actual_whole_sources':imports,'dependency_origins':origins,'control_authority':ca,'controller_authority':cr,'earlier_original_authorities':earlier}
for index,case in cases.items():
 original=ROOT/'research_cache/actual_remaining_native'/index/'attempt1'
 original_module=json.loads((original/'ACTIVATION.json').read_bytes())['module'].replace('.','/')
 kept=['ACTIVATION.json','ENDPOINTS.json','ImportedAudit.lean','RESULT.json','evidence/compile.json','evidence/compile.log','evidence/dependency-reuse.json','work/'+original_module+'.lean']
 case['repair']={'source_review':read(ROOT/'research_cache/remaining12_delimiter_review/REVIEW.json'),'source_packet':read(ROOT/'research_cache/remaining12_delimiter_r1/SOURCE_PACKET.json',False),'failed_original':{n:read(original/n) for n in kept},'actual_absent_original_paths':{n:not (original/n).exists() for n in ['work/'+original_module+'.olean','evidence/replay.json','evidence/replay.log','evidence/audit.json','evidence/audit.log']},'original_dependency_bodies_unchanged':json.loads((original/'evidence/dependency-reuse.json').read_bytes())['files']}
cases['12']['corrected11']={
 'review':projection(ROOT/'research_cache/remaining_original_reviews/ORIGINAL_11_REVIEW.json',lambda v:{k:v[k] for k in ['status','module','check_count','finding_count','source','audit','object','source_owner','original_activation','original_result','current_source_authority','source_repair_packet','prior_failed_original']}),
 'repair_packet':read(ROOT/'research_cache/remaining11_delimiter_r1/SOURCE_PACKET.json',False),
 'failed_result':read(ROOT/'research_cache/actual_remaining_native/11/attempt1/RESULT.json')}
out={'schema':'p196-bounded-remaining-originals-input-v1','common':common,'cases':cases,'text_blobs':blobs,'execution':{'python':sys.version.split()[0],'native':0,'provider_original_acquisitions':0,'ref_actions':0,'whole_actual_binary_and_copy_reads':True,'unchanged_authorities_reconstructed':False}}
raw=(json.dumps(out,ensure_ascii=False,indent=2)+'\n').encode();p=Path(args.output);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw);print(json.dumps({'indices':args.indices,'inputs':pin(raw),'new_native':0}))
