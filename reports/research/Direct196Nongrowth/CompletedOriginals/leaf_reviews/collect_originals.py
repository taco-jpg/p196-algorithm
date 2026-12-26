#!/usr/bin/env python3
"""Collect preserved local original bytes and identities; never launches native."""
import argparse,hashlib,json,sys
from pathlib import Path
ROOT=Path('/workspace/scratch/ab208c869d0b')
CONFIG={
 'first_departure':{'attempt':'research_cache/first_departure_native/attempt1','review':'research_cache/first_departure_independent_review/REPORT.json','review_blob':'33a7b145adfd1eadff6b02946ee1a911ac2035a1','packet':'research_cache/first_departure_reduced/SOURCE_PACKET.json','driver':'recovery/run_first_departure_native.py','source_review_checks':126,'source_review_findings':20,'extra_authorities':['research_cache/eight_odd_original_review/REVIEW.json']},
 'three_advance':{'attempt':'research_cache/three_advance_native/attempt2','review':'research_cache/u3_advance_independent_review/REVIEW.json','review_blob':'5de77874f8c6e6490c96b8700911a40517f0629b','packet':'research_cache/u3_advance_v2/SOURCE_PACKET.json','driver':'recovery/run_bound_local_original.py','source_review_checks':347,'source_review_findings':22,'prior_attempt':'research_cache/three_advance_native/attempt1','extra_authorities':['research_cache/eight_odd_original_review/REVIEW.json']},
 'complete':{'attempt':'research_cache/mirrored_complete_native/attempt1','review':'research_cache/mirrored_complete_independent_review/REVIEW.json','review_blob':'f4aded69ccff4034da521f1af67bd4e65155267a','packet':'research_cache/mirrored_complete_alias_repair/SOURCE_PACKET.json','driver':'recovery/run_bound_local_original.py','source_review_checks':112,'source_review_findings':12,'extra_authorities':['research_cache/six_r1_prefix5_review/REVIEW.json']},
 'three_four_nine':{'attempt':'research_cache/three_four_nine_native/attempt1','review':'research_cache/u3_four_nine_independent_review/REVIEW.json','review_blob':'c6104d75c3b3254bcf17291df3fe59c37dc229a3','packet':'research_cache/u3_four_nine_r1/SOURCE_PACKET.json','driver':'recovery/run_bound_local_original.py','source_review_checks':302,'source_review_findings':19,'extra_authorities':['research_cache/u3_advance_independent_review/REVIEW.json']}
}
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def guard(event,args):
 if event in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect','socket.getaddrinfo'}:raise RuntimeError('Data-only collector blocks '+event)
sys.addaudithook(guard)
parser=argparse.ArgumentParser();parser.add_argument('--case',choices=CONFIG,required=True);parser.add_argument('--output',required=True);args=parser.parse_args();config=CONFIG[args.case]
blobs={}
def read(path,body=True):
 p=Path(path);raw=p.read_bytes();v={'local_path':str(p),**pin(raw),'whole_body_actually_read':True}
 if body:
  text=raw.decode();sha=v['git_blob'];assert sha not in blobs or blobs[sha]==text;blobs[sha]=text;v['text_blob']=sha
 return v
attempt=ROOT/config['attempt'];original={p.relative_to(attempt).as_posix():read(p,p.suffix!='.olean') for p in sorted(attempt.rglob('*')) if p.is_file()}
activation=json.loads((attempt/'ACTIVATION.json').read_bytes());reuse=json.loads((attempt/'evidence/dependency-reuse.json').read_bytes())
origins={name:read(v['source'],not name.endswith('.olean')) for name,v in reuse['files'].items()}
helper=ROOT/'original_artifacts/generic_six_original_full/r91-mirrored-boundary-six-prepare/packet/successor_gate.py';runtimecontrol=helper.with_name('control.json');runtime=ROOT/'runtime_recovery/runtime36'
common={'helper':read(helper),'runtime_control':read(runtimecontrol),'runtime_receipt':read(ROOT/'original_artifacts/actual20_r1_original_full/runtime-provenance/export_receipt.json'),'runtime_manifest':read(ROOT/'original_artifacts/actual20_r1_original_full/runtime-provenance/runtime_manifest.json'),'runtime_restoration':read(ROOT/'runtime_recovery/replacement36/RESTORATION.json'),'compiler':read(runtime/'lean4/bin/lean',False),'checker':read(runtime/'checker/.lake/build/bin/lean4checker',False),'driver':read(ROOT/config['driver'])}
authorities={'source_review':read(ROOT/config['review']),'source_packet':read(ROOT/config['packet'])}
assert authorities['source_review']['git_blob']==config['review_blob']
for path in config['extra_authorities']:authorities[path]=read(ROOT/path)
prior={}
if 'prior_attempt' in config:
 old=ROOT/config['prior_attempt'];prior={p.relative_to(old).as_posix():read(p,p.suffix!='.olean') for p in sorted(old.rglob('*')) if p.is_file()}
interpretation=None
if args.case=='three_four_nine':
 tree=json.loads((ROOT/'recovery/odd_seven_audit_source/TREE_INPUT.json').read_bytes());found=[]
 def walk(v):
  if isinstance(v,dict):
   if 'ROOT_ENDPOINT_NAME_INTERPRETATION.json' in v.get('path',''):found.append(v)
   for a in v.values():
    if isinstance(a,(dict,list)):walk(a)
  elif isinstance(v,list):
   for a in v:walk(a)
 walk(tree);assert len(found)==1;content=found[0]['content'];pp=pin(content.encode());assert pp['git_blob'].startswith('e8e73788');blobs[pp['git_blob']]=content
 interpretation={'custody_commit':'b6b78a22faf3e3c865b0e8d03ccf0c3d170914a1','path':found[0]['path'],**pp,'text_blob':pp['git_blob'],'retrieval':'Exact already-held Root tree input; no provider or Git acquisition'}
result={'schema':'p196-local-leaf-original-review-inputs-v1','case':args.case,'config':config,'original_directory':str(attempt),'original_files':original,'dependency_origin_files':origins,'common':common,'authorities':authorities,'prior_attempt_files':prior,'root_name_interpretation':interpretation,'text_blobs':blobs,'collector':{'python_version':sys.version.split()[0],'actual_original_objects_and_old_origins_read_whole':True,'actual_runtime_binaries_read_whole':True,'new_native_processes':0,'old_native_processes':0,'provider_original_acquisitions':0,'ref_actions':0,'binary_publications':0}}
raw=(json.dumps(result,ensure_ascii=False,indent=2)+'\n').encode();out=Path(args.output);out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(raw);print(json.dumps({'case':args.case,'inputs':pin(raw),'original_files':len(original),'old_origin_files':len(origins),'original_native_reexecutions':0},sort_keys=True))
