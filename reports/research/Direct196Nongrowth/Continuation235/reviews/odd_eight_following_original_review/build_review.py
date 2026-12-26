#!/usr/bin/env python3
import hashlib,json,shutil
from pathlib import Path
ROOT=Path('/workspace/scratch/ab208c869d0b');OLD=ROOT/'research_cache/odd_seven_corridor_original_review';OUT=Path(__file__).parent
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
changes=[]
def ch(s,a,b,count=1):
 assert s.count(a)==count,(a,s.count(a),count);changes.append({'old':a,'new':b,'count':count});return s.replace(a,b)
c=(OLD/'collect_original.py').read_text();assert pin(c.encode())['git_blob']=='bc3d86c0c2ba4f03fa46e779a1b4b5aeba6f938d'
c=ch(c,"choices=['oddcorridor']","choices=['odd8']")
c=ch(c,"directory,review='odd_seven_corridor_native','odd_seven_corridor_review'","directory,review='odd_eight_following_native','odd_eight_following_review'")
c=ch(c,",'supplier_records':read(ROOT/'research_cache/odd_seven_corridor/context/ACCEPTED_SUPPLIER_RECORDS.json')",'')
c=ch(c,"schema='p196-odd-seven-corridor-original-input-v1'","schema='p196-odd-eight-nine-return-original-input-v1'")
cr=changes[:];changes=[]
s=(OLD/'review_original.py').read_text();assert pin(s.encode())['git_blob']=='4b215a83b32edca8708da42c4e071034c1b0dd3d'
start=s.index('CONFIG=');end=s.index('\ndef review',start)
config="CONFIG={'odd8':dict(module='P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn',owner='5fdba2a85132a78f4d749603b2239e1fc4bb087a',activation='351fa2348304fbed4c2f81d1a3e2f00e43ea2654',review='690e836ea4780f038fc74a2933a8032817a3af39',review_checks=208,review_findings=21,args=[15,23,29],old=5,oldfiles=11,object_bytes=1308432,object_sha='71a3a193e7490bf7324bc16f1a4303e6f1cec9879adaf6247307abdd2d0e7c37')}"
s=ch(s,s[start:end],config)
s=ch(s,"rv['source_packet']","rv['packet']")
s=ch(s,'OneLowTwoBackOddSevenCorridor.lean.txt','OneLowTwoBackOddEightNineReturn.lean.txt')
s=ch(s,"types=rv['full_endpoint_table'] if x['lane']=='oddcorridor' else rv['complete_public_types'];full=[]","types=rv['full_endpoint_table'];full=[]")
s=ch(s,"reviewed_type=v['complete_public_header'].split('\\n',1)[1] if x['lane']=='oddcorridor' else v['complete_source_type']","reviewed_type=v['complete_public_header'].split('\\n',1)[1]")
old="expanded=v['complete_expanded_type'] if x['lane']=='oddcorridor' else v['complete_expanded_type'];example=v['complete_literal_audit'] if x['lane']=='oddcorridor' else v['audit_example'];args=v['argument_names'] if x['lane']=='oddcorridor' else v['arguments']"
new="example=v['complete_literal_audit'];args=v['argument_names'];expanded=example.rsplit(' := by\\n',1)[0].removeprefix('example ').strip()"
s=ch(s,old,new)
s=ch(s,"v['name']==m['fully_qualified_name']","v['endpoint']==m['fully_qualified_name']")
start=s.index(" recordtext=b(r.authorities['supplier_records'])");end=s.index(" r.ok('Every old semantic source/object",start)
s=ch(s,s[start:end]," r.ok('Source reviewer binds the same admitted parent',rv['parent']['root_admission']==core(r.authorities['root226']) and rv['parent']['admitted_object']==pr['object'])\n")
s=ch(s,'All ten current semantic parent/source/object pairs','All five current semantic parent/source/object pairs')
s=ch(s,'The admitted OddSevenEight parent and its four inherited suppliers match Root226. Five other old pairs match the exact reviewed accepted descriptors. Old files copied through the FourteenPhysicalCore work directory do not infer acceptance of that directory target.','The admitted OddSevenEight parent and all four inherited suppliers match the complete Root226 original closure. No unrelated supplier or original object is staged.')
start=s.index("  'Reviewer-only first program had an extra closing parenthesis");end=s.index("\n ]",start)
s=ch(s,s[start:end],"  'The bounded reviewer derives from the existing267-check original evidence program by explicit forward/inverse recipes. No new source mathematics or native action is repeated.'")
s=ch(s,"'p196-odd-seven-corridor-independent-original-v1'","'p196-odd-eight-nine-return-independent-original-v1'")
for current,recipes,original in [(c,cr,(OLD/'collect_original.py').read_text()),(s,changes,(OLD/'review_original.py').read_text())]:
 for z in reversed(recipes):
  assert current.count(z['new'])==z['count'] if z['new'] else True
  if z['new']:current=current.replace(z['new'],z['old'])
  else:
   # The one deleted unused authority is restored at its exact parent-review entry.
   anchor="'parent_original_review':read(ROOT/'research_cache/odd_seven_and_seven_four_original_review/REVIEW_odd78.json')"
   assert current.count(anchor)==1;current=current.replace(anchor,anchor+z['old'])
 assert current==original
(OUT/'collect_original.py').write_text(c);(OUT/'review_original.py').write_text(s);shutil.copyfile(OLD/'evidence_core.py',OUT/'evidence_core.py')
r={'schema':'p196-odd-eight-original-review-exact-derivation-v1','baseline_collector':pin((OLD/'collect_original.py').read_bytes()),'baseline_checker':pin((OLD/'review_original.py').read_bytes()),'collector_recipes':cr,'checker_recipes':changes,'current_collector':pin(c.encode()),'current_checker':pin(s.encode()),'forward_inverse_exact':True,'native':0};(OUT/'DERIVATION.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({'collector':pin(c.encode()),'checker':pin(s.encode()),'recipes':len(cr)+len(changes)}))
