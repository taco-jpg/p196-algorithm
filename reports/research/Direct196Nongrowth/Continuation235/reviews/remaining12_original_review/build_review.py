#!/usr/bin/env python3
"""Derive a bounded DATA-only original12 reviewer from the frozen original11 reviewer."""
import hashlib,json,shutil
from pathlib import Path
ROOT=Path('/workspace/scratch/ab208c869d0b')
OLD=ROOT/'research_cache/remaining_original_reviews'
OUT=Path(__file__).parent
def pin(x):return {'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()}
recipes=[]
def change(s,a,b,n=1):
 assert s.count(a)==n,(a,s.count(a),n)
 recipes.append({'old':a,'new':b,'count':n})
 return s.replace(a,b)
c=(OLD/'collect_repaired11.py').read_text()
assert pin(c.encode())['git_blob']=='027e07ee130abfa7e20a3c220047824aab38cdfb'
c=change(c,"assert index=='11'","assert index=='12'")
c=change(c,"f'{prior:02d}'/'attempt1'","f'{prior:02d}'/('attempt2' if prior==11 else 'attempt1')")
c=change(c,'remaining11_delimiter_review/REVIEW.json','remaining12_delimiter_review/REVIEW.json')
c=change(c,'remaining11_delimiter_r1/SOURCE_PACKET.json','remaining12_delimiter_r1/SOURCE_PACKET.json')
insert="""cases['12']['corrected11']={
 'review':projection(ROOT/'research_cache/remaining_original_reviews/ORIGINAL_11_REVIEW.json',lambda v:{k:v[k] for k in ['status','module','check_count','finding_count','source','audit','object','source_owner','original_activation','original_result','current_source_authority','source_repair_packet','prior_failed_original']}),
 'repair_packet':read(ROOT/'research_cache/remaining11_delimiter_r1/SOURCE_PACKET.json',False),
 'failed_result':read(ROOT/'research_cache/actual_remaining_native/11/attempt1/RESULT.json')}
"""
c=change(c,"out={'schema':",insert+"out={'schema':")
collector_recipes=recipes[:];recipes=[]
s=(OLD/'review_repaired11.py').read_text()
assert pin(s.encode())['git_blob']=='2193caa6f8ccd187674d1cd8a4e52c4d51fa34b7'
s=change(s,"assert index=='11'","assert index=='12'")
s=change(s,"'b5f3d0c751eb982ebaa24cb14e8e4848a0ae6c1a'","'dd53477502784c0c5254cf55b8e71a9f15a89f30'")
s=change(s,"'ab27368a46096424e5c9111e87845ee2e9a5afd2'","'aa25184fc52b1994f5ca260d1a4412599584a9ea'")
s=change(s,"peer['check_count']==91 and peer['finding_count']==10","peer['check_count']==96 and peer['finding_count']==11")
s=change(s,"'a3271d5b5110044c5a171f9570c0462ee167c4d2'","'efa99e57bd85bb62512ef9ade0637d873dc8fd37'")
s=change(s,"audit.count(newlet)==1","audit.count(newlet)==3")
s=change(s,"replace(oldlet,newlet,1)","replace(oldlet,newlet)",4)
s=change(s,"a['scope']['old_modules']==74","a['scope']['old_modules']==76")
marker=" r.ok('Every supplier has an exact existing authority',set(authorities)==set(olds))"
addition=""" d11=v['corrected11'];p11=d11['review']['projection'];dep11=a['corrected_dependency11'];n11=p11['module'];path11='work/'+n11.replace('.','/')
 r.ok('Repaired11 completed-original review is the exact existing authority',d11['review']['git_blob']=='7b0e609e29729b3f9265f67b19cff7ec59bd66a8' and d11['review']['whole_body_actually_read'] and p11['check_count']==1045 and p11['finding_count']==22 and p11['source_owner']==dep11['source_owner']=='b5f3d0c751eb982ebaa24cb14e8e4848a0ae6c1a')
 r.ok('Repaired11 actual source object and successful result are selected',core(f[path11+'.lean'])==p11['source']==authorities[n11]['source'] and core(f[path11+'.olean'])==p11['object']==authorities[n11]['object'] and core(dep11['actual_original'])==p11['original_result'] and any(z.get('module')==n11 and z.get('result')==p11['original_result'] for z in special))
 r.ok('Repaired11 failed original remains distinct',core(dep11['repair'])==core(d11['repair_packet'])==p11['source_repair_packet'] and core(dep11['preserved_failure'])==core(d11['failed_result'])==p11['prior_failed_original']['RESULT.json'] and j(d11['failed_result'])['status']=='FAILED' and dep11['actual_original']['git_blob']!=dep11['preserved_failure']['git_blob'])
"""
s=change(s,marker,addition+marker)
s=change(s,'exact91+10 delimiter review','exact96+11 delimiter review')
s=change(s,'A single semicolon in both source and expanded type is the only current source/audit change.','Exactly three semicolons in the source and three corresponding expanded-audit positions are the only source/audit changes.')
oldfinding='Reviewer-only first serialization failed after all substantive guards because a local supplier-loop variable shadowed the failed-file map; the map alias was made explicit, with the failed checker and error preserved.'
s=change(s,oldfinding,'The exact prior original11 reviewer is reused by a recorded forward/inverse recipe; its earlier harness history remains immutable in the prior review.')
s=change(s," report=r.report("," findings.append('The repaired original11 dependency is selected explicitly from attempt2; its successful result, complete prior review and failed attempt1 remain separately bound.')\n report=r.report(")
s=change(s,"historical_endpoint_source_pin=oldmeta['source'])","historical_endpoint_source_pin=oldmeta['source'],corrected_dependency11_review=core(d11['review']),corrected_dependency11_projection=p11)")
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'collect_original.py').write_text(c)
(OUT/'review_original.py').write_text(s)
shutil.copyfile(OLD/'evidence_core.py',OUT/'evidence_core.py')
rr={'schema':'p196-remaining12-original-review-exact-derivation-v1','baseline_collector':pin((OLD/'collect_repaired11.py').read_bytes()),'baseline_checker':pin((OLD/'review_repaired11.py').read_bytes()),'collector_recipes':collector_recipes,'checker_recipes':recipes,'current_collector':pin(c.encode()),'current_checker':pin(s.encode()),'native':0}
for text,steps,base in [(c,collector_recipes,(OLD/'collect_repaired11.py').read_text()),(s,recipes,(OLD/'review_repaired11.py').read_text())]:
 for q in reversed(steps):
  assert text.count(q['new'])==q['count'],q['new']
  text=text.replace(q['new'],q['old'])
 assert text==base
(OUT/'DERIVATION.json').write_text(json.dumps(rr,indent=2)+'\n')
print(json.dumps({'status':'EXACT_FORWARD_AND_INVERSE','collector':pin(c.encode()),'checker':pin(s.encode()),'recipes':len(collector_recipes)+len(recipes),'native':0}))
