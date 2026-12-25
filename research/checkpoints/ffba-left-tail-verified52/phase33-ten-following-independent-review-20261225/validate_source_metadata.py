#!/usr/bin/env python3
"""Read-only source/API checks and review evidence copies. No proof execution."""
from pathlib import Path
import hashlib,json,re
B=Path('/workspace/library-files/.p196-ffba-runtime39-private');OUT=B/'source_reviews48/phase33_ten_following/packet';SUP=B/'phase33_ten_sources47'
H=lambda b:hashlib.sha256(b).hexdigest();C=[]
def ck(n,b):
 C.append({'label':n,'passed':bool(b)})
 if not b:raise AssertionError(n)
def save(n,v):
 d=v if isinstance(v,bytes) else (json.dumps(v,ensure_ascii=False,indent=2,sort_keys=True)+'\n').encode();p=OUT/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(d)
 return {'path':n,'bytes':len(d),'sha256':H(d)}
def heads(s):
 return {m.group(1):s[m.start():s.index(':= by',m.start())+5] for m in re.finditer(r'(?m)^(?:private )?theorem\s+(\w+)',s)}
def imports(s):return re.findall(r'(?m)^import\s+(\S+)\s*$',s)
def cut(s,a,z):return s[s.index(a):s.index(z,s.index(a))].strip()
def main():
 ck('fresh review directory',not OUT.exists());OUT.mkdir(parents=True)
 d=(B/'root48/phase33_ten_following/RootEightPhaseThirtyThreeTenFollowing.lean').read_bytes();s=d.decode()
 ck('subject SHA and bytes',H(d)=='0d328d229645e7b20c62b0c5c2953e4ba82697cbe72e1142362a24a8a03b94f1' and len(d)==6592)
 ck('subject blob',hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()=='73f1d8165025fe5147b26f16b027c32d176c559b');save('source.lean',d)
 cb=(B/'accepted546_original_annex/core546.json').read_bytes();core=json.loads(cb);by={r['module']:r for r in core['pairs']}
 ck('exact adopted546',H(cb)=='bdd9c6d539776010957f2b3605ed8f2f4fdd42ef66c3ce9c7df2766e9988b12e' and len(by)==core['accepted_count']==546);save('core546.json',cb)
 rb=(B/'accepted546_original_annex/review.json').read_bytes();ck('exact original546 review',H(rb)=='6082e34078770fb99bcb1100f0f10f602cc715288580423e0722f84839e107bc');save('accepted546_review.json',rb)
 ns=['RootEightPhaseThirtyThreeTenSources','RootEightPhaseThirtyEightPhysical','RootEightPhaseEighteenPrefix','RootEightPhaseFifteenTwelveNineNineLater','RootEightPhaseFifteenTwelveOneSecond'];ns=['P196.UniformCapLeftTailDynamics.'+n for n in ns]+['P196.N152CarrySeparation.'+n for n in ['NeutralRunInverse','TraceExit','CarrySeparation','TerminalPrefixProduct']]
 texts={};pins=[]
 for n in ns:
  b=(SUP/(n.replace('.','/')+'.lean')).read_bytes();t=b.decode();a=by[n];short=n.split('.')[-1];texts[short]=t
  ck('accepted source '+n,H(b)==a['source_sha256']);ck('exact source imports '+n,imports(t)==a['imports']);pins.append({'module':n,'file':save('support/'+short+'.lean.txt',b),'accepted_tuple':a})
 ck('sole genuine90c direct import',imports(s)==[ns[0]] and by[ns[0]]['object_sha256']=='4d4847c08650594640cc4323c67a3e28f1e17e8d5cb8b9ded42e09cab0a09b0f')
 own=heads(s);eps=['phase36_two_nine_reverse_one_impossible','phase31_trace_phase33_ten_following','returning_phase33_ten_following'];ck('three complete public headers',list(own)==eps);ck('three endpoint audits',re.findall(r'(?m)^#print axioms (\S+)$',s)==eps)
 ck('no admitted proofs',not re.search(r'\b(sorry|admit|axiom)\b',s));ck('unchanged resource limits','set_option maxHeartbeats 4000000' in s and 'set_option maxRecDepth 10000' in s)
 tr=cut(texts['RootEightPhaseThirtyEightPhysical'],'abbrev PhaseThirtyOneThirtyEightTrace','\ntheorem returning_phase31_thirty_eight_trace');fs=[x.strip() for x in tr.split(':=',1)[1].split('∧')]
 sel=[x.strip() for x in re.search(r'obtain ⟨([^⟩]+)⟩ := htrace',s,re.S).group(1).split(',')];ck('complete24-field trace extraction',len(fs)==len(sel)==24)
 expected={14:('hrow36','Q 36=N152CarrySeparation.NeutralRunInverse.aligned (Q 35) 0 1'),17:('h36','bounded (Q 36)'),18:('hm36','phase18Prefix (Q 36)=Q 37++[4]'),24:('hr37','exitCarry (Q 37).tail.reverse 0=0')}
 for i,(n,t) in expected.items():ck('true actual trace field '+str(i),sel[i-1]==n and re.sub(r'\s+','',fs[i-1])==re.sub(r'\s+','',t))
 p=texts['RootEightPhaseThirtyThreeTenSources']
 for row in ['(b=8 ∧ c=1 ∧ u=18)','(u=9 ∧ q=0 ∧ v=9 ∧ g=1)','(u=9 ∧ q=1 ∧ v=10)','(u=18 ∧ v=9 ∧ g=1)']:ck('exact accepted row '+row,row in p)
 req={'RootEightPhaseThirtyThreeTenSources':['phase31_trace_phase33_ten_sources'],'RootEightPhaseThirtyEightPhysical':['returning_phase31_thirty_eight_trace'],'RootEightPhaseFifteenTwelveOneSecond':['reverse_digits_cons'],'NeutralRunInverse':['aligned_cons','exit_append','exit_bound'],'CarrySeparation':['digits_length']};api={}
 for n,ks in req.items():
  hh=heads(texts[n]);api[n]={}
  for k in ks:ck('complete imported API '+k,k in hh);api[n][k]=hh[k]
 al=cut(texts['RootEightPhaseFifteenTwelveNineNineLater'],'macro "ffba_twelve_nine_nine_reverse_digits_cons"','\n/-- The complete')
 ck('true private alias module','P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond' in al);ck('true private alias name','UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons' in al)
 ck('one same parent witness',s.count('phase31_trace_phase33_ten_sources Q htrace h10')==1);ck('whole physical trace preserved','PhaseThirtyOneThirtyEightTrace Q ∧ TenFollowingTrace Q' in own[eps[2]])
 ck('nil and singleton A cuts',s.count('| nil =>')==2 and 'have hRlen : R.length=K.length+1' in s);ck('terminal4 retained','R=Z++[4]' in s and 'A++[4]' in own[eps[0]])
 ck('raw W may be empty','W≠[]' not in own[eps[0]]);ck('same actual nonempty S W','bounded S ∧ S≠[]' in s and 'bounded W ∧ W≠[]' in s)
 ck('full Q36 suffix retained','Q 36=5::(exitCarry W.reverse 1)::' in s and 'aligned W 1 1' in s)
 save('own_headers.json',own);save('api_headers.json',api);save('trace_fields.json',{'full_trace':tr,'selected':{str(i):{'local':n,'actual_type':fs[i-1]} for i,(n,t) in expected.items()},'private_alias':al});save('input_bindings.json',{'subject_sha256':H(d),'support':pins,'core546_sha256':H(cb),'object_reads':0});save('validate_source_metadata.py',Path(__file__).read_bytes());save('validation.json',{'status':'PASS','checks':C,'count':len(C),'proof_calls':0,'object_reads':0,'archive_calls':0})
 print(json.dumps({'status':'PASS','checks':len(C),'path':str(OUT),'validation_sha256':H((OUT/'validation.json').read_bytes())}))
if __name__=='__main__':main()
