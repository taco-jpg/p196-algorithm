from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/frontier_phase45_triple_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
F=R/'frontier_pending/phase45_triple_actual'
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin
checks=[]
def ck(n,b):
 checks.append({'name':n,'pass':bool(b)})
 assert b,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n'
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
read_locations={}
def read_author(rel):
 p=F/rel
 if not p.is_file():p=F/'packet'/rel
 assert p.is_file(),rel
 read_locations[rel]=str(p)
 return p.read_text()
s=(F/'source/P196/W20ScalarT240/Terminal45TripleFutureActual.lean').read_text()
at=(F/'packet/API.json').read_text();api=json.loads(at)
ck('exact subject',pin(s)['git_blob']=='b8184dee5dfccb7898f8de99e766f9a78a528721')
ck('exact author API',pin(at)['git_blob']=='372d7c59505e251a24b6cfdc677829a2e43807f1')
for w in api['whole_sources']:
 text=read_author(w['path'])
 ck(w['module']+':whole',text==w['source_text'] and pin(text)==w['pin'])
for d in api['own']+api['called']:
 text=read_author(d['source_file'])
 ck(d['module']+':'+d['name']+':source',pin(text)==d['source'])
 ck(d['module']+':'+d['name']+':span',text[d['span']['char_start']:d['span']['char_end']]==d['full'])
 ck(d['module']+':'+d['name']+':inverse',d['type']+d['separator']+d['body']==d['full'])
 for k in ['full','type','body']:ck(d['module']+':'+d['name']+':'+k,pin(d[k])==d[k+'_pin'])
ck('complete author counts',len(api['own'])==11 and len(api['called'])==31 and len(api['whole_sources'])==14)
ck('no bypass',not re.search(r'\bsorry\b|\badmit\b|native_decide|^axiom\b',s,re.M))
ck('no new finite enumeration','decide +kernel' not in s)
for token in ['Terminal25WidthBoundary.caps_width_four width rows hc',
 'common_complement _ _ _ early.reduced.1 shared',
 'Terminal41TripleFuture.caps_phase43_one_forces_phase47_one',
 'jcut.symm.trans hj','rw [early.q45,early.reduced.2.1]',
 '45 (by decide) 3 (by decide) hw 3','46 (by decide) 3 (by decide) hw 3',
 '47 (by decide) 3 (by decide) hw 3','48 (by decide) 3 (by decide) hw 2',
 'early.acut.symm acut.symm rfl','early.ccut.symm ccut.symm (take_value _ _ 3 2',
 'gate_complement _ _ _ quotient45 early.reduced.1',
 'congrArg headDigit (q49.symm.trans late.q49)',
 'rw [←q49,late.q49]','small46 small47 small48 head49 gate49',
 'pcut := late.acut, hcut := late.ccut',
 'early := ⟨v45,a45,b45,d45,early⟩','late := ⟨v49,b49,d49,late⟩']:
 ck('exact same-row binding:'+token,token in s)
for d in api['own']:
 if d['name'].startswith('caps_'):
  ck(d['name']+':original caller','hc : capsB width rows=true' in d['type'] and 'base=0 ∨ base=80 ∨ base=160' in d['type'])
  ck(d['name']+':no width/selection premise','≤width' not in d['type'] and 'Selection' not in d['type'])
native=R/'root_pending/checkpoint285/native/phase45_actual_first'
rt=(native/'RECEIPT.json').read_text();r=json.loads(rt);out=(native/'STDOUT.txt').read_text();err=(native/'STDERR.txt').read_text()
ck('accepted exact source',r['source_git_blob']==pin(s)['git_blob'] and r['source_bytes']==pin(s)['bytes'] and r['source_sha256']==pin(s)['sha256'])
ck('sole accepted original',r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1)
ck('exact retained outputs',pin(out)['sha256']==r['stdout_sha256'] and pin(err)['sha256']==r['stderr_sha256'])
observed=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M)
ck('three exact clean prints',observed==[x['selector'] for x in api['prints']] and len(observed)==3 and err=='' and not re.search(r'sorryAx|Lean\.ofReduceBool|error:',out))
raw=Path(r['object']).read_bytes();ck('accepted raw identity',len(raw)==r['object_bytes'] and pin(raw)['sha256']==r['object_sha256'])
save('SOURCE.lean.txt',s);save('AUTHOR_API.json',at)
for name,text in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('native/'+name,text)
review=save('REVIEW.json',{
 'status':'INDEPENDENT_BOUNDED_SOURCE_SAME_ROW_REVIEW_CLOSED_NO_AMENDMENT',
 'source':pin(s),'author_api':pin(at),'author_handoff':'a41f0e13cf242d3cb86d4e80b5395655e129ff3e','author_index':'14e12ab2913ba8bd25d119f6a1e69825ae77d6fd',
 'findings':[
  'All three public endpoints retain original SAME caps/rows/base. Width3 is derived internally from accepted global width4; neither a width nor a later Selection gate is added to the public caller.',
  'The early45 pair profile retains its exceptional phase45 head index j and its independent actual H45cut2 and H47cut2 inlets. The two complement equalities identify j with actual H43cut2. No constant phase45 head replaces the actual 4+5*j expression.',
  'The accepted phase41 implication internally discharges j=1 implies r=1 after identifying r with the SAME actual H47cut2. It is not an extra premise supplied by the caller.',
  'Four actual edges45..48 use distinct depth3 suffixes a,b,c,d with crop lengths3,3,3,2. Old pair-profile depth2 carries remain distinct; phase48 uses its true moving crop.',
  'The phase45 recurrence at literal index2 joins actual third x and actual depth3 a to old actual H45cut2; the complement equation supplies the finite gate (x+a)/10+j=1. The phase47 recurrence likewise joins its actual third and depth3 c to old actual H47cut2 r.',
  'The small row46/47/48 premises come from cropping the corresponding full actual row equations. The row49 head and coefficient gate compare the same physical row49 with the independently retained late49 profile.',
  'The late49 profile keeps its own actual H49cut2 and H51cut2 inlets p,h and coefficient identity v49+5*p=6+2*h. Exact row49 equality supplies that identity to the accepted finite certificate without an assumed row identification.',
  'ActualProfile retains complete early45 and late49 witnesses, all full correlated output rows46..49, the actual third x, and every named suffix. Distinct bases and unknown rows remain separate.',
  'The third cover and H49cut2one implies H47cut2one and H51cut2one endpoints only project the accepted pure Profile. No fresh finite classification, saved-query replay, or hidden future-row gate occurs in this adapter.',
  'The exact Root original is PASS with three standard clean audits and the matching 473984-byte raw object. This bounded review found no concrete source/specification defect and changed no source.'
 ],'defects':[],
 'native':{'receipt':pin(rt),'stdout':pin(out),'stderr':pin(err),'raw':pin(raw),'elapsed_seconds':r['elapsed_seconds'],'exact_clean_audits':3},
 'author_file_read_locations':read_locations,
 'reviewer_native_calls':0,'reviewer_queries':0,'reviewer_source_edits':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_BOUNDED_SOURCE_PEER_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'FRONTIER_PHASE45_TRIPLE_ACTUAL_PEER_CLOSED','source':pin(s),'review':review,'index':index,
 'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'own':11,'called':31,'whole':14,'audits':3,'reviewer_native_calls':0,'reviewer_queries':0})
print(json.dumps({'handoff':handoff,'index':index,'review':review,'checks':len(checks),'files':len(files)+2}))
