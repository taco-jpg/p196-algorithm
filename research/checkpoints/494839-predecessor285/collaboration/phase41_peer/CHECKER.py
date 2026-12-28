from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/frontier_phase41_triple_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
F=R/'frontier_pending/phase41_triple_actual'
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin
checks=[]
def ck(n,b):
 checks.append({'name':n,'pass':bool(b)})
 assert b,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n'
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
s=(F/'source/P196/W20ScalarT240/Terminal41TripleFutureActual.lean').read_text()
at=(F/'API.json').read_text();api=json.loads(at)
ck('exact subject',pin(s)['git_blob']=='5773b82fdb2516eaed8868b500faeab6416260a7')
ck('exact author API',pin(at)['git_blob']=='da09f48d2fa508a0745ce24b3627d7cd60e04bb2')
for w in api['whole_sources']:
 text=(F/w['path']).read_text()
 ck(w['module']+':whole',text==w['source_text'] and pin(text)==w['pin'])
for d in api['own']+api['called']:
 text=(F/d['source_file']).read_text()
 ck(d['module']+':'+d['name']+':source',pin(text)==d['source'])
 ck(d['module']+':'+d['name']+':span',text[d['span']['char_start']:d['span']['char_end']]==d['full'])
 ck(d['module']+':'+d['name']+':inverse',d['type']+d['separator']+d['body']==d['full'])
 for k in ['full','type','body']:ck(d['module']+':'+d['name']+':'+k,pin(d[k])==d[k+'_pin'])
ck('complete author counts',len(api['own'])==12 and len(api['called'])==30 and len(api['whole_sources'])==14)
ck('no bypass',not re.search(r'\bsorry\b|\badmit\b|native_decide|^axiom\b',s,re.M))
ck('no new finite enumeration','decide +kernel' not in s)
for token in [
 'Terminal25WidthBoundary.caps_width_four width rows hc',
 'head_index_injective j.val w.val (late.hval.symm.trans head45)',
 'rw [late.q45,sameHead,late.reduced.2.1]',
 'simpa only [early.acut,early.ccut] using',
 '41 (by decide) 3 (by decide) hw 3',
 '42 (by decide) 3 (by decide) hw 3',
 '43 (by decide) 3 (by decide) hw 3',
 '44 (by decide) 3 (by decide) hw 2',
 'early.acut.symm acut.symm rfl',
 'early.ccut.symm ccut.symm (take_value _ _ 3 2',
 'small42 small43 small44 (q45.symm.trans pair45)',
 'hcut := late.ccut',
 'early := ⟨v,b41,d41,early⟩, late := ⟨j,v45,a45,b45,d45,late⟩']:
 ck('exact actual binding:'+token,token in s)
for d in api['own']:
 if d['name'].startswith('caps_'):
  ck(d['name']+':original caller','hc : capsB width rows=true' in d['type'] and 'base=0 ∨ base=80 ∨ base=160' in d['type'])
  ck(d['name']+':no extra width/selection','≤width' not in d['type'] and 'Selection' not in d['type'])
native=R/'root_pending/checkpoint284/native/phase41_triple_actual_first'
rt=(native/'RECEIPT.json').read_text();r=json.loads(rt);out=(native/'STDOUT.txt').read_text();err=(native/'STDERR.txt').read_text()
ck('accepted exact source',r['source_git_blob']==pin(s)['git_blob'] and r['source_bytes']==pin(s)['bytes'] and r['source_sha256']==pin(s)['sha256'])
ck('one accepted original',r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1)
ck('exact retained outputs',pin(out)['sha256']==r['stdout_sha256'] and pin(err)['sha256']==r['stderr_sha256'])
observed=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M)
ck('three exact clean prints',observed==[x['selector'] for x in api['prints']] and len(observed)==3 and err=='' and not re.search(r'sorryAx|Lean\.ofReduceBool|error:',out))
raw=Path(r['object']).read_bytes();ck('accepted raw identity',len(raw)==r['object_bytes'] and pin(raw)['sha256']==r['object_sha256'])
save('SOURCE.lean.txt',s);save('AUTHOR_API.json',at)
for name,text in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('native/'+name,text)
review=save('REVIEW.json',{
 'status':'INDEPENDENT_BOUNDED_SOURCE_SAME_ROW_REVIEW_CLOSED_NO_AMENDMENT',
 'source':pin(s),'author_api':pin(at),'author_handoff':'3ac78eb5250dccc92f9e7f3a790ecdf1f7cd6426','author_index':'8ec53701014b3b6c638509128a929b03a88ed5ea',
 'findings':[
  'The main profile and numeric cover retain only original SAME caps/rows/base; width3 is derived from accepted global width4. The final implication adds only the stated actual H43cut2one premise.',
  'The accepted phase41 pair profile binds u to actual H41cut2 and w to actual H43cut2. Its regular branch supplies the exact row42/43/44 pairs and phase45 head4+5w. No constant exceptional phase45 head is substituted.',
  'The independently obtained phase45 pair profile retains its own Fin2 head index j. Equality of the SAME actual phase45 head proves j=w; its accepted second formula supplies Q45=[4+5w,5+2h] with h=actual H47cut2.',
  'The not-both-one hypothesis for u,w is internally discharged from the accepted phase37 actual theorem using the exact early.acut and early.ccut fields. No such condition appears in the public caller.',
  'Four actual forward edges41..44 use separate actual depth3 carries a,b,c,d and crop lengths3,3,3,2. These are kept distinct from the older pair-profile depth2 inlets. The true phase44 moving crop is preserved.',
  'The two arithmetic gates use literal recurrence index2 on actual rows41 and43. They join old cuts2 u,w to the respective new cuts3 a,c; all scalarCarry arguments stay at those same phases.',
  'Every small-prefix premise of the accepted finite certificate is obtained by cropping the corresponding full actual row42/43/44 equation. The final row45 premise is the equality of the two physical projections of that same row.',
  'ActualProfile keeps the entire original early41 and late45 profiles as witnesses. Its reduced full row42..45 data and all named inlets are attached to the same rows/base, with no identification across different bases.',
  'The cover and H43cut2one implies H47cut2one endpoints are direct projections of the accepted pure Profile. No fresh finite classification, transition query, or hidden later-row gate is introduced.',
  'The exact Root original is PASS5.101563s with all three standard clean audits and matching 484224-byte raw object. This review found no concrete source/specification defect and changed no source.'
 ],'defects':[],'native':{'receipt':pin(rt),'stdout':pin(out),'stderr':pin(err),'raw':pin(raw),'elapsed_seconds':r['elapsed_seconds'],'exact_clean_audits':3},
 'reviewer_native_calls':0,'reviewer_queries':0,'reviewer_source_edits':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_BOUNDED_SOURCE_PEER_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'FRONTIER_PHASE41_TRIPLE_ACTUAL_PEER_CLOSED','source':pin(s),'review':review,'index':index,
 'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'own':12,'called':30,'whole':14,'audits':3,'reviewer_native_calls':0,'reviewer_queries':0})
print(json.dumps({'handoff':handoff,'index':index,'review':review,'checks':len(checks),'files':len(files)+2}))
