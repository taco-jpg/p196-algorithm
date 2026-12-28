from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase49_actual_four_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
F=R/'frontier_pending/phase49_triple_actual'
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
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
s=(F/'source/P196/W20ScalarT240/Terminal49TripleFutureActual.lean').read_text()
at=(F/'packet/API.json').read_text();api=json.loads(at)
ck('exact subject',pin(s)['git_blob']=='a485e6d060884534f137cfb9f433eeae77bbeddd')
ck('exact author API',pin(at)['git_blob']=='ad04be7bd719dda79b6089b71e10ae76101e660f')
for w in api['whole_sources']:
 text=read_author(w['path'])
 ck(w['module']+':whole',text==w['source_text'] and pin(text)==w['pin'])
for d in api['own']+api['called']:
 text=read_author(d['source_file'])
 ck(d['module']+':'+d['name']+':source',pin(text)==d['source'])
 ck(d['module']+':'+d['name']+':span',text[d['span']['char_start']:d['span']['char_end']]==d['full'])
 ck(d['module']+':'+d['name']+':inverse',d['type']+d['separator']+d['body']==d['full'])
 for k in ['full','type','body']:ck(d['module']+':'+d['name']+':'+k,pin(d[k])==d[k+'_pin'])
ck('complete author counts',len(api['own'])==13 and len(api['called'])==26 and len(api['whole_sources'])==19)
ck('no bypass',not re.search(r'\bsorry\b|\badmit\b|native_decide|^axiom\b',s,re.M))
ck('no new finite enumeration','decide +kernel' not in s)
for token in ['Terminal25WidthBoundary.caps_width_four width rows hc',
 'Terminal45TripleFuture.caps_phase49_one_forces_phase47_phase51_one',
 'width rows hc base hb (early.acut.symm.trans hu)).2',
 'second_subtract y49.val u.val v.val','rw [early.q49,yformula]',
 'OuterSecond53.caps_second_trace width rows hw hc k',
 'simpa only [LateTrace,highCarryAt,time53,time55,time56]',
 '49 (by decide) 3 (by decide) hw 3','50 (by decide) 3 (by decide) hw 3',
 '51 (by decide) 3 (by decide) hw 3','52 (by decide) 3 (by decide) hw 2',
 'early.acut.symm acut.symm rfl','early.ccut.symm ccut.symm (take_value _ _ 3 2',
 'q53.symm.trans pair53','small50 small51 small52 last53',
 'early := ⟨y49,b49,d49,early⟩, late := late']:
 ck('exact phase49 binding:'+token,token in s)
for d in api['own']:
 if d['name'].startswith('caps_phase49_'):
  ck(d['name']+':original caller','hc : capsB width rows=true' in d['type'] and 'base=0 ∨ base=80 ∨ base=160' in d['type'])
  ck(d['name']+':no extra gate','≤width' not in d['type'] and 'Selection' not in d['type'])
root_path=R/'root_pending/checkpoint286/source/P196/W20ScalarT240/Terminal49FourExcluded.lean'
root=root_path.read_text();ck('exact Root subject',pin(root)['git_blob']=='9f037ace4f32f30eab856aaedb93e79a312397b6')
_,root_own=parse(root,'P196.W20ScalarT240.Terminal49FourExcluded',str(root_path))
root_called=[]
for n,txt,path,wanted in [
 ('Terminal49TripleFutureActual',s,str(F/'source/P196/W20ScalarT240/Terminal49TripleFutureActual.lean'),['caps_phase49_triple_profile','ActualProfile']),
 ('Terminal49TripleFutureAlgebra',read_author('reference/Terminal49TripleFutureAlgebra.lean.txt'),read_locations['reference/Terminal49TripleFutureAlgebra.lean.txt'],['Profile','ThirdCover','profile_four_ports']),
 ('Terminal50ZeroThirteenNineExcluded',(R/'root_pending/checkpoint285/source/P196/W20ScalarT240/Terminal50ZeroThirteenNineExcluded.lean').read_text(),str(R/'root_pending/checkpoint285/source/P196/W20ScalarT240/Terminal50ZeroThirteenNineExcluded.lean'),['caps_phase50_zero_thirteen_nine_zero_excluded'])]:
 _,ds=parse(txt,'P196.W20ScalarT240.'+n,path,wanted)
 for d in ds:
  if '\nset_option ' in d['full']:
   full=d['full'].split('\nset_option ',1)[0].rstrip();d['full']=full
   d['span']['char_end']=d['span']['char_start']+len(full);d['span']['byte_end']=d['span']['byte_start']+len(full.encode())
   d['body']=full[len(d['type'])+len(d['separator']):]
   for k in ['full','type','body']:d[k+'_pin']=pin(d[k])
 root_called.extend(ds);save('root_reference/'+n+'.lean.txt',txt)
for d in root_own+root_called:
 txt=Path(d['source_file']).read_text()
 ck('Root API:'+d['module']+':'+d['name']+':source',pin(txt)==d['source'])
 ck('Root API:'+d['module']+':'+d['name']+':span',txt[d['span']['char_start']:d['span']['char_end']]==d['full'])
 ck('Root API:'+d['module']+':'+d['name']+':inverse',d['type']+d['separator']+d['body']==d['full'])
for token in ['p.q49.symm.trans q49','second_six u.val v.val',
 'rw [u0,v0,four] at reduced','Terminal49TripleFuture.profile_four_ports',
 'simpa only [u0,v0,four,ports.1] using p.reduced.2.1',
 'width rows hc base hb q50 (p.bcut.symm.trans ports.2.1)',
 '(p.ccut.symm.trans ports.2.2)',
 'Terminal49TripleFuture.ActualProfile rows base u v x a b c d h ∧',
 'p,remove_four _ _ _ p.reduced.1 hne']:
 ck('Root exact caller/port:'+token,token in root)
ck('Root no bypass or table replay',not re.search(r'\bsorry\b|\badmit\b|native_decide|decide \+kernel|^axiom\b',root,re.M))
for d in root_own:
 if d['name'].startswith('caps_phase49_'):
  ck(d['name']+':original caller','hc : capsB width rows=true' in d['type'] and 'base=0 ∨ base=80 ∨ base=160' in d['type'])
  ck(d['name']+':no hidden width/carry','(hw' not in d['type'] and '(cut' not in d['type'])
def native_binding(label,rel,source,selectors):
 nd=R/rel;rt=(nd/'RECEIPT.json').read_text();r=json.loads(rt)
 out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
 ck(label+':exact accepted source',r['source_git_blob']==pin(source)['git_blob'] and r['source_sha256']==pin(source)['sha256'] and r['source_bytes']==pin(source)['bytes'])
 ck(label+':sole original PASS',r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1)
 ck(label+':output identity',pin(out)['sha256']==r['stdout_sha256'] and pin(err)['sha256']==r['stderr_sha256'])
 observed=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M)
 ck(label+':exact clean audits',observed==selectors and err=='' and not re.search(r'sorryAx|Lean\.ofReduceBool|error:',out))
 raw=Path(r['object']).read_bytes();ck(label+':raw identity',len(raw)==r['object_bytes'] and pin(raw)['sha256']==r['object_sha256'])
 for n,t in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('native/'+label+'/'+n,t)
 return {'receipt':pin(rt),'stdout':pin(out),'stderr':pin(err),'raw':pin(raw),'elapsed_seconds':r['elapsed_seconds'],'clean_audits':len(observed)}
na=native_binding('Phase49Actual','root_pending/checkpoint286/native/phase49_actual_first',s,[x if isinstance(x,str) else x['selector'] for x in api['prints']])
nr=native_binding('Phase49Four','root_pending/checkpoint286/native/phase49_four_first',root,
 ['W20ScalarT240.Terminal49Four.'+x for x in re.findall(r'^#print axioms (.+)$',root,re.M)])
save('SUBJECT_ACTUAL.lean.txt',s);save('SUBJECT_FOUR.lean.txt',root);save('AUTHOR_API.json',at)
root_api=save('ROOT_COMPLETE_API.json',{'own':root_own,'called':root_called,'source':pin(root),'source_text':root})
review=save('REVIEW.json',{'status':'BOUNDED_INDEPENDENT_SAME_ROW_CALLER_REVIEW_CLOSED_NO_AMENDMENT',
 'subjects':[pin(s),pin(root)],'author_api':pin(at),'root_api':root_api,
 'author_index':'0afcd7dbac5406265f9fc8532c9aac8be876de3d',
 'findings':[
  'Phase49 Actual preserves only original caps/rows/base. Its width3 is derived from accepted global width4, and u1 implies v1 is discharged from the accepted phase45 caller with actual H49/H51cut2 fields.',
  'The natural subtraction in the row49 second coefficient is justified by the full early49 identity y+5*u=6+2*v. The same accepted pair profile supplies row50/51/52 pairs and row53 head12.',
  'The existing OuterSecond53 trace is reused with k:Fin3 and base=80*k. Exact time equalities normalize phases53/55/56; highCarryAt is unfolded only to match that already accepted trace. Both alternatives bind the same physical H53cut2, not a free bit.',
  'The new actual49..52 depth3 suffixes a,b,c,d remain distinct from old cuts2 u,v and actual H53cut2 h. The last moving52 edge crops3 to2; every edge uses the same original rows/base.',
  'Recurrence index2 at rows49 and51 supplies the two finite gates with their actual depth3 inlets. The smaller row50/51/52 premises are exact crops of those same rows, and row53 equality joins the transport to its independently retained actual pair.',
  'The full early49 ActualProfile and complete OuterSecond53 trace remain inside the output ActualProfile. The numerical third cover is only its accepted pure projection; no trace, selection, or carry premise is added.',
  'Root four-exclusion starts from actual Q49.take3=[10,6,4]. Its scalar helper forces u=v=0 from the same row49 second equality, while the third equality supplies x=4. It then applies profile_four_ports to that exact reduced profile.',
  'The selected pure ports are a49cut3=1,b50cut3=0,c51cut3=0. They force actual Q50.take3=[0,13,9]; the Root caller passes only the SAME actual H50/H51cut3 zeros to the accepted nonadvancing shifted50 dual obstruction. No moving destination-index substitution is used.',
  'RegularThirdCover removes only the (u,v,x)=(0,0,4) arm. The regular profile retains the entire original ActualProfile, and its final numeric cover uses the exact actual u/v/x bindings.',
  'Both exact Root originals already passed: Phase49 Actual10.325204s/two clean and Four1.301648s/three clean. Exact retained outputs and raw objects match. No concrete source/specification defect was found; no source, native, or numerical query was changed or replayed.'
 ],'defects':[],'native':[na,nr],'reviewer_native_calls':0,'reviewer_queries':0,'reviewer_source_edits':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_BOUNDED_SOURCE_PEER_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'PHASE49_ACTUAL_AND_FOUR_PEER_CLOSED','subjects':[pin(s),pin(root)],'review':review,'index':index,
 'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'author_own':13,'author_called':26,'author_whole':19,
 'root_own':len(root_own),'root_called':len(root_called),'audits':5,'reviewer_native_calls':0,'reviewer_queries':0})
print(json.dumps({'handoff':handoff,'index':index,'review':review,'root_api':root_api,'checks':len(checks),'files':len(files)+2}))
