from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/frontier_low_four_nine_peer'
P=D/'packet';P.mkdir(parents=True,exist_ok=True)
F=R/'frontier_pending/phase13_low_four_nine'
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin
checks=[]
def ck(n,b):
 checks.append({'name':n,'pass':bool(b)})
 assert b,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n'
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
source=(F/'source/P196/W20ScalarT240/Terminal13LowFourNineExcluded.lean').read_text()
api_text=(F/'API.json').read_text();api=json.loads(api_text)
ck('subject identity',pin(source)['git_blob']=='f711352227e1bc87c457af2e02764f127f1b5791')
ck('author API identity',pin(api_text)['git_blob']=='83bc80ed3af41d3286e18d51c020e224a872c3cc')
for s in api['whole_sources']:
 text=(F/s['path']).read_text()
 ck(s['module']+':whole identity',pin(text)==s['pin'] and text==s['source_text'])
for d in api['own']+api['called']:
 text=(F/d['source_file']).read_text()
 ck(d['module']+':'+d['name']+':source',pin(text)==d['source'])
 ck(d['module']+':'+d['name']+':span',text[d['span']['char_start']:d['span']['char_end']]==d['full'])
 ck(d['module']+':'+d['name']+':inverse',d['type']+d['separator']+d['body']==d['full'])
 for k in ['full','type','body']:ck(d['module']+':'+d['name']+':'+k,pin(d[k])==d[k+'_pin'])
ck('ordinary own and called count',len(api['own'])==22 and len(api['called'])==20 and len(api['whole_sources'])==13)
ck('all four selectors bound',re.findall(r'^#print axioms (.+)$',source,re.M)==[d['selector'] for d in api['prints']])
ck('no bypass',not re.search(r'\bsorry\b|\badmit\b|native_decide|^axiom\b',source,re.M))
for label,tokens in [
 ('early actual suffixes',['13 (by decide) 6 (by decide) hw 6','14 (by decide) 6 (by decide) hw 6','15 (by decide) 6 (by decide) hw 6','16 (by decide) 6 (by decide) hw 5']),
 ('late actual suffixes',['17 (by decide) 5 (by decide) hw 5','18 (by decide) 5 (by decide) hw 5','19 (by decide) 5 (by decide) hw 5','20 (by decide) 5 (by decide) hw 4']),
 ('exact gates',['gate13 : (9+a.val)/10=0','have upper17 : (rows.getD (base+17) []).getD 4 0≤9','e16.trans (four_nine_return a b c d gate13 limit17)','rec17.symm.trans cut17']),
 ('two actual final branches',['e20.trans (later_trace b c d)','Terminal21ThirteenNine.caps_phase21_95139_excluded','Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded','rec21.trans (ten_high _ (ports21.2.2.2.2.1 4))'])]:
 for t in tokens:ck(label+':'+t,t in source)
ck('no false phase14 suffix-zero premise','H14cut6' not in source and 'b.val=0' not in source)
ck('two new bounded kernel identities only',source.count('decide +kernel')==2)
native=R/'root_pending/checkpoint283/native/low_four_nine_first'
rt=(native/'RECEIPT.json').read_text();out=(native/'STDOUT.txt').read_text();err=(native/'STDERR.txt').read_text();r=json.loads(rt)
ck('accepted exact source',r['source_git_blob']==pin(source)['git_blob'] and r['source_bytes']==pin(source)['bytes'] and r['source_sha256']==pin(source)['sha256'])
ck('sole successful original',r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1)
ck('stdout/stderr identities',r['stdout_sha256']==pin(out)['sha256'] and r['stderr_sha256']==pin(err)['sha256'] and err=='')
observed=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M)
ck('four exact clean audits',observed==['W20ScalarT240.Terminal13LowFourNine.'+d['selector'] for d in api['prints']] and not re.search(r'sorryAx|Lean\.ofReduceBool|error:',out))
raw=Path(r['object']).read_bytes()
ck('accepted raw identity',len(raw)==r['object_bytes'] and pin(raw)['sha256']==r['object_sha256'])
save('SOURCE.lean.txt',source);save('AUTHOR_API.json',api_text)
for n,t in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('native/'+n,t)
review=save('REVIEW.json',{
 'status':'INDEPENDENT_BOUNDED_SOURCE_SAME_ROW_REVIEW_CLOSED_NO_AMENDMENT',
 'source':pin(source),'author_api':pin(api_text),'author_handoff':'d4681d0ac1fbc8deb379f02effcb09e166c2707d','author_index':'be09b3cd62a2bb4ed5eeb7014e9aa38689ff0984',
 'findings':[
  'The final theorem retains only original SAME caps/rows/base, low11 entry, actual Q13 fifth4 and sixth9. Width6 is derived from the accepted low11 boundary; no additional carry or future selection premise appears.',
  'SevenCover at actual Q13 fifth4 yields H13cut5=0. The separate accepted four/eight return supplies H17cut4=0. These facts concern the same rows/base as the actual Q13 prefix witness.',
  'The Q13 five-prefix is extended using the true sixth coefficient and SAME edge length. Its recurrence at index5 gives (9+H13cut6)/10=0. Four independent actual suffixes at13..16 cut6 produce crops6,6,6,5. H14cut6 is not assumed zero.',
  'The H17 recurrence at index4 gives the bound on its actual fifth coefficient. The new finite early implication consumes precisely this bound and the13 gate, yielding Q17[10,7,6,4,9].',
  'The generic phase17 theorem retains width5, literal prefix and H17cut4=0. Its actual recurrence at index4 forces H17cut5=0. Four separate omitted depth5 carries then produce crop depths5,5,5,4.',
  'The exact later formula is Q21[9,5,13,9+c19]. For c19=0 it calls the accepted phase21 nine exclusion. For c19=1, Q21fourth10 plus the actual bounded depth4 inlet forces H21cut3=1; the accepted thirteen-high exclusion then applies.',
  'No unknown words at different bases are identified, and every forward step uses the original caps certificate and explicit phase. The new caller does not reproduce the generic phase22 trap or add an unproved low13 carry assertion.',
  'The retained Root original is PASS6.511489s with all4 exact clean source audits, including2 empty-axiom outputs. The driver field counts2; its original receipt is preserved unchanged. The raw object identity also matches.',
  'No concrete source/specification defect was found. The reviewer made zero source changes, compiler calls, numerical diagnostics or saved-query replays.'
 ],'concrete_defects':[],'native':{'receipt':pin(rt),'stdout':pin(out),'stderr':pin(err),'raw':pin(raw),'exact_audits':4,'driver_axiom_prints':r['axiom_prints'],'elapsed_seconds':r['elapsed_seconds']},
 'reviewer_native_calls':0,'reviewer_queries':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text())
save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_BOUNDED_SOURCE_PEER_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'FRONTIER_LOW13_FOUR_NINE_INDEPENDENT_PEER_CLOSED','source':pin(source),'review':review,'index':index,'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'own_declarations':22,'called_declarations':20,'whole_sources':13,'exact_audits':4,'reviewer_native_calls':0,'reviewer_queries':0})
print(json.dumps({'handoff':handoff,'index':index,'review':review,'checks':len(checks),'files':len(files)+2}))
