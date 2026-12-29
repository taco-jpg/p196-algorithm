"""Focused composition review; does not run either imported proof or Lean."""
from pathlib import Path
import hashlib,json,re,sys
root=Path(__file__).resolve().parent
data=json.loads((root/'AUTHOR_INPUT.json').read_text())
checks=[]
def need(label,value,evidence=None):
 row={'label':label,'pass':bool(value)}
 if evidence is not None:row['evidence']=evidence
 checks.append(row)
 if not value:raise AssertionError(label)
def norm(s):return re.sub(r'\s+',' ',s).strip()
def pin(s):
 b=s.encode();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def head(s,n):
 m=re.search(r'^(?:private )?theorem '+re.escape(n)+r'\b',s,re.M);assert m
 return s[m.start():s.index(' := by',m.start())]
def run():
 c=data['construction'];s=data['source']['text'];a=data['audit']['text'];proof=c['proof']['text']
 for key in ['source','audit','foundation','accepted_MLow_result']:
  need('whole input identity '+key,pin(data[key]['text'])==data[key]['git_blob'])
 need('selected source745a',pin(s)=='745a7e92c76f1d59dec1b6b9ab63df1185be0554')
 need('selected audit e5d91',pin(a)=='e5d91c1cce48022bdd3d5a954e2d04dae1994c0d')
 need('accepted exact old source',pin(c['old_source']['text'])=='2684428a88ce6f656b5feffe1e293248c9ac46e2')
 need('selected corrected bound',pin(c['bound_source']['text'])=='e3baa2957c574d3ab78062b3af9f965ed56696a0')
 need('two exact imports',re.findall(r'^import (.+)$',s,re.M)==['P196.Direct196Nongrowth.M2247LowNParents','P196.Direct196Nongrowth.N1123FifthUpperBound'])
 need('qualified source-only', 'SOURCE_ONLY_UNCOMPILED' in s)
 need('no forbidden proof placeholders',not re.search(r'\b(sorry|admit|axiom|native_decide)\b',re.sub(r'/\-.*?\-/','',s,flags=re.S)))
 newhead=head(s,'m_2247_low_late_nongrowing_nine')
 oldhead=head(c['old_source']['text'],'m_2247_low_n_parents')
 need('old header literal authority',oldhead==c['old_full12_header'])
 need('new header frozen literal',newhead==c['new_full12_header'])
 oldbind=oldhead.split(' :\n    6 ≤ K',1)[0]
 newbind=newhead.split(' :\n    (\n',1)[0]
 expected=oldbind.replace('theorem m_2247_low_n_parents','theorem m_2247_low_late_nongrowing_nine',1).replace('(ht : 1 ≤ t)','(ht : 2 ≤ t)',1)
 need('only caller age changes',newbind==expected)
 need('full12 original callers retained',data['audit_arguments']==['n','t','hn','ht','r','m','N','K','hr','hm','hK','hWord'])
 need('entire parent explicitly grouped', ' :\n    (\n'+c['old_result_literal']+'\n    ) ∧\n'+c['new_consequence'] in newhead)
 need('parent type exact literal',oldhead.endswith(c['old_result_literal']))
 need('full audit type literal',newhead.replace('theorem m_2247_low_late_nongrowing_nine','example',1)+' := by' in a)
 need('full audit application',norm('exact P196.Direct196Nongrowth.M2247LowLateNongrowingNine.m_2247_low_late_nongrowing_nine '+' '.join(data['audit_arguments'])) in norm(a))
 need('full axiom/check queries', '#check P196.Direct196Nongrowth.M2247LowLateNongrowingNine.m_2247_low_late_nongrowing_nine' in a and '#print axioms P196.Direct196Nongrowth.M2247LowLateNongrowingNine.m_2247_low_late_nongrowing_nine' in a)
 need('proof frozen literal',s.count(proof)==1)
 for call in data['calls']:
  need('exact typed application '+call['name'],norm(call['text']) in norm(proof),call['arguments'])
 need('four applications29 operands',len(data['calls'])==4 and sum(len(x['arguments']) for x in data['calls'])==29)
 for item in data['provider_headers']:
  provider=data['foundation']['text'] if item['provider']=='foundation' else c[item['provider']]['text']
  need('imported exact public header '+item['name'],head(provider,item['name'])==item['header'])
 need('retained parent grouped constructor','refine ⟨hOld,?_⟩' in proof)
 need('parent branch projection after four common fields','rcases hOld.2.2.2.2 with hNG | hG' in proof)
 need('conditional zero only','intro hZero' in proof and c['new_consequence'].lstrip().startswith('(carry (columnSum r N) N = 0 →'))
 fields=['_hZeroOld','hNK','h0','h1','h2','h3','_hLow1','_hLow2','_hLow3','_hLow4','_hBack1','_hBack2','_hBack3','_hBack4','hTails']
 need('fifteen nongrowth fields matched',re.sub(r'\s+','', '⟨'+','.join(fields)+'⟩') in re.sub(r'\s+','',proof))
 need('six-width derived from same equal-width branch','have hK6 : 6 ≤ K := hOld.1' in proof and 'have hN6 : 6 ≤ N := by omega' in proof)
 need('positive seed passed to predecessor existence','DecimalDigits.orbit_positive n hn (t - 2)' in proof)
 need('exact earlier time','Canonical (orbit n (t - 2)) p P' in c['new_consequence'])
 need('same retained current N row in new bound','p r P N hpAt hr hN6 ⟨h0,h1,h2,h3⟩' in proof)
 need('no new original guard or reflected premise',newbind==expected and 'hGuard' not in newbind)
 need('six bound outputs retained','obtain ⟨hP5,hPGrow,hPN,hWidth,hMap,hFifth⟩ := hBound' in proof)
 need('all full map on same p/r returned','∀ i, i < N → nextColumns (columnSum p P) P i = columnSum r N i' in c['new_consequence'])
 need('width phase returned','5 ≤ P ∧ carry (columnSum p P) P = 1 ∧ P + 1 = N' in c['new_consequence'])
 need('four old nongrowing tails retained in parent',all(x in c['old_result_literal'] for x in [
  'columnSum m K 4 = 7 ∧ (columnSum r N) 4 = 13',
  'columnSum m K 4 = 8 ∧ (columnSum r N) 4 = 14',
  'columnSum m K 4 = 9 ∧ (columnSum r N) 4 = 9',
  'columnSum m K 4 = 9 ∧ (columnSum r N) 4 = 14']))
 need('growing profile remains literal','(carry (columnSum r N) N = 1 ∧ N + 1 = K' in c['old_result_literal'])
 need('free growing reflected5 remains','backCarry (columnSum r N) N 5 ≤ 1' in c['old_result_literal'])
 need('conditional inconsistent growing case only', 'have hGrow : carry (columnSum r N) N = 1 := hG.1' in proof)
 need('nine result constructor ports','⟨hNine.1,hNine.2.1,hNine.2.2.1,hNine.2.2.2,' in proof)
 need('same older witness all outputs constructor','p,P,hp,hP5,hPGrow,hPN,hWidth,hMap,hFifth⟩' in proof)
 # Only new composition arithmetic: the retained four rows are not recomputed.
 tails=[(7,13,1,1),(8,14,1,0),(9,9,0,1),(9,14,1,1)]
 for index,row in enumerate(tails):
  allowed=row[1]<=11
  need('existing tail compatibility '+str(index),allowed==(index==2),{'old_correlated_row':row,'new_upper_bound':11})
 need('sole retained tail all ports',tails[2]==(9,9,0,1))
 need('age2 gives prior positive age',2-1>=1)
 need('age1 not claimed', '(ht : 2 ≤ t)' in newbind and '(ht : 1 ≤ t)' not in newbind)
 need('clock equality stated','have hTime : (t - 1) - 1 = t - 2 := by omega' in proof)
 need('clock transport uses exact equality','rw [hTime]\n      exact hp' in proof)
 # For t>=2, writing t=k+2 gives both predecessor indices k.
 need('clock symbolic normal form',{'t-2':'k','(t-1)-1':'k'}==data['clock_certificate'])
 accepted=json.loads(data['accepted_MLow_result']['text'])
 need('accepted same-object continuation receipt',accepted['status']=='CONTINUATION_TWO_PASS_EXACT_SAME_OBJECT')
 need('both continued stages passed',[x['status'] for x in accepted['stages']]==['PASS','PASS'])
 need('no accepted proof replay in this comparison',data['old_proof_replays']==0)
 need('N1123 source-only qualification retained',c['bound_qualification']['status']=='SOURCE_ONLY_UNCOMPILED')
 return {'schema':'direct386-MLow-late-consumer-author-report-v1','status':'PASS_SOURCE_API_COMPOSITION_ONLY_NOT_COMPILED','checks_passed':len(checks),'checks':checks,'source':pin(s),'audit':pin(a),'full_arity':12,'typed_calls':4,'typed_arguments':29,'audit_arguments':12,'whole_parent_retained':True,'same_original_rows':['r','N','m','K'],'selected_conditional_tail':[9,9,0,1],'age_lower_bound':2,'comparisons':1,'failed_comparisons':0,'old_proof_replays':0,'native':0,'limitations':['No Lean elaboration/kernel claim','Imported corrected N1123 remains source-only','MLow accepted result is reused without execution','Not asserted at t=1']}
try:report=run()
except Exception as e:
 report={'status':'FAIL','error':repr(e),'checks':checks,'native':0}
 with (root/'AUTHOR_REPORT.FAIL.json').open('x') as f:f.write(json.dumps(report,indent=2)+'\n')
 print(json.dumps({'status':'FAIL','error':repr(e)}));sys.exit(1)
with (root/'AUTHOR_REPORT.json').open('x') as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','checks_passed','full_arity','typed_arguments','native']}))
