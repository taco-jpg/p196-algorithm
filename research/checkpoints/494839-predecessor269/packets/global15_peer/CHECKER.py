from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/root_phase15_triple_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
PRE='P196.W20ScalarT240.';checks=[];subjects=[];records=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(p,s):
 q=P/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(p,x):return txt(p,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
for name,sha,attempt,prints in [('Terminal15TripleFutureAlgebra','7417a6b8da914bfc7223642d0c20362a0802689a','phase15_triple_algebra_first',3),('Terminal15TripleFutureActual','62143fbc352dcea93881233c60b8578314dded47','phase15_triple_actual_first',4)]:
 path=R/'root_pending/checkpoint269/source/P196/W20ScalarT240'/(name+'.lean');s=path.read_text();p=pin(s);ck(name+' exact source',p['git_blob']==sha)
 source_path='source/'+(PRE+name).replace('.','/')+'.lean.txt';txt(source_path,s);own=parse(s,PRE+name,source_path)[1];records+=own
 ck(name+' no holes',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s,re.M));ck(name+' exact audit count',len(re.findall(r'^#print axioms ',s,re.M))==prints)
 nd=R/'root_pending/checkpoint269/native'/attempt;j=json.loads((nd/'RECEIPT.json').read_text());out=(nd/'STDOUT.txt').read_text();ck(name+' existing Root original accepted',j['status']=='PASS' and j['exit_code']==0 and j['source_git_blob']==sha)
 ck(name+' retained clean audits',len(re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out))==prints and 'sorryAx' not in out and 'Lean.ofReduceBool' not in out)
 receipt=txt('native/'+name+'/RECEIPT.json',(nd/'RECEIPT.json').read_text());stdout=txt('native/'+name+'/STDOUT.txt',out)
 subjects.append({'module':PRE+name,'source':p,'source_file':source_path,'reviewed_local_source':str(path),'existing_root_receipt':receipt,'existing_root_stdout':stdout,'native_calls_by_reviewer':0})
def rec(n):return next(r for r in records if r['name']==n)
A=(P/subjects[0]['source_file']).read_text();B=(P/subjects[1]['source_file']).read_text()
ck('finite gate152 bounded inputs','∀ k : Fin 2, ∀ r : Fin 19, ∀ a b : Fin 2' in rec('certificate')['type'])
ck('finite source recurrence and actual17 pair guard','(r.val+a.val)/10=k.val →' in rec('Gate')['body'] and '(row17 k r a b=[10,2] ∨ row17 k r a b=[10,7])' in rec('Gate')['body'])
ck('six profile arms and unique b condition',rec('TripleProfile')['body'].count(' ∨')==5 and rec('TripleProfile')['body'].count('b=1')==1 and 'r=14 ∧ a=0 ∧ b=1' in rec('TripleProfile')['body'])
main=rec('caps_phase15_triple_profile')
ck('global actual has original caller only',all(x in main['type'] for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)']) and all(x not in main['type'] for x in ['(hw','(hentry','Selection']))
ck('width3 discharged internally','have hw := caps_width_three width rows hc' in main['body'])
ck('same15 recurrence discharges finite k','rec15.symm.trans ka.symm' in main['body'] and 'rw [←acut] at rec15' in main['body'])
ck('same actual17 endpoint discharges pair guard','have gate17 := caps_pair17 width rows hc base hb' in main['body'] and 'rw [q17] at gate17' in main['body'])
ck('two actual edges retain exact crop',B.count('caps_forward_prefix width rows hc base hb')==2 and '15 (by decide) 3 (by decide) hw 3 (by decide)' in B and '16 (by decide) 3 (by decide) hw 2 (by decide)' in B)
ck('phase15 pair k is actual e cut2','e0.symm.trans ea' in rec('caps_pair15')['body'] and 'e1.symm.trans ea' in rec('caps_pair15')['body'])
ck('source17 refined pair has no added caller premise','Terminal17Backward.caps_phase17_refined_triple width rows hc base hb' in rec('caps_pair17')['body'])
ck('no unrelated-base row equality',all(x not in B for x in ['base+80','base + 80','rows =']))
profiles=[[11,2,0,'any'],[11,6,1,'any'],[15,9,1,'any'],[15,12,0,'any'],[15,14,0,1],[15,16,1,'any']]
report=save('REVIEW.json',{'schema':'P196_ROOT_PHASE15_TRIPLE_INDEPENDENT_SOURCE_REVIEW_V1','status':'CLOSED_NO_CONCRETE_SOURCE_OR_SPECIFICATION_DEFECT','reviewer':'/root/semantic_review','subjects':subjects,'scope':'Complete two-source mathematical/caller/specification review; retained original Root receipts inspected without compilation. Later LowClosed successor is outside this two-source review.','profile_columns':['Q15second','Q15third','H15cut3','H16cut3'],'profiles':profiles,'contract_records':[rec(n) for n in ['TripleProfile','Gate','caps_phase15_triple_profile','caps_phase15_eleven_future','caps_phase11_zero_five_future']],'supplier_contract_checks':['Terminal11SevenFuture.caps_phase11_17_future_profile binds e to actual H15cut2 and its Q15 pair to the identical rows/base. Low/high branches give k0/1 respectively.','Terminal17Backward.caps_phase17_refined_triple has only the original caps/base caller, deriving width3 internally and yielding the actual phase17 pair2or7.','Actual phase15 highCarryAt_eq uses index2 and the actual a=H15cut3, giving precisely (r+a)/10=k.','The finite row17 guard is discharged from q17 equality on the same actual phase17 prefix; the phase16 moving crop reduces depth3 to2.','Only the r14 arm fixes b=1. The other five arms deliberately retain either actual binary b.'],'findings':[],'checks':{'passed':len(checks),'failed':0},'native_calls':0,'query_calls':0,'finite_predicate_evaluations':0,'accepted_source_replays':0})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};idx=save('INDEX.json',{'files':files});hand=save('HANDOFF.json',{'schema':'P196_ROOT_PHASE15_TRIPLE_PEER_HANDOFF_V1','status':'CLOSED_NO_CONCRETE_DEFECT','review':report,'comparison':comp,'index':idx,'checks':{'passed':len(checks),'failed':0},'native_calls':0,'query_calls':0})
print(json.dumps({'review':report,'handoff':hand,'index':idx,'checks':len(checks),'files':len(files)}))
