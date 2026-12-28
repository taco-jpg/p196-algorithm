from pathlib import Path
import hashlib, json, re
ROOT=Path(__file__).resolve().parent/'packet'
records=[]
def pin(text):
 b=text.encode();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def read(name):return (ROOT/name).read_text()
def check(name,value,detail=None):records.append({'check':name,'pass':bool(value),'detail':detail})
def declaration(text,name):
 m=re.search(r'(?m)^(?:private )?(?:abbrev|theorem) '+re.escape(name)+r'\b',text);assert m,name
 n=re.search(r'(?m)^(?:(?:private )?(?:abbrev|theorem) |#print |end )',text[m.end():])
 return text[m.start():m.end()+n.start() if n else len(text)]
def body(text,name):return declaration(text,name).split(':=',1)[1].strip()
def atoms(text,count):
 out=[];i=0
 while len(out)<count:
  while i<len(text) and text[i].isspace():i+=1
  start=i
  if text[i]=='(':
   depth=0
   while i<len(text):
    c=text[i];i+=1;depth+=(c=='(')-(c==')')
    if depth==0:break
  else:
   while i<len(text) and not text[i].isspace():i+=1
  out.append(text[start:i])
 return out
ids=json.loads(read('SOURCE_AND_AUDIT_IDENTITIES.json'))
s=read('source/'+ids['module'].replace('.','/')+'.lean');a=read('audit/FullTypeAudit.lean')
p=read('reference/PARENT_SOURCE.lean.txt');pa=read('reference/PARENT_LITERAL_AUDIT.lean.txt');pc=read('reference/PARENT_CORE_SOURCE.lean.txt')
st=json.loads(read('reference/HIGH100_SUPPLIER_PUBLIC_TYPES.json'));pub=json.loads(read('PUBLIC_TYPES.json'));adapt=json.loads(read('FRAME_ADAPTATION.json'))
new_name=ids['endpoint'].rsplit('.',1)[1]
old_name='actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_upper_four_six_rows_support'
check('current source exact declared identity',pin(s)==ids['source'])
check('current literal audit exact declared identity',pin(a)==ids['audit'])
check('original17 telescope and five implications preserved',pub['public_source_header'].replace(new_name,old_name,1).replace('FullHigh100Conclusion t d L','FullSixRowConclusion t d L')==declaration(p,old_name).split(' := by',1)[0])
check('full literal telescope matches public telescope',pub['public_literal_header']==pub['public_source_header'].replace('theorem '+new_name,'example',1).replace('FullHigh100Conclusion','LiteralHigh100Conclusion'))
check('17 original binders and 14 premises unchanged',ids['original_binders']==17 and ids['original_premises']==14)
check('five original implication guards unchanged',ids['outer_implications']==5)
check('no additional caller premise',ids['new_caller_premises']==[])
check('whole current parent remains first conjunct',body(s,'FullHigh100Conclusion')=='FullSixRowConclusion t d L ∧ GuardedHigh100WitnessConclusion t d L')
check('same witness retains every old result',body(s,'High100Witness')=='ExtendedWitness t d a p L V W ∧ High100GuardedPort d a p L V W')
check('same parent witness extracted explicitly','have hParent : ParentWitness t d a p L V W := hExisting.1.1' in s)
check('same Forward26 projection exact','have hForward : Forward26Witness t d a p L V W := hParent.1.1.1.1' in s)
check('same selected witnesses returned','a, p, V, W, hExisting, ?_' in s)
check('U26 one and U27 nine remain returned guards','columnSum d L 26 = 1 →\n  columnSum d L 27 = 9 →' in body(s,'High100GuardedPort'))
check('old guarded existential prefix preserved',body(s,'GuardedHigh100WitnessConclusion').replace('High100Witness','ExtendedWitness')==body(p,'GuardedExtendedWitnessConclusion'))
for n in ['row_bit','seven_index','actual_growing_data']:check('complete exact private copy '+n,declaration(s,n)==declaration(pc,n))
frame=declaration(s,'same_original_witness_high100_port');inverse=frame
for i,op in reversed(list(enumerate(adapt['operations']))):
 check('unique frame inverse operation '+str(i),inverse.count(op['after'])==1)
 inverse=inverse.replace(op['after'],op['before'],1)
check('whole adapted frame inverse recovers checked proof',inverse==declaration(pc,'same_original_witness_exit_ports'))
call='exact '+st['endpoint']+'\n'
check('one complete actual50 supplier application',frame.count(call)==1)
args=atoms(frame.split(call,1)[1],50)
expected=['(columnSum a V)','(columnSum p W)','(columnSum d L)','V','W','L','hA','hP','hUad','hTad','hRad','hQad','hB','hV26','hWV','hLW','hGrowA','hGrowP','hAP','hPU','hA0','hA24','hAl25','hP25','hPl25','hcU','hcT','hcR','hg','h0','h1','hsmall','hQ20twelve','hQ21ten','hQ22seventeen','hQ23one','hQ24nine','hQ25nine','hOne24.1','hOne24.2.1','hR23','hOne24.2.2','hU25','hT25','hR25','hUh26','hTh26','hRh26','hU26one','hU27nine']
for i,(param,actual,wanted) in enumerate(zip(st['actual_parameters'],args,expected)):
 check('actual50 argument '+str(i+1)+' '+param,actual==wanted,{'actual':actual})
check('exact count 50, no returned guard supplied as premise',len(args)==50 and len(st['actual_parameters'])==50 and len(expected)==50)
sep='(hU27nine : U 27 = 9) :\n'
check('whole actual50 source conclusion retained',body(s,'High100Result')==st['complete_source_header'].split(sep)[1].strip())
check('whole actual50 literal conclusion retained',body(a,'LiteralHigh100Result')==st['complete_literal_audit_header'].split(sep)[1].strip())
check('all twelve supplier guards retained',st['retained_conclusion_guards']==12)
check('both high100 exclusions retained','U 49≠7 ∧ (Q U L 48=3 → Q U L 49≠6)' in body(s,'High100Result'))
old_aliases=re.findall(r'(?m)^private abbrev (LiteralShare_FullAudit_\d+)\b',pa)
check('65 inherited transparent literal aliases',len(old_aliases)==65)
for n in old_aliases:check('literal parent alias exact '+n,declaration(a,n)==declaration(pa,n))
check('whole parent literal conclusion preserved',body(a,'LiteralPriorConclusion')==body(pa,'LiteralFullConclusion'))
check('full current literal bridge is Iff.rfl','FullHigh100Conclusion t d L ↔ LiteralHigh100Conclusion t d L := Iff.rfl' in a)
check('literal original17 application complete',len(atoms(a.split('('+ids['endpoint']+'\n',1)[1],22))==22)
check('no sorry, admit or new axiom',not re.search(r'\b(?:sorry|admit|axiom)\b',s+'\n'+a))
check('endpoint and bridge axiom queries retained',a.count('#print axioms ')==2 and '#print axioms full_quantified_high100_exact_iff' in a and '#print axioms '+ids['endpoint'] in a)
check('new source remains uncompiled',ids['status']=='SOURCE_ONLY_UNCOMPILED' and ids['native_executions']==0)
authority=json.loads(read('CURRENT_SOURCE_AUTHORITY.json'))
check('checked parent pair exact',authority['parent']['checked_commit']=='7eeec4a0b8512b2c7d1888e82f6f869b1cc61895' and authority['parent']['readback_commit']=='448d74b144e38349d64ecfcaee829bfd93ee853d')
check('checked high100 pair exact',authority['supplier']['checked_commit']=='2217fd6cefb44d4a8bfdce9a6ab2eb4482fcf409' and authority['supplier']['readback_commit']=='12558372e92e8687afef170cf04fffc99bee706b')
claim=json.loads(read('ACTUAL_SOURCE_CLAIM.json'))['task']
check('Root source claim frozen exact scope',claim['taskId']=='p196-f86-original17-same-witness-six-high100-attachment' and claim['agentNumber']==468 and claim['fence']==1 and claim['owner']=='bowen')
union=json.loads(read('EXACT_OBJECT_DEPENDENCY_UNION.json'))
check('89 common modules have identical bindings',union['overlapping_input_modules']==89 and union['conflicts']==[])
check('235 exact input and result objects',len(union['objects'])==235 and len({r['module'] for r in union['objects']})==235)
check('dependency union has no native or pool claim',union['global_pool_admission']==False and union['new_source_compiled']==False)
report={'schema':1,'status':'PASS_SOURCE_DATA_ONLY' if all(r['pass'] for r in records) else 'FAIL_SOURCE_DATA_ONLY','checks':len(records),'passed':sum(r['pass'] for r in records),'failed':sum(not r['pass'] for r in records),'records':records,'native_executions':0,'historical_suites_rerun':0,'source_compiled':False}
(ROOT/'AUTHOR_DATA_REPORT.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='records'},indent=2))
if report['failed']:raise SystemExit(1)
