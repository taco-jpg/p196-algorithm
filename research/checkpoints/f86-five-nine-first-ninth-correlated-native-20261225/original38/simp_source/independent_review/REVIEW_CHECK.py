"""Only source/data comparisons; no project imports or proof/model execution."""
from pathlib import Path
import json,re,hashlib
base=Path(__file__).resolve().parent
data=json.loads((base/'REVIEW_INPUTS.json').read_text())
B=data['bodies'];src=B['source']['body'];old=B['original_source']['body'];audit=B['audit']['body'];delta=json.loads(B['delta']['body'])
checks=[]
def test(n,v):
 checks.append({'check':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
def h(s):return hashlib.sha256(s.encode()).hexdigest()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':h(s),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
test('exact five spans',len(delta['spans'])==5)
f=old
for i,g in enumerate(delta['spans']):
 test('unique original span '+str(i),f.count(g['before'])==1);f=f.replace(g['before'],g['after'],1)
test('complete forward five-span delta',f==src)
f=src
for i,g in enumerate(reversed(delta['spans'])):
 test('unique current inverse span '+str(i),f.count(g['after'])==1);f=f.replace(g['after'],g['before'],1)
test('complete reverse five-span inverse',f==old)
for k in ['source','original_source','audit']:
 for field,value in pin(B[k]['body']).items():test(k+' exact '+field,delta[k][field]==value)
test('original literal audit unchanged',audit==B['original_audit']['body'])
for f in ['import ','set_option ']:
 test('unchanged '+f,[x for x in src.splitlines() if x.startswith(f)]==[x for x in old.splitlines() if x.startswith(f)])
test('recursion limit remains1024','set_option maxRecDepth 1024' in src)
headers=lambda s:re.findall(r'^(?:private )?theorem\s+[\s\S]*?:=\s*by',s,re.M)
a=headers(src);b=headers(old);test('26 complete headers count',len(a)==len(b)==26)
for i,(x,y) in enumerate(zip(a,b)):test('header unchanged '+str(i),x==y)
mark='theorem actual196_';start=src.index(mark);oldstart=old.index(mark)
test('complete2991 public suffix',src[start:]==old[oldstart:] and len(src[start:].encode())==2991)
head=src[start:src.index(':= by',start)]
end=head.index(':\n    8 ≤ L');bs=head[head.index('('):end]
ab=audit[audit.index('example')+7:audit.index(':\n    8 ≤ L')].strip()
norm=lambda s:re.sub(r'\s+','',s)
test('audit literal telescope',norm(bs)==norm(ab))
depth=count=0
for c in bs:
 if c=='(':
  if depth==0:count+=1
  depth+=1
 elif c==')':depth-=1
test('original19 binders',count==19 and depth==0)
test('three data variables and16 propositions',all('('+n+' :' in bs for n in ['t','d','L']) and count-3==16)
def block(s):return s[s.index('def FirstEighthPairs'):s.index('private theorem bit_cases')]
test('full predicate and computable instance unchanged',block(src)==block(old))
pred=block(src).split(':=',1)[1].split('\n\ninstance',1)[0].strip()
exp=head[end+1:].strip().replace('FirstEighthPairs (columnSum d L 7) (Q (columnSum d L) L 7)','('+re.sub(r'\bq\b','Q (columnSum d L) L 7',re.sub(r'\bu\b','columnSum d L 7',pred))+')')
astart=audit.index(':\n    8 ≤ L');ac=audit[astart+1:audit.index(':=',astart)].strip()
test('complete expanded ten-pair audit',norm(exp)==norm(ac))
test('U6=4 stays conclusion implication','columnSum d L 6 = 4 →' in exp and 'hUsix' not in bs)
test('audit direct endpoint and axiom command',audit.count('actual196_0001000_eleven_five_nine_eighth_first_support')==2)
test('no proof shortcuts',not re.search(r'\b(sorry|admit|native_decide|axiom)\b',re.sub(r'#print axioms[^\n]*','',src)))
for t in ['all_goals revert hB hq\n  all_goals decide','all_goals revert hA hB hC\n  all_goals decide','all_goals revert hB hC\n  all_goals decide','all_goals revert hA hB hC hGrowth hCompatible\n  all_goals decide']:
 test('exact command '+t.splitlines()[0],t in src)
test('specific hy9 rewrite','· rw [hy9] at hB hz\n      exact False.elim (second_nine_impossible b c z hb hc hB hz hC)' in src)
test('FirstEighthPairs ordinary instance','instance (u q : Nat) : Decidable (FirstEighthPairs u q) := by\n  unfold FirstEighthPairs\n  infer_instance' in src)
basic=data['basic_api']['body']
test('Compatible ordinary instance','instance (x y : Nat) : Decidable (Compatible x y) := by\n  unfold Compatible\n  infer_instance' in basic)
test('original Basic full source hash',h(basic)=='8bfd3e28e997b176a6c9a9d0a07db6591beab28f74b6d304f1f1781c94182e2f')
api=data['primary_api']
test('official BuiltinTactic hash',h(api['src/Lean/Elab/Tactic/BuiltinTactic.lean'])=='d1f93ac395e6a567f1b3d4f0562d85732cd53c8c8f15023ab4a5b3f43362a5d7')
test('official ElabTerm hash',h(api['src/Lean/Elab/Tactic/ElabTerm.lean'])=='2666434f7afc6ce686672a36f7c1068882d7f6a0978854a41d5e4c82d2a5d436')
test('revert named-local API','(← getMainGoal).revert (← getFVarIds hs)' in api['src/Lean/Elab/Tactic/BuiltinTactic.lean'])
test('ordinary decide entrypoint','evalDecideCore '+chr(96)+'decide cfg' in api['src/Lean/Elab/Tactic/ElabTerm.lean'])
run=json.loads(B['run']['body']);st=run['stages'][0];log=B['compile_log']['body']
test('exact original log hash',h(log)==delta['origin']['log_sha256']==st['log_sha256'])
test('one original failed compile',len(run['stages'])==1 and st['stage']=='compile' and st['returncode']==1)
test('no original new object',st['postcheck']['new_object_hashes']=={})
test('original38 complete root postcheck',run['accepted_import_count']==38 and st['postcheck']['status']=='passed')
test('runtime5151 postcheck',st['postcheck']['runtime']['status']=='passed' and st['postcheck']['runtime']['actual_entries']==5151)
for n in [78,100,110,165,203]:test('original actual error site '+str(n),f'.lean:{n}:' in log)
test('actual substitution mismatch','x % 10 + (x + a) % 10 + b' in log and '1 = (9 + b) / 10' in log)
test('error recovery axioms rejected','sorryAx' in log)
if data.get('candidate'):
 for p,r in data['candidate_files'].items():
  actual=pin(r['body'])
  for k in ['bytes','sha256','git_blob_sha1']:test('candidate body '+p+' '+k,actual[k]==r[k])
  test('actual original mode '+p,r['mode']=='100644')
 status='PASS_FINAL_IMMUTABLE_SOURCE_DATA_CHECKS'
else:status='PASS_DRAFT_DATA_CHECKS_AWAITING_IMMUTABLE_CANDIDATE'
for r in data.get('packet_checks',[]):
 test('Recorded immutable Git/packet inspection: '+r['check'],r['pass'])
typeStart=head.index('\n')
out={'schema':1,'status':status,'check_count':len(checks),'checks':checks,'all_pass':True,'headers':26,'public_binders':19,'public_premises':16,'literal_full_type':pin(head[typeStart:]),'public_suffix':pin(src[start:]),'reviewer_source_edits':0,'Lean_checker_controller_project_helper_calls':0,'model_evaluations':0,'original_provider_requests':0,'native_acceptance':False}
(base/'REVIEW_CHECK_RESULT.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='checks'}))

