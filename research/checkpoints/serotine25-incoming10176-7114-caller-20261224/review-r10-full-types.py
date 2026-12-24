from pathlib import Path
import hashlib,json,re
p=Path('/tmp/p196-r25-recovery/repo/research/checkpoints/serotine25-incoming10176-7114-caller-20261224')
s=(p/'sources/Incoming10176SevenOneFourteenFuture.lean.txt').read_text()
a=(p/'audits/Incoming10176SevenOneFourteenFuture.lean.txt').read_text()
checks=[]
def check(name,condition):
    checks.append({'name':name,'passed':bool(condition)})
    assert condition,name
def norm(t): return re.sub(r'\s+','',t)
check('source exact original592c',hashlib.sha256(s.encode()).hexdigest()=='592c39be6f0c2b41ba94677fca68772a72d5075a3d0de87e84a10d74527cfb25')
check('audit exact original79d9',hashlib.sha256(a.encode()).hexdigest()=='79d9dded5734ed2197639e43a8bb1cb7f50f6f2cce014778e2814c1a893d2724')
names=['canonical_after_four_7114_future1000','actual196_after_four_7114_future1000']
examples=re.findall(r'\bexample\b([\s\S]*?)\s*:=',a)
check('exactly three full examples',len(examples)==3)
for i,n in enumerate(names):
    h=re.search(r'\btheorem\s+'+n+r'\b([\s\S]*?)\s*:=\s*by',s).group(1)
    check(n+' complete imported signature',norm(h)==norm(examples[i+1]))
    check(n+' no separately assumed future set','hfuture' not in h)
    check(n+' original post coefficient retained','(hs9 : nextColumns (columnSum d4 L4) L4 1 = 9)' in h)
    check(n+' same supplied five words',all(x in h for x in ['Canonical (orbit','d4 L4','d3 L3','d2 L2','d1 L1','d0 L0']))
    check(n+' original conditional7114 selector','(h7114 : columnSum d1 L1 2 = 14)' in h)
    check(n+' exact axiom query',len(re.findall(r'#print axioms [^\n]*\.'+n+r'\b',a))==1)
body=re.search(r'def JoinedFourth[\s\S]*?: Prop :=([\s\S]*?)\n/--',s).group(1)
expanded=examples[0].split('↔',1)[1].strip()
check('complete JoinedFourth predicate expanded',norm(body)==norm(expanded[1:-1]))
for field in ['FourthCorrelations C D E F Q LC','FourthConsequence Q S LQ','FourthCuts Q S LQ','LD = LC ∧ LE = LC ∧ LF = LC+1 ∧ LQ = LC+1']:
    check('retained '+field,field in body)
check('no admitted/unsafe proof mechanism',not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s))
check('single accepted fourth classification call',s.count('physical_fourth_chain_correlations C D E F Q L0 hW haC')==1)
check('same canonical history actual specialization','canonical_after_four_7114_future1000 196 t ht' in s)
result={'status':'SOURCE_API_FULL_TYPE_REVIEW_PASS_NOT_NATIVE_ACCEPTANCE','reviewer':'Serotine researcher10','source_commit':'ccc5cc8bacd4f1c3f413136e44baf0d2fccaab27','source_sha256':hashlib.sha256(s.encode()).hexdigest(),'audit_sha256':hashlib.sha256(a.encode()).hexdigest(),'checks':checks,'checks_passed':len(checks),'native_commands':0,'scope':'Complete result/full2 types only; original94 history and89 physical classifier calls have separate owner reviews.'}
(p/'review-r10-full-types.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'checks_passed':len(checks),'review_sha256':hashlib.sha256((p/'review-r10-full-types.json').read_bytes()).hexdigest()}))

