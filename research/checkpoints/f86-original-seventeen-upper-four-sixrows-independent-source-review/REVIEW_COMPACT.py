import pathlib,re,json,hashlib,sys
sys.setrecursionlimit(20000)
P=pathlib.Path('/workspace/scratch/uniform-original17-compact-recovery-0001/packet')
OUT=pathlib.Path('/workspace/scratch/audit-original17-compact-review-0001')
OUT.mkdir(parents=True,exist_ok=True)
def read(n): return (P/n).read_text()
def pin(s):
 b=s.encode();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
core=read('draft/Original17CheckedExitWitnessPorts.lean')
consumer=read('draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneUpperFourSixRowsSupport.lean.txt')
bridge=read('draft/Original17CheckedExitWitnessPortsLiteralBridge.lean')
audit=read('draft/FullTypeAudit.lean.txt')
boundary=json.loads(read('CURRENT_ORIGINAL_BOUNDARY.json'))
def declarations(s):
 matches=list(re.finditer(r'^(?:(?:private|noncomputable) )*(?:abbrev|def|theorem|example)\b(?:\s+([^\s(:]+))?',s,re.M)); out={}
 for i,m in enumerate(matches):
  e=matches[i+1].start() if i+1<len(matches) else len(s)
  part=s[m.start():e]
  part=part.split('\n#print axioms')[0].split('\nend ')[0].strip()
  out[m[1] or 'example']=part
 return out
DC=declarations(core); DS=declarations(consumer); DB=declarations(bridge); DA=declarations(audit)
def body(d):return d.split(':=',1)[1].strip()
def expr_tokens(s):
 s=re.sub(r'/\-[\s\S]*?\-/','',s);s=re.sub(r'--[^\n]*','',s)
 return re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*|\d+|[^\s]",s)
BP={'↔':(20,20),'→':(25,25),'∨':(30,30),'∧':(35,35),'=':(50,51),'≠':(50,51),'≤':(50,51),'<':(50,51),'≥':(50,51),'>':(50,51),'∈':(50,51),'+':(65,66),'-':(65,66),'*':(70,71),'/':(70,71),'%':(70,71),':':(5,6)}
class Parser:
 def __init__(self,s):self.t=expr_tokens(s);self.i=0
 def pop(self):x=self.t[self.i];self.i+=1;return x
 def peek(self):return self.t[self.i] if self.i<len(self.t) else None
 def atom(self):
  x=self.pop()
  if x in ['∀','∃']:
   bs=[];dep=0
   while self.peek() is not None:
    q=self.pop()
    if q==',' and dep==0:break
    if q in ['(','[','{']:dep+=1
    if q in [')',']','}']:dep-=1
    bs.append(q)
   return ('quant',x,tuple(bs),self.expression(0))
  if x=='¬':return ('not',self.expression(40))
  if x=='(':
   v=self.expression(0);items=[v]
   while self.peek()==',':self.pop();items.append(self.expression(0))
   if self.pop()!=')':raise ValueError('closing parenthesis')
   return v if len(items)==1 else ('tuple',tuple(items))
  if x=='[':
   items=[]
   if self.peek()!=']':
    items.append(self.expression(0))
    while self.peek()==',':self.pop();items.append(self.expression(0))
   if self.pop()!=']':raise ValueError('closing list')
   return ('list',tuple(items))
  if re.match(r"^[A-Za-z_0-9]",x):return ('id',x)
  raise ValueError(('atom',x,self.i,self.t[max(0,self.i-10):self.i+10]))
 def expression(self,minimum):
  left=self.atom()
  while True:
   q=self.peek()
   if q in BP:
    lb,rb=BP[q]
    if lb<minimum:break
    self.pop();right=self.expression(rb);left=('bin',q,left,right);continue
   if q is not None and (q=='(' or q=='[' or re.match(r"^[A-Za-z_0-9]",q)):
    if 90<minimum:break
    arg=self.expression(91)
    left=('app',left[1],left[2]+(arg,)) if left[0]=='app' else ('app',left,(arg,))
    continue
   break
  return left
 def run(self):
  a=self.expression(0)
  if self.i!=len(self.t):raise ValueError(('trailing',self.i,self.t[self.i:self.i+15]))
  return a
def parse(s):return Parser(s).run()
arity={}
for n in ['LegacyNineResult','FullNineResult','FullFourteenResult','StrongPorts','LegacyPorts']:arity[n]=['A','P','U','V','W','L']
for n in ['ParentWitness','Forward26Witness','PackedWitness','ExtendedWitness']:arity[n]=['t','d','a','p','L','V','W']
for n in ['LegacyGuardedPorts','FullNineGuardedPort']:arity[n]=['d','a','p','L','V','W']
for n in ['Original151Conclusion','GuardedLegacyWitnessConclusion','GuardedExtendedWitnessConclusion','RecoveredOriginalConclusion','FullSixRowConclusion']:arity[n]=['t','d','L']
defs={n:parse(body((DC if n in DC else DS)[n])) for n in arity}
def subst(x,env):
 if not isinstance(x,tuple):return x
 if len(x)==2 and x[0]=='id':return env.get(x[1],x)
 return tuple(subst(y,env) for y in x)
def expand(x):
 if not isinstance(x,tuple):return x
 if len(x)==3 and x[0]=='app' and x[1][0]=='id' and x[1][1] in defs:
  n=x[1][1]
  if len(x[2])!=len(arity[n]):raise ValueError(('arity',n,len(x[2])))
  return expand(subst(defs[n],dict(zip(arity[n],x[2]))))
 return tuple(expand(y) for y in x)
def strip_arrows(x,n):
 for _ in range(n):
  if x[:2]!=('bin','→'):raise ValueError('expected arrow')
  x=x[3]
 return x
def main_type(s):
 d=next(v for k,v in declarations(s).items() if k.startswith('actual196_'))
 h=d.split(':=',1)[0];depth=0
 for i,c in enumerate(h):
  if c=='(':depth+=1
  elif c==')':depth-=1
  elif c==':' and depth==0:return h[:i],h[i+1:].strip()
 raise ValueError('top colon')
def proj(x,path):
 for n in path:
  if x[:2]!=('bin','∧'):raise ValueError(('not and',n,x[:2]))
  x=x[2] if n==1 else x[3]
 return x
records=[]
def check(name,ok,detail=None):records.append(dict(id=name,pass_=bool(ok),detail=detail))
for key in ['source','audit','core','witness_literal_bridge']:
 spec=boundary[key];check('exact-'+key,pin(read(spec['file']))=={k:spec[k] for k in ['bytes','sha256','git_blob_sha1']})
p151=read('reference/Full151Source.lean.txt');pa151=read('reference/Full151Audit.lean.txt');r151=json.loads(read('reference/FULL151_NATIVE_RUN.json'))
check('151-source-pin',pin(p151)=={k:r151['source'][k] for k in ['bytes','sha256','git_blob_sha1']})
check('151-audit-pin',pin(pa151)=={k:r151['audit'][k] for k in ['bytes','sha256','git_blob_sha1']})
check('saved151-three-stages',len(r151['stages'])==3 and all(x.get('returncode',x.get('return_code'))==0 and not x['timed_out'] for x in r151['stages']))
ptel,ptype=main_type(p151);ctel,ctype=main_type(consumer)
check('unchanged-original-telescope',ptel[ptel.index('\n'):].strip()==ctel[ctel.index('\n'):].strip())
pgoal=strip_arrows(parse(ptype),5)
check('151-goal-abbreviation',pgoal==defs['Original151Conclusion'])
parent_tail=strip_arrows(proj(pgoal,[2]),9)
parent_tail=proj(parent_tail,[2,2,2])
check('151-same-existential-witness',parent_tail[0]=='quant' and parent_tail[1]=='∃' and parent_tail[3]==defs['ParentWitness'])
check('forward26-parent-four-projections',proj(defs['ParentWitness'],[1,1,1,1])==defs['Forward26Witness'])
check('sixrows-retains-legacy-double-projection',proj(defs['FullNineResult'],[1,1])==defs['LegacyNineResult'])
oldgoal=strip_arrows(parse(main_type(read('reference/Failed3629Source.lean.txt'))[1]),5)
check('entire-failed-specification-retained',oldgoal==expand(parse('RecoveredOriginalConclusion t d L')))
for theorem,expr in [('packed_witness_exact_iff','PackedWitness t d a p L V W'),('extended_witness_exact_iff','ExtendedWitness t d a p L V W')]:
 decl=DB[theorem];h,term=decl.split(':=',1);rhs=h.split('↔',1)[1]
 check(theorem+'-term',term.strip()=='Iff.rfl');check(theorem+'-full-syntax-expansion',parse(rhs)==expand(parse(expr)))
decl=DA['full_quantified_exact_iff'];h,term=decl.split(':=',1);rhs=h.split('↔',1)[1]
check('full-quantified-rfl-term',term.strip()=='Iff.rfl')
check('full-quantified-complete-expansion',parse(rhs)==expand(parse('FullSixRowConclusion t d L')))
check('original17-no-hParent','hParent' not in ctel)
check('five-original-guards',strip_arrows(parse(ctype),5)==parse('FullSixRowConclusion t d L'))
check('failed-spec-not-imported',all('CheckedExitSuccessorsSupport' not in line for line in (core+'\n'+consumer).splitlines() if line.startswith('import ')))
check('no-forbidden-proof-tokens',not re.search(r'\b(sorry|admit|unsafe)\b|^axiom\b',core+'\n'+consumer+'\n'+bridge+'\n'+audit,re.M))
result=dict(status='PASS_STATIC_SYNTAX_AND_COMPOSITION' if all(r['pass_'] for r in records) else 'REVIEW_FINDINGS',checks=len(records),failures=sum(not r['pass_'] for r in records),records=records,qualification='Pure source syntax and explicit beta-expansion checks; not Lean elaboration or a kernel proof. No author recipe, native or enumeration executed.')
(OUT/'STRUCTURAL_REVIEW.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
