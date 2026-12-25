from pathlib import Path
import hashlib,json,re
p=Path(__file__).resolve().parent
q=p.parent/'q_four_tail_step'
pin=lambda s:{'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest()}
src=(q/'Q1127161716FourTailStep.lean.txt').read_text()
aud=(q/'ImportedAudit.lean.txt').read_text()
raw=(q/'ENDPOINTS.json').read_text()
m=json.loads(raw); fr=json.loads((q/'FREEZE.json').read_text())
inp=json.loads((p/'accepted_input.json').read_text())
checks=[]
def check(name,cond):
    checks.append({'name':name,'pass':bool(cond)})
check('independently retained accepted template pin',pin(inp['accepted_source'])==inp['accepted_pin'])
for f,expected in fr['files'].items():
    check('frozen '+f,pin((q/f).read_text())==expected)
check('source metadata pin',pin(src)=={k:m['source'][k] for k in ['bytes','sha256']})
check('audit metadata pin',pin(aud)=={k:m['audit'][k] for k in ['bytes','sha256']})
def block(s,name):
    a=s.index('private theorem '+name)
    z=re.search(r'\n(?:private theorem|theorem) ',s[a+1:])
    return s[a:a+1+z.start()].rstrip()
for name in ['back_equation','growth_equation','nongrowth_equation']:
    check('accepted helper exact '+name,block(src,name)==block(inp['accepted_source'],name))
decl=src[src.index('theorem growth_two_nongrowths_four_tail_step'):src.index(' := by',src.index('theorem growth_two_nongrowths_four_tail_step'))]
example=m['type_examples'][0]
check('full intended declaration exact',example.split(' := by')[0]=='example'+decl[len('theorem growth_two_nongrowths_four_tail_step'):])
check('single public endpoint',len(re.findall(r'^theorem ',src,re.M))==1 and len(m['endpoints'])==1)
check('five private lemmas',len(re.findall(r'^private theorem ',src,re.M))==5)
check('only accepted Foundation import',re.findall(r'^import (.+)$',src,re.M)==['P196.Foundations.LychrelDigitSums'])
check('canonical audit exact',aud==m['audit_header']+'\n\n'.join(x.rstrip() for x in m['type_examples'])+'\n\n'+''.join('#print axioms '+x+'\n' for x in m['endpoints']))
check('native audit exact',aud==m['audit_header']+'\n'.join(m['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in m['endpoints']))
check('single LF in each example',all(x.endswith('\n') and not x.endswith('\n\n') for x in m['type_examples']))
args='q L i hq hi0 hi hg hs0 ht0 hprev hqLow hqBackPrev hsLow hsBack htLow htBack hsmall'
check('full example applies exact arguments',example.endswith('  exact '+m['endpoints'][0]+' '+args+'\n'))
check('no proof escape',not re.search(r'\b(?:sorry|admit|native_decide|implemented_by|unsafe|axiom)\b',src))
params=decl.split(' :\n    let s :=')[0]
check('actual row and width',all(x in params for x in ['(q : Nat → Nat) (L i : Nat)','(hq : Admissible L q)','(hi0 : 1 ≤ i) (hi : i < L)']))
check('six actual cuts',all(x in params for x in ['carry q i = 0','carry q (L-(i-1)) = 0','carry (nextColumns q L) i = 1','carry (nextColumns q L) (L+1-i) = 1','carry (nextColumns (nextColumns q L) (L+1)) i = 1','carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0']))
check('no public artificial bits',not re.search(r'\((?:eta|alpha|beta|gamma|c|a|b|d|e|r)\b',params))
check('no assumed current q reflected cut','(hqBack :' not in params and '(hqBackCurrent' not in params)
check('only one requested coefficient premise','(hprev : q (i-1) = 4)' in params and 'orbit' not in params)
check('no public palindrome premise','Palindrome' not in params and 'palindrome' not in params)
check('physical widths preserved',all(x in src for x in ['have wq : nextWidth q L = M','have ws : nextWidth s M = M','NormalizationBridge.admissible_next q L hq','NormalizationBridge.admissible_next s M ads']))
check('three actual reflected bit bounds',all(('have '+x+'Bound := carry_bounded') in src for x in ['eta','beta','gamma']))
check('q current reflected cut derived','have qBack := back_equation q L i hq hi' in src)
check('seven coefficient conclusions',all('q i='+str(v) in decl for v in [5,6,7,9,14,15,16]))
check('next first successor low one','carry s (i+1)=1' in decl)
check('nine branch keeps actual current reflected one','carry q (L-i)=1' in decl)
count=0; cases={}
for v in range(19):
 for eta in range(2):
  alpha=(v+eta)//10; c=v//10; a=v+4+alpha-10*c
  if not 0<=a<=18: continue
  for beta in range(2):
   d=(a+1)//10; b=2*a+1+beta-10*(d+1)
   if (a+beta)//10!=1 or b<0: continue
   for gamma in range(2):
    e=(b+1)//10; r=2*b+1+gamma-10*e
    if (b+gamma)//10!=0 or not 0<=r<=9: continue
    ok=v in [5,6,7,9,14,15,16] and a in [9,10,11,14] and d==1
    if v in [5,14]: ok &= a==9 and beta==1 and b==0 and r==1+gamma and e==0
    if v in [6,15]: ok &= a==10 and b==1+beta and r==3+2*beta+gamma and e==0
    if v in [7,16]: ok &= a==11 and b==3+beta and r==7+2*beta+gamma and beta+gamma<=1 and e==0
    if v==9: ok &= eta==alpha==1 and c==0 and a==14 and beta==gamma==0 and b==r==9 and e==1
    if not ok: raise AssertionError((v,eta,alpha,beta,gamma,c,a,d,b,e,r))
    count+=1;cases[str(v)]=cases.get(str(v),0)+1
check('independent bounded arithmetic crosscheck',count>0 and set(cases)=={'5','6','7','9','14','15','16'})
findings=[
'All public cuts are carries of the same supplied admissible row or its actual successors; no independent bit model is substituted.',
'One growth makes the successor width L+1; both subsequent nongrowth equations keep that width.',
'The reflected first-successor cut gives 10<=a+beta<20; with beta<=1, a>=9.',
'The actual low cut gives d=(a+1)/10=1; the first nongrowth equation reduces to b+19=2*a+beta.',
'The reflected second-successor zero gives b<=9. If b=9 the balance forces a=14. Otherwise e=0, small r forces b<=4, so a<=11.',
'Thus a is 9,10,11,14 and all four conditional profiles follow by the exact balances.',
'The growth balance has a+10*c=v+4+alpha, with alpha=(v+eta)/10 and c=v/10.',
'For v<=8 both quotient cuts vanish; for v>=10 both are one. The remaining v=9 case requires eta=alpha=1 and a=14.',
'The resulting coefficient set is exactly 5,6,7,9,14,15,16 under the stated local hypotheses.',
'The imported audit repeats the complete public type and theorem application; both canonical and native batched encodings agree.',
'The copied helper block is byte-exact to the accepted NineTailStep source independently bound to its original run.',
'The bounded arithmetic crosscheck is supplemental computational evidence; this report does not assert Lean compilation or native acceptance.'
]
report={'schema':'p196-root-generic-four-tail-source-review-v1','status':'INDEPENDENT_SOURCE_API_PASS_NOT_NATIVE',
'module':m['module'],'endpoint':m['endpoints'][0],'source':pin(src),'audit':pin(aud),'metadata':pin(raw),
'checks':checks,'check_count':len(checks),'findings':findings,'finding_count':len(findings),
'local_arithmetic_crosscheck':{'admissible_local_assignments':count,'counts_by_v':cases,'not_global_word_enumeration':True},
'accepted_helper_original':inp['accepted_original'],'native_executions':0,'old_native_executions':0,'ref_mutations':0}
assert all(x['pass'] for x in checks),[x for x in checks if not x['pass']]
out=json.dumps(report,ensure_ascii=False,indent=2)+'\n'
(p/'root_source_review.json').write_text(out)
print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'pin':pin(out),'local_assignments':count,'cases':cases}))

