from pathlib import Path
import hashlib,json,re
p=Path('/workspace/scratch/serotine18-p196-recovery/research/checkpoints/serotine18-incoming10176-forward-fifth-20261224')
s=(p/'sources/Incoming10176NineFifth.lean.txt').read_text()
a=(p/'ImportedAudit.lean.txt').read_text()
names=['incoming10176_nine_fifth','canonical_incoming10176_nine_fifth','actual196_incoming10176_nine_fifth']
checks=[]
def check(label,ok):
 checks.append({'check':label,'passed':bool(ok)})
 if not ok: raise AssertionError(label)
norm=lambda x:re.sub(r'\s+','',x)
check('source frozen bbcb',hashlib.sha256(s.encode()).hexdigest()=='bbcb2b71c3fe1e4f29965d267bcd83035a91166caac736e58ec6094a22d934dd')
check('audit frozen69cf',hashlib.sha256(a.encode()).hexdigest()=='69cf41117959e49faea7feffab4e9e46f8dce012c4dabedd42c4ac8351c0b01e')
examples=re.findall(r'example([\s\S]*?) := by',a)
check('exact three complete examples',len(examples)==3)
for i,name in enumerate(names):
 declaration=re.search(r'theorem '+name+r'([\s\S]*?) := by',s).group(1)
 hd,ret=declaration.rsplit(' :\n',1)
 ahd,aret=examples[i].rsplit(' :\n',1)
 check(name+' all binders exact',norm(hd)==norm(ahd))
 q='q' if i==0 else 'columnSum d L'
 ss='nextColumns q L' if i==0 else 'nextColumns (columnSum d L) L'
 expected=f"""((carry ({q}) (L-4) = 0 ∧ ({ss}) 3 = 15 ∧
 ({q}) 4 ∈ [0,1,2,5,6,7] ∧ ({ss}) 4 = ({q}) 4 + 9) ∨
 (carry ({q}) (L-4) = 1 ∧ ({ss}) 3 = 16 ∧
 ({q}) 4 ∈ [9,10,11,14,15,16] ∧ ({ss}) 4 = ({q}) 4 % 10)) ∧ {q} 4 ≠ 18"""
 check(name+' full original result expansion',norm(aret)==norm(expected))
 check(name+' actual argument application',('exact '+name) in a)
 check(name+' own axiom query',('#print axioms '+name) in a)
check('canonical same extended digits', 'canonical_next_overflow n d L hcan hg' in s)
check('same three zero carries',[s.count('(by simpa only [hqnext] using h'+str(i)+')') for i in range(3)]==[1,1,1])
check('same original small-row producer','canonical_three_nongrowth_small (step n)' in s)
check('same hqnext full function equality','funext i\n    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]' in s)
check('same step4 palindrome','(hpal : Palindrome (step (step (step (step n)))))' in s)
check('same actual time4 rewrite','show t+4 = (((t+1)+1)+1)+1 by omega' in s)
check('exact three axiom queries',a.count('#print axioms')==3)
check('no unchecked placeholders',not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s))
result={'status':'SOURCE_API_CANONICAL_FULL_TYPES_PASS_NOT_NATIVE','source_sha256':hashlib.sha256(s.encode()).hexdigest(),'audit_sha256':hashlib.sha256(a.encode()).hexdigest(),'scope':'Canonical and actual196 same-history wrappers plus all3 expanded public expected types;17 physical/cut/adjacency review reused.','checks':checks,'native_commands':0,'source_edits':0}
(p/'review-r25-canonical-types.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'checks':len(checks),'all_passed':all(x['passed'] for x in checks),'source':result['source_sha256'],'audit':result['audit_sha256']},indent=2))
