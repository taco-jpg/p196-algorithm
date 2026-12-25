from pathlib import Path
import json,hashlib,re
root=Path(__file__).resolve().parent
p=(root.parent/'q16_nine_tail/Q1127161716NineTailCut.lean.txt').read_text()
def part(a,b):return p[p.index(a):p.index(b,p.index(a))]
helpers=part('private theorem back_equation','private theorem nine_back_same')
body='''  let M := L+1
  let s := nextColumns q L
  let t := nextColumns s M
  let r := nextColumns t M
  have hM : 8 ≤ M := by dsimp [M]; omega
  change carry s M = 0 at hs0
  change carry t M = 0 at ht0
  have wq : nextWidth q L = M := by simp [nextWidth,hg,M]
  have ads : Admissible M s := by
    simpa only [wq] using NormalizationBridge.admissible_next q L hq
  have ws : nextWidth s M = M := by simp [nextWidth,hs0]
  have adt : Admissible M t := by
    simpa only [ws] using NormalizationBridge.admissible_next s M ads
'''
for i,v in enumerate([11,2,7,16,17,15]):
 body+=f'''  have qv{i} : q {i} = {v} := by
    have hx := congrArg (fun w : List Nat => w.getD {i} 0) hp
    change q {i} = {v} at hx
    exact hx
'''
body+=part('  have ql0','  have ql7')
body+=part('  have qb1','  have qb67')
body+=part('  have se0','  have se6').replace('have sv5 : s 5 = 15','have sv5 : s 5 = 14')
body+=part('  have sl0','  have sl7')
body+=part('  have sb1','  have sb6')
body+=part('  have te0','  have te5')
body+='''  have sb6le := carry_bounded s M ads.2.2.1 (M-6) (Nat.sub_le M 6)
  have te5 := nongrowth_equation s M 5 ads (by omega) hs0
  change t 5+10*(carry s 6+carry s (M-5)) =
    2*s 5+carry s 5+carry s (M-6) at te5
  rw [sl6,sb5,sv5,sl5] at te5
  have tv5Eq : t 5 = 9+carry s (M-6) := by omega
'''
body+=part('  have tl0','  have tl6')
body+='''  have tl6 : carry t 6 = 1 := by
    change (t 5+carry t 5)/10 = 1
    rw [tv5Eq,tl5]
    omega
'''
body+=part('  have tb4','  refine ⟨rv0,?_⟩')
body+='''  refine ⟨rv0,?_⟩
  intro hsmall
'''
body+=(root/'physical_tail.lean.txt').read_text()
qcover='(q 6=0 ∨ q 6=3 ∨ q 6=4 ∨ q 6=5 ∨ q 6=8 ∨ q 6=9 ∨\n        q 6=12 ∨ q 6=13 ∨ q 6=14 ∨ q 6=17 ∨ q 6=18)'
scover='(s 6=5 ∨ s 6=6 ∨ s 6=9 ∨ s 6=10 ∨ s 6=11 ∨ s 6=14 ∨ s 6=15)'
tcover='(t 6≤4 ∨ t 6=9 ∨ (10≤t 6 ∧ t 6≤14))'
profile='13 ≤ L ∧\n      '+qcover+' ∧\n      '+scover+' ∧\n      '+tcover
physical='''    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 7 ≤ L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,15]) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ ((∀ i, i < L+1 → r i ≤ 9) →
      '''+profile+')'
numeric='''    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (hL : 7 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (hs0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [11,2,7,16,17,15])
    (hpal : Palindrome (orbit n 4)) :
    let q := columnSum d L
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ (∀ i, i < L+1 → r i ≤ 9) ∧
      '''+profile
numeric_start=p.index(' := by\n',p.index('theorem numeric_fourth_palindrome_tail_cut'))+len(' := by\n')
numeric_end=p.index('\n#print axioms growth_two_nongrowths_nine_tail_cut',numeric_start)
numeric_body=p[numeric_start:numeric_end].rstrip()+'\n'
numeric_body=numeric_body.replace('growth_two_nongrowths_nine_tail_cut','growth_two_nongrowths_seventh_restriction')
module='P196.Direct196Nongrowth.Q1127161715SeventhRestriction'
decls=[('growth_two_nongrowths_seventh_restriction',physical,body,'q L hq hL hg hs0 ht0 hp'),('numeric_fourth_palindrome_seventh_restriction',numeric,numeric_body,'n d L hd hL hg hs0 ht0 hp hpal')]
options='''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
scalar=(root/'seventh_scalar.lean.txt').read_text()
source='import P196.Foundations.LychrelDigitSums\n\nnamespace '+module+'\n'+options+'\n'+helpers+scalar+'\n'
for name,header,proof,args in decls:source+='theorem '+name+'\n'+header+' := by\n'+proof+'\n'
source+='\n'.join('#print axioms '+x[0] for x in decls)+'\nend '+module+'\n'
audit_header='import '+module+'\n'+options+'\n'
examples=['example\n'+header+' :=\n  '+module+'.'+name+' '+args+'\n' for name,header,proof,args in decls]
endpoints=[module+'.'+x[0] for x in decls]
audit=audit_header+'\n\n'.join(x.rstrip() for x in examples)+'\n\n'+'\n'.join('#print axioms '+x for x in endpoints)+'\n'
meta={'module':module,'endpoints':endpoints,'type_examples':examples,'audit_header':audit_header,'audit_layout':'batched'}
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks={'two_public_endpoints':len(decls)==2,'one_genuine_foundation_import':re.findall(r'^import (.+)$',source,re.M)==['P196.Foundations.LychrelDigitSums'],'no_holes':not re.search(r'\b(sorry|admit|axiom)\b',source),'numeric_adapter_exact_except_target_name':numeric_body.replace('growth_two_nongrowths_seventh_restriction','growth_two_nongrowths_nine_tail_cut')==p[numeric_start:numeric_end].rstrip()+'\n','q15_prefix_exact':'[11,2,7,16,17,15]' in physical and '[11,2,7,16,17,15]' in numeric,'current_row_not_replaced':'q L hq hL hg hs0 ht0 hp' in source,'width13_derived':'have hL13 : 13 ≤ L' in source,'source_options_retained':options in source}
assert all(checks.values())
provenance={'status':'COMPLETE_SOURCE_NOT_YET_INDEPENDENTLY_REVIEWED_OR_NATIVE_VERIFIED','module':module,'source':pin(source),'audit':pin(audit),'source_author':'root','helper_and_adapter_source':{'commit':'8c50089ea05ff8c94f4b2544ea6299cec48bb545','path':'research/checkpoints/serotine91-q1127161716-nine-tail-cut-20261224/Q1127161716NineTailCut.lean.txt','sha256':pin(p)['sha256']},'project_imports':['P196.Foundations.LychrelDigitSums'],'new_inverse_orbit_enumerations':0,'native_executions':0,'ownership_query':8093,'meaning':'Exact SAME Q15 row with G/NG/NG. All-small third successor implies width>=13 and eleven allowed seventh coefficients, retaining the two actual successor coefficient restrictions. Canonical endpoint derives all-small from fourth palindrome.'}
files={'Q1127161715SeventhRestriction.lean.txt':source,'ImportedAudit.lean.txt':audit,'ENDPOINTS.json':json.dumps(meta,indent=2,ensure_ascii=False)+'\n','STATIC_CHECKS.json':json.dumps({'status':'AUTHOR_STRUCTURAL_ONLY_NOT_LEAN_EXECUTED','checks':checks},indent=2)+'\n','PROVENANCE.json':json.dumps(provenance,indent=2)+'\n'}
for n,s in files.items():(root/n).write_text(s)
print(json.dumps({n:pin(s) for n,s in files.items()},indent=2))
