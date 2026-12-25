import hashlib,json,pathlib,re
P=pathlib.Path('/workspace/scratch/ab208c869d0b/research_cache/future_eighth_cuts');P.mkdir(exist_ok=True)
parent=(P.parent/'future_seventh_cuts/ElevenSixFourteenFutureSeventhCuts.lean.txt').read_text()
module='P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts'
helper=parent[parent.index('private theorem back_equation'):parent.index('\ntheorem physical_seventh_reflected_cuts')]
oldphysical=parent.split('theorem physical_seventh_reflected_cuts',1)[1].split('\ntheorem actual196_future_seventh_cuts',1)[0]
oldproof=oldphysical.split(' := by\n',1)[1]
setup=oldproof.split('  change (u 6 = 0',1)[0]
branch=oldproof.split('  · intro htOne\n',1)[1]
branch='\n'.join(line[2:] if line.startswith('  ') else line for line in branch.splitlines())+'\n'
def generalize(x):
 x=re.sub(r'\b7\b','(i+1)',x);x=re.sub(r'\b6\b','i',x)
 for a,b in [('hUL6','hUL'),('hUB6','hUB'),('hTL6','hTL'),('hu6','hui'),('htOne','hTB'),('ub7','ubNext'),('tb7','tbNext'),('rb7','rbNext')]:x=x.replace(a,b)
 return x
setup=generalize(setup);branch=generalize(branch)
setup=setup.replace('  change carry T i = 0 at hTL\n','  change carry T i = 0 at hTL\n  change carry T (L-i) = 1 at hTB\n')
branch=branch.replace('  exact ⟨huNine,huBackZero,htNine,htBackOne,hrNine,hrBackEq⟩', '''  have huLowNext : carry u (i+1) = 1 := by
    change (u i + carry u i) / 10 = 1
    omega
  have htLowNext : carry T (i+1) = 0 := by
    change (T i + carry T i) / 10 = 0
    omega
  exact ⟨huNine,huBackZero,htNine,htBackOne,hrNine,hrBackEq,huLowNext,htLowNext⟩''')
physical_header='''    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hUL : carry u i = 1) (hUB : carry u (L-i) = 0)
    (hTL : carry (nextColumns u L) i = 0)
    (hTB : carry (nextColumns u L) (L-i) = 1)
    (hui : u i ≤ 3 ∨ u i = 9) :
    let T := nextColumns u L
    let R := nextColumns T L
    u i = 9 ∧ carry u (L-(i+1)) = 0 ∧ T i = 9 ∧
    carry T (L-(i+1)) = 1 ∧ R i = 9 ∧
    carry R (L-i) = carry R (L-(i+1)) ∧
    carry u (i+1) = 1 ∧ carry T (i+1) = 0'''
oldactual=parent.split('theorem actual196_future_seventh_cuts\n',1)[1].split(' := by\n',1)[0]
params,oldreturn=oldactual.split(' :\n',1)
lets,oldconc=oldreturn.split('    10 ≤ L',1)
oldconc='    10 ≤ L'+oldconc
actual_header=params+' :\n'+lets+'    ('+oldconc.strip()+') ∧\n'+'''    (Q 5 = 16 ∨ Q 5 = 17 →
      11 ≤ L ∧ u 7 = 9 ∧ T 7 = 9 ∧ R 7 = 9 ∧
      carry u (L-8) = 0 ∧ carry T (L-8) = 1 ∧
      carry R (L-8) = Q 5 - 16 ∧
      carry u 8 = 1 ∧ carry T 8 = 0)'''
actual_proof='''  have hparent := ElevenSixFourteenFutureSeventhCuts.actual196_future_seventh_cuts
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  have hsix := ElevenSixFourteenSixthCoupling.actual196_six_fourteen_future_sixth
    t d L hd hL hp hcU hcT hcR
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hu : Admissible L u := NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hTL6 : carry T 6 = 0 := hsix.2.2.2.2.1
  refine ⟨hparent,?_⟩
  intro hhigh
  have hc : u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = Q 5 - 16 := by
    rcases hhigh with h16 | h17
    · obtain ⟨hu6,hUB7,hT6,hTB7,hR6,hRB7⟩ := hparent.2.2.2.1 h16
      refine ⟨hu6,hUB7,hT6,hTB7,hR6,?_⟩
      change carry R (L-7) = 0 at hRB7
      omega
    · obtain ⟨hu6,hUB7,hT6,hTB7,hR6,hRB7⟩ := hparent.2.2.2.2 h17
      refine ⟨hu6,hUB7,hT6,hTB7,hR6,?_⟩
      change carry R (L-7) = 1 at hRB7
      omega
  obtain ⟨hu6,hUB7,hT6,hTB7,_hR6,hRB7⟩ := hc
  obtain ⟨hL11,hIncoming⟩ :=
    ElevenSixFourteenIncomingEighth.actual196_eighth_restriction t d L hd hL hp hu6
  change u 7 ≤ 2 ∨ u 7 = 9 at hIncoming
  have hu5 := congrArg (fun w : List Nat => w.getD 5 0) hp
  change u 5 = 14 at hu5
  have hUL5 := carry_bounded u L hu.2.2.1 5 (by omega)
  have hUL6 : carry u 6 = 1 := by
    change (u 5 + carry u 5) / 10 = 1
    omega
  have hUL7 : carry u 7 = 1 := by
    change (u 6 + carry u 6) / 10 = 1
    omega
  have hTL7 : carry T 7 = 0 := by
    change (T 6 + carry T 6) / 10 = 0
    omega
  have hTransport := physical_reflected_nine_transport u L 7 hu (by omega)
    hcU hcT hUL7 hUB7 hTL7 hTB7 (by omega)
  obtain ⟨hu7,hUB8,hT7,hTB8,hR7,hRBEq,hUL8,hTL8⟩ := hTransport
  change carry u (L-8) = 0 at hUB8
  change carry T (L-8) = 1 at hTB8
  change carry R (L-7) = carry R (L-8) at hRBEq
  exact ⟨hL11,hu7,hT7,hR7,hUB8,hTB8,by omega,hUL8,hTL8⟩
'''
header='''import P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth
import P196.Direct196Nongrowth.ElevenSixFourteenFutureSeventhCuts

/-!
The SAME incoming corridor propagates the Q5=16/17 reflected cuts through
index7. A generic actual-column lemma is used immediately in the canonical
wrapper. The entire FutureSeventhCuts conclusion remains the first conjunct.
The public actual premises are unchanged. All new modules remain contingent
on their original strict compilation, replay, and full-type/axiom audits.
-/
namespace '''+module+'''
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

'''
source=header+helper+'\ntheorem physical_reflected_nine_transport\n'+physical_header+' := by\n'+setup+branch+'\ntheorem actual196_future_eighth_cuts\n'+actual_header+' := by\n'+actual_proof+'\n#print axioms physical_reflected_nine_transport\n#print axioms actual196_future_eighth_cuts\nend '+module+'\n'
audit_header='import '+module+'\n'+header.split('open DecimalDigits',1)[1].split('\n\n',1)[0]
audit_header='import '+module+'\nopen DecimalDigits'+header.split('open DecimalDigits',1)[1].split('\n\n',1)[0]+'\n\n'
names=['physical_reflected_nine_transport','actual196_future_eighth_cuts']
calls=['u L i hu hi hU0 hT0 hUL hUB hTL hTB hui','t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal']
examples=['example\n'+h+' :=\n  '+module+'.'+n+' '+c+'\n' for h,n,c in zip([physical_header,actual_header],names,calls)]
audit=audit_header+'\n'.join(examples)+'\n'+''.join('#print axioms '+module+'.'+n+'\n' for n in names)
meta={'module':module,'endpoints':[module+'.'+n for n in names],'type_examples':examples,'audit_header':audit_header,'audit_layout':'batched'}
(P/'ElevenSixFourteenFutureEighthCuts.lean.txt').write_text(source)
(P/'ImportedAudit.lean.txt').write_text(audit)
(P/'ENDPOINTS.json').write_text(json.dumps(meta,indent=2,ensure_ascii=False)+'\n')
for name in ['ElevenSixFourteenFutureEighthCuts.lean.txt','ImportedAudit.lean.txt','ENDPOINTS.json']:
 raw=(P/name).read_bytes();print(json.dumps({'path':name,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}))
