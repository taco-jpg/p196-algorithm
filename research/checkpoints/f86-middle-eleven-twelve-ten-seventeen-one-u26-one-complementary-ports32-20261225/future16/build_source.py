from pathlib import Path
import json,re
P=Path(__file__).resolve().parent;m='ComplementaryFutureNineSixteenBound';name='future_nine_sixteen_next_bound'
old=Path('/workspace/scratch/audit-complementary-future-nine-step-0001/ComplementaryFutureNineStep.lean').read_text()
helpers=old[old.index('private theorem row_bit'):old.index('private theorem zero_current')]
prefix='''import P196.Foundations.LychrelDigitSums

namespace P196.Research.ComplementaryFutureNineSixteenBound
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''+helpers+'''private theorem nine_high_one (a : Nat) (ha : a≤1) (h : 1=(9+a)/10) : a=1 := by omega
private theorem two_bits_small (a b : Nat) (ha : a≤1) (hb : b≤1) : a+b<10 := by omega
private theorem seven_small_forces_zero (b c z : Nat) (hb : b≤1) (hc : c≤1)
    (hz : z=7+(7+b)%10) (hd : z%10+(z+c)%10≤9) : b=0 := by
  have bs : b=0 ∨ b=1 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases bs with h0 | h1
  · exact h0
  · rcases cs with c0 | c1 <;> rw [h1] at hz <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at hz <;> subst z <;> omega

private theorem finite_bound : ∀ (q : Fin 19) (a : Fin 2),
    (q.val+1)%10+(16+(q.val+a.val)/10)%10≤9 → q.val≤11 := by decide

private theorem scalar_bound (q a b y : Nat) (hq : q≤18) (ha : a≤1)
    (hb : b=(q+a)/10) (hy : y=(q+1)%10+(16+b)%10) (hl : y≤9) : q≤11 := by
  subst b y
  exact finite_bound ⟨q,Nat.lt_succ_of_le hq⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hl

'''
head='''theorem future_nine_sixteen_next_bound (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+2<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=9) (hqn : q (i+1)=16) (hql : carry q i=1)
    (hBi : nextColumns q L i=0) (hBl : carry (nextColumns q L) i=0) :
    q (i+2)≤11'''
proof=''' := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change ∀ j, j<L+1 → nextColumns C (L+1) j≤9 at hsmall
  change B i=0 at hBi
  change carry B i=0 at hBl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have hi0 : i<L := by omega
  have hi1 : i+1<L := by omega
  have hiB : i<L+1 := Nat.lt.step hi0
  have hi1B : i+1<L+1 := Nat.lt.step hi1
  have hi2B : i+2<L+1 := Nat.lt.step hi
  have qtail := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have qhigh := row_high q L (i+1) hq hi1
  rw [hqn] at qhigh
  have qhn : carry q (L-(i+1))=1 := by
    simp only [Nat.add_assoc] at qhigh
    omega
  have qln : carry q (i+1)=1 := by rw [row_low q i,hqi,hql]
  have qlnn : carry q (i+2)=1 := by
    simpa only [Nat.add_assoc,hqn,qln] using row_low q (i+1)
  have bn : B (i+1)=7 := by
    simpa only [hqn,qln,hqi,qhn,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq hi1 hg
  have bln : carry B (i+1)=0 := by rw [row_low B i,hBi,hBl]
  have bb := row_bit B (L+1) ((L+1)-(i+1)) hB (Nat.sub_le _ _)
  have ci : C i=carry B ((L+1)-(i+1))%10 := by
    simpa only [hBi,hBl,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using row_ng B (L+1) i hB hiB hB0
  have cib : C i≤1 := calc
    C i = carry B ((L+1)-(i+1))%10 := ci
    _ ≤ carry B ((L+1)-(i+1)) := Nat.mod_le _ _
    _ ≤ 1 := bb
  have clb := row_bit C (L+1) i hC (Nat.le_of_lt hiB)
  have cln : carry C (i+1)=0 := by
    rw [row_low C i]
    exact Nat.div_eq_of_lt (two_bits_small _ _ cib clb)
  have bnb := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have cnb := row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)
  have cn : C (i+1)=7+(7+carry B ((L+1)-(i+2)))%10 := by
    simpa only [Nat.add_assoc,bn,bln,Nat.reduceAdd,Nat.reduceMod] using row_ng B (L+1) (i+1) hB hi1B hB0
  have dn : C (i+1)%10+(C (i+1)+carry C ((L+1)-(i+2)))%10≤9 := by
    have he := row_ng C (L+1) (i+1) hC hi1B hC0
    simp only [Nat.add_assoc,cln,Nat.add_zero] at he
    rw [←he]
    exact hsmall (i+1) hi1B
  have bh : carry B ((L+1)-(i+2))=0 := seven_small_forces_zero _ _ _ bnb cnb cn dn
  have bnnHigh := row_high B (L+1) (i+2) hB hi2B
  rw [bh] at bnnHigh
  have bnnBound : B (i+2)≤9 := by omega
  have qnnBit := row_bit q L (L-(i+3)) hq (Nat.sub_le _ _)
  have qnnHigh : carry q (L-(i+2))=(q (i+2)+carry q (L-(i+3)))/10 := by
    simpa only [Nat.add_assoc] using row_high q L (i+2) hq hi
  have bnn : B (i+2)=(q (i+2)+1)%10+(16+carry q (L-(i+2)))%10 := by
    simpa only [Nat.add_assoc,hqn,qlnn] using row_grow q L (i+1) hq hi hg
  exact scalar_bound _ _ _ _ (hq.2.2.1 (i+2) hi) qnnBit qnnHigh bnn bnnBound
'''
s=prefix+head+proof+'\n#print axioms '+name+'\nend P196.Research.'+m+'\n';P.joinpath(m+'.lean').write_text(s)
args=' '.join(x.group(1) for x in re.finditer(r'\(([A-Za-z][A-Za-z0-9_]*(?: [A-Za-z][A-Za-z0-9_]*)*)\s*:',head))
a='import '+m+'\nnamespace P196.Research.'+m+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\n'+head.replace('theorem '+name,'theorem audit_'+name,1)+' :=\n  P196.Research.'+m+'.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.'+m+'Audit\n';P.joinpath(m+'Audit.lean').write_text(a)
runner=Path('/workspace/scratch/audit-complementary-future-nine-step-0001/verify_three_stages.py').read_text().replace("module = 'ComplementaryFutureNineStep'","module = '"+m+"'")
P.joinpath('verify_three_stages.py').write_text(runner)
P.joinpath('PUBLIC_TYPES.json').write_text(json.dumps({'source':head,'literal_audit':head.replace('theorem '+name,'theorem audit_'+name,1)},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Actual growing q and nongrowing B/C/D, q_i=9,q_next=16,B_i=0,lowq_i1,lowB_i0, all D columns≤9 force q_nextnext≤11. No realizability or full branch claim.','originals':0,'prior_stages_repeated':0},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode())}))
