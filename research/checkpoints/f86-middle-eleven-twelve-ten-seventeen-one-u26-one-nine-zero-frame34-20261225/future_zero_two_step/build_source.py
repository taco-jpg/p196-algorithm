from pathlib import Path
import json
P=Path(__file__).resolve().parent;m='ComplementaryFutureZeroTwoStep';name='future_zero_polarity_two_step'
old=Path('/workspace/scratch/audit-complementary-future-nine-step-0001/ComplementaryFutureNineStep.lean').read_text();helpers=old[old.index('private theorem row_bit'):old.index('private theorem zero_current')];zero=old[old.index('private theorem zero_current'):old.index('private theorem finite_zero')]
defs='''private def qback (x a : Nat) := (x+a)/10
private def bn (v : Nat) := (v+1)%10+9
private def bnn (v x a : Nat) := (x+(v+1)/10)%10+(v+qback x a)%10
private def bh (v x a b : Nat) := (bnn v x a+b)/10
private def cn (v x a b : Nat) := bn v%10+(bn v+bh v x a b)%10
private def cnn (v x a b : Nat) := (bnn v x a+bn v/10)%10+(bnn v x a+b)%10
private def ch (v x a b c : Nat) := (cnn v x a b+c)/10
private def good (v x a b c : Nat) : Prop :=
  (v+qback x a)/10=0 ∧ (bn v+bh v x a b)/10=1 ∧
  (cn v x a b+1)%10+(cn v x a b+ch v x a b c)%10≤9 ∧
  (cnn v x a b+(cn v x a b+1)/10)%10+(cnn v x a b+c)%10≤9

private theorem finite_two : ∀ (x : Fin 19) (a b c : Fin 2),
    ¬good 2 x.val a.val b.val c.val := by
  unfold good ch cnn cn bh bnn bn qback
  decide
private theorem finite_one : ∀ (x : Fin 19) (a b c : Fin 2),
    good 1 x.val a.val b.val c.val → x.val≠1 := by
  unfold good ch cnn cn bh bnn bn qback
  decide
private theorem finite_seven : ∀ (x : Fin 19) (a b c : Fin 2),
    good 7 x.val a.val b.val c.val → x.val=2 ∨ x.val=11 := by
  unfold good ch cnn cn bh bnn bn qback
  decide

private theorem scalar_support (v x a b c : Nat)
    (hx : x≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hg : good v x a b c) : v≠2 ∧ (v=1 → x≠1) ∧ (v=7 → x=2 ∨ x=11) := by
  refine ⟨?_,?_,?_⟩
  · intro hv
    subst v
    exact finite_two ⟨x,Nat.lt_succ_of_le hx⟩ ⟨a,Nat.lt_succ_of_le ha⟩
      ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ hg
  · intro hv
    subst v
    exact finite_one ⟨x,Nat.lt_succ_of_le hx⟩ ⟨a,Nat.lt_succ_of_le ha⟩
      ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ hg
  · intro hv
    subst v
    exact finite_seven ⟨x,Nat.lt_succ_of_le hx⟩ ⟨a,Nat.lt_succ_of_le ha⟩
      ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ hg

private theorem nine_high_zero (a : Nat) (ha : a≤1) (hh : 0=(9+a)/10) : a=0 := by omega

'''
header='''theorem future_zero_polarity_two_step (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+2<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=9) (hql : carry q i=1) (hqh : carry q (L-i)=0)
    (hBi : nextColumns q L i=9) (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=1) :
    q (i+1)≠2 ∧ (q (i+1)=1 → q (i+2)≠1) ∧
    (q (i+1)=7 → q (i+2)=2 ∨ q (i+2)=11)'''
proof=''' := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change ∀ j, j<L+1 → nextColumns C (L+1) j≤9 at hsmall
  change B i=9 at hBi
  change carry B i=0 at hBl
  change carry C i=1 at hCl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have hi0 : i<L := by omega
  have hi1 : i+1<L := by omega
  have hiB : i<L+1 := Nat.lt.step hi0
  have hi1B : i+1<L+1 := Nat.lt.step hi1
  have hi2B : i+2<L+1 := Nat.lt.step hi
  have qbit1 := row_bit q L (L-(i+1)) hq (Nat.sub_le _ _)
  have qh1 : carry q (L-(i+1))=0 := by
    have he : 0=(9+carry q (L-(i+1)))/10 := by
      simpa only [hqh,hqi] using row_high q L i hq hi0
    exact nine_high_zero _ qbit1 he
  have ql1 : carry q (i+1)=1 := by rw [row_low q i,hqi,hql]
  have ql2 : carry q (i+2)=(q (i+1)+1)/10 := by
    simpa only [Nat.add_assoc,ql1] using row_low q (i+1)
  have qa := row_bit q L (L-(i+3)) hq (Nat.sub_le _ _)
  have ba := row_bit B (L+1) ((L+1)-(i+3)) hB (Nat.sub_le _ _)
  have ca := row_bit C (L+1) ((L+1)-(i+3)) hC (Nat.sub_le _ _)
  have qh2 : carry q (L-(i+2))=qback (q (i+2)) (carry q (L-(i+3))) := by
    simpa only [qback,Nat.add_assoc] using row_high q L (i+2) hq hi
  have qhCurrent : (q (i+1)+qback (q (i+2)) (carry q (L-(i+3))))/10=0 := by
    simpa only [Nat.add_assoc,qh1,qh2] using (row_high q L (i+1) hq hi1).symm
  have b1 : B (i+1)=bn (q (i+1)) := by
    simpa only [bn,hqi,ql1,qh1,Nat.add_zero] using row_grow q L i hq hi1 hg
  have b2 : B (i+2)=bnn (q (i+1)) (q (i+2)) (carry q (L-(i+3))) := by
    simpa only [bnn,Nat.add_assoc,ql2,qh2] using row_grow q L (i+1) hq hi hg
  have bl1 : carry B (i+1)=0 := by rw [row_low B i,hBi,hBl]
  have bl2 : carry B (i+2)=bn (q (i+1))/10 := by
    simpa only [Nat.add_assoc,b1,bl1,Nat.add_zero] using row_low B (i+1)
  have bb1 := row_bit B (L+1) ((L+1)-(i+1)) hB (Nat.sub_le _ _)
  have cb1 := row_bit C (L+1) ((L+1)-(i+1)) hC (Nat.sub_le _ _)
  have ci : C i=9+(9+carry B ((L+1)-(i+1)))%10 := by
    simpa only [hBi,hBl,Nat.reduceAdd,Nat.reduceMod] using row_ng B (L+1) i hB hiB hB0
  have di : (C i+1)%10+(C i+carry C ((L+1)-(i+1)))%10≤9 := by
    have he := row_ng C (L+1) i hC hiB hC0
    simp only [hCl] at he
    rw [←he]
    exact hsmall i hiB
  obtain ⟨bh1,cn0⟩ := zero_current _ _ _ bb1 cb1 ci di
  have cl1 : carry C (i+1)=1 := by rw [row_low C i,cn0,hCl]
  have bh2 : carry B ((L+1)-(i+2))=
      bh (q (i+1)) (q (i+2)) (carry q (L-(i+3))) (carry B ((L+1)-(i+3))) := by
    simpa only [bh,Nat.add_assoc,b2] using row_high B (L+1) (i+2) hB hi2B
  have bhCurrent : (bn (q (i+1))+bh (q (i+1)) (q (i+2))
      (carry q (L-(i+3))) (carry B ((L+1)-(i+3))))/10=1 := by
    simpa only [Nat.add_assoc,bh1,b1,bh2] using (row_high B (L+1) (i+1) hB hi1B).symm
  have c1 : C (i+1)=cn (q (i+1)) (q (i+2))
      (carry q (L-(i+3))) (carry B ((L+1)-(i+3))) := by
    simpa only [cn,Nat.add_assoc,b1,bl1,bh2,Nat.add_zero] using row_ng B (L+1) (i+1) hB hi1B hB0
  have cl2 : carry C (i+2)=(cn (q (i+1)) (q (i+2))
      (carry q (L-(i+3))) (carry B ((L+1)-(i+3)))+1)/10 := by
    simpa only [Nat.add_assoc,c1,cl1] using row_low C (i+1)
  have c2 : C (i+2)=cnn (q (i+1)) (q (i+2))
      (carry q (L-(i+3))) (carry B ((L+1)-(i+3))) := by
    simpa only [cnn,Nat.add_assoc,b2,bl2] using row_ng B (L+1) (i+2) hB hi2B hB0
  have ch2 : carry C ((L+1)-(i+2))=ch (q (i+1)) (q (i+2))
      (carry q (L-(i+3))) (carry B ((L+1)-(i+3))) (carry C ((L+1)-(i+3))) := by
    simpa only [ch,Nat.add_assoc,c2] using row_high C (L+1) (i+2) hC hi2B
  have d1 : (cn (q (i+1)) (q (i+2)) (carry q (L-(i+3))) (carry B ((L+1)-(i+3)))+1)%10+
      (cn (q (i+1)) (q (i+2)) (carry q (L-(i+3))) (carry B ((L+1)-(i+3)))+
       ch (q (i+1)) (q (i+2)) (carry q (L-(i+3))) (carry B ((L+1)-(i+3))) (carry C ((L+1)-(i+3))))%10≤9 := by
    have he := row_ng C (L+1) (i+1) hC hi1B hC0
    simp only [Nat.add_assoc,cl1,c1,ch2] at he
    rw [←he]
    exact hsmall (i+1) hi1B
  have d2 : (cnn (q (i+1)) (q (i+2)) (carry q (L-(i+3))) (carry B ((L+1)-(i+3)))+
      (cn (q (i+1)) (q (i+2)) (carry q (L-(i+3))) (carry B ((L+1)-(i+3)))+1)/10)%10+
      (cnn (q (i+1)) (q (i+2)) (carry q (L-(i+3))) (carry B ((L+1)-(i+3)))+carry C ((L+1)-(i+3)))%10≤9 := by
    have he := row_ng C (L+1) (i+2) hC hi2B hC0
    simp only [Nat.add_assoc,c2,cl2] at he
    rw [←he]
    exact hsmall (i+2) hi2B
  exact scalar_support _ _ _ _ _ (hq.2.2.1 (i+2) hi) qa ba ca
    ⟨qhCurrent,bhCurrent,d1,d2⟩
'''
s='import P196.Foundations.LychrelDigitSums\n\nnamespace P196.Research.'+m+'\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n'+helpers+zero+defs+header+proof+'\n#print axioms '+name+'\nend P196.Research.'+m+'\n';P.joinpath(m+'.lean').write_text(s)
ah=header.replace('theorem '+name,'theorem audit_'+name,1);args='q L i hq hB hi hg hB0 hC0 hsmall hqi hql hqh hBi hBl hCl'
a='import '+m+'\nnamespace P196.Research.'+m+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\n'+ah+' :=\n  P196.Research.'+m+'.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.'+m+'Audit\n';P.joinpath(m+'Audit.lean').write_text(a)
r=Path('/workspace/scratch/audit-complementary-future-nine-eighteen-nine-0001/verify_three_stages.py').read_text().replace("module = 'ComplementaryFutureNineEighteenNine'","module = '"+m+"'");P.joinpath('verify_three_stages.py').write_text(r)
P.joinpath('PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':ah},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Actual complementary future zero polarity: q_i9,lowq_i1,qback_i0,B_i9,lowB_i0,lowC_i1. The next digit is not2; next1 excludes following1; next7 forces following2or11.','uniform_nine_propagation':False,'whole_branch_exclusion':False,'originals':0,'prior_stages_repeated':0},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode())}))
