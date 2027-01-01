import Lean
import P196.Actual196SixThirteenOneNineFirstFamily
import P196.GrowingZeroReverseNineTailObstruction

/-!
A selected actual seven-column obstruction. Both predecessors are the SAME
canonical words supplied by the existing actual mode interfaces. The two
reverse carries used by the accepted source-nine obstruction are derived
from the full maps, independently of the finite-tail witnesses.
The remaining head-eighteen family and original FirstHit cases remain open.
-/
namespace Actual196SixThirteenSevenFifteenZeroObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveSixteenZeroSeventh
open Actual196SixThirteenOneNineFirstFamily

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "sevenFifteenFirstFamily%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenOneNineFirstFamily
    (`Actual196SixThirteenOneNineFirstFamily ++ n.getId)))

private theorem seven_fifteen_zero_nongrowing_tail
    (s : List Nat) (h : NoOverflow [7,15,0] s 1 1) :
    s=[13,7,0] := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 := nongrowing_inverse_unique 7 A 1 1 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  change A=13 ∧ z=0 ∧ SevenColumn.carry A 1=1 at h0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := nongrowing_inverse_unique 15 B 1 0 w
    (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  change B=7 ∧ w=0 ∧ SevenColumn.carry B 1=0 at h1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,v,s3,hs2,_hC,_hv,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (zeroSeventhAccepted% nongrowing_zero_zero) C v hy2 he2
  cases tail2
  rw [hs0,hs1,hs2,h0.1,h1.1,h2.1]
  all_goals rfl

private theorem seven_zero_growing_tail
    (u : Nat) (hu : u<2) (s : List Nat)
    (h : OverflowTail [7,0] s (6+9*u) u u) :
    s=[10,9] := by
  obtain ⟨A,b,s1,hs0,hA,hb,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,c,s2,hs1,hB,hc,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hfirst := growing_source_balance 6 1 u A b c
    (by decide) (by decide) hu hA hb hc hy0 he0 hy1
  rw [hfirst.2,hfirst.1] at he1
  have hb1 : b=1 := by
    have hbcases : b=0 ∨ b=1 := by omega
    rcases hbcases with hb0 | hb1
    · have hccases : c=0 ∨ c=1 := by omega
      rcases hccases with hc0 | hc1
      · have hh := he1
        rw [hb0,hc0] at hh
        change 0=B%10+1 at hh
        omega
      · have hh := he1
        rw [hb0,hc1] at hh
        change 0=B%10+2 at hh
        omega
    · exact hb1
  have hc0 : c=0 := by
    have hccases : c=0 ∨ c=1 := by omega
    rcases hccases with hc0 | hc1
    · exact hc0
    · have hh := he1
      rw [hb1,hc1] at hh
      change 0=(B+1)%10+1 at hh
      omega
  have hB9 : B=9 := by
    have hh := he1
    rw [hb1,hc0] at hh
    change 0=(B+1)%10 at hh
    omega
  cases tail1
  rw [hs0,hs1,hfirst.1,hb1,hB9]
  all_goals rfl

private theorem nongrowing_zero_actual_reverse
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 7≤K)
    (ho : DecimalDigits.carry q K=0)
    (hq6 : q 6=0) (hout : nextColumns q K 6=0) :
    DecimalDigits.carry q (K-7)=0 := by
  have he := folded_emission_no_overflow q K 6 (by omega) ha.2.2.2.1 ho
  have hindex : K-1-6=K-7 := by omega
  rw [hout,hq6,hindex] at he
  simp only [Nat.zero_add] at he
  have hl := DecimalDigits.carry_bounded q K ha.2.2.1 6 (by omega)
  have hr := DecimalDigits.carry_bounded q K ha.2.2.1 (K-7) (by omega)
  have hl10 : DecimalDigits.carry q 6<10 := by omega
  have hr10 : DecimalDigits.carry q (K-7)<10 := by omega
  rw [Nat.mod_eq_of_lt hl10,Nat.mod_eq_of_lt hr10] at he
  omega

private theorem growing_ten_nine_zero_actual_ports
    (p q : Nat → Nat) (K L : Nat) (ha : Admissible K p)
    (hK : 8≤K) (hKL : K+1=L)
    (ho : DecimalDigits.carry p K=1)
    (hmap : ∀ i, i<L → nextColumns p K i=q i)
    (hp5 : p 5=10) (hp6 : p 6=9) (hq6 : q 6=0) :
    DecimalDigits.carry p 7=1 ∧ DecimalDigits.carry p (K-7)=0 := by
  have hc5 := DecimalDigits.carry_bounded p K ha.2.2.1 5 (by omega)
  have hc5cases : DecimalDigits.carry p 5=0 ∨ DecimalDigits.carry p 5=1 := by omega
  have hl6 : DecimalDigits.carry p 6=1 := by
    change (p 5+DecimalDigits.carry p 5)/10=1
    rw [hp5]
    rcases hc5cases with h | h <;> rw [h] <;> decide +kernel
  have hl7 : DecimalDigits.carry p 7=1 := by
    change (p 6+DecimalDigits.carry p 6)/10=1
    rw [hp6,hl6]
    all_goals decide +kernel
  have hdelay := folded_delay_update p K 5 (by omega) ha.2.2.2.1
  have hindex6 : K-1-5=K-6 := by omega
  rw [hp5,hindex6] at hdelay
  have he := folded_emission_overflow p K 6 (by omega) ho
  rw [hmap 6 (by omega),hq6,hp6,hl6,hdelay] at he
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at he
  have hr6 := DecimalDigits.carry_bounded p K ha.2.2.1 (K-6) (by omega)
  have hr6cases : DecimalDigits.carry p (K-6)=0 ∨
      DecimalDigits.carry p (K-6)=1 := by omega
  have hr6zero : DecimalDigits.carry p (K-6)=0 := by
    rcases hr6cases with hzero | hone
    · exact hzero
    · have hh := he
      rw [hone] at hh
      have hfalse : (0 : Nat)=1 := hh
      exact False.elim (Nat.zero_ne_one hfalse)
  have htransition := (folded_carry_transition p K 6
    (by omega) ha.2.2.2.1).2
  have hindex7 : K-1-6=K-7 := by omega
  rw [hr6zero,hp6,hindex7] at htransition
  have hr7 := DecimalDigits.carry_bounded p K ha.2.2.1 (K-7) (by omega)
  have hr7cases : DecimalDigits.carry p (K-7)=0 ∨
      DecimalDigits.carry p (K-7)=1 := by omega
  have hr7zero : DecimalDigits.carry p (K-7)=0 := by
    rcases hr7cases with hzero | hone
    · exact hzero
    · have hh := htransition
      rw [hone] at hh
      have hfalse : (0 : Nat)=1 := hh
      exact False.elim (Nat.zero_ne_one hfalse)
  exact ⟨hl7,hr7zero⟩

theorem actual_six_thirteen_seven_fifteen_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 9≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,13,9,7,7,15,0]) :
    False := by
  obtain ⟨e,K,he,hKL,ho,hcols,hno,hfour,_hage⟩ :=
    (firstFamilySelected% actual_low_fifth_nongrowing_seven)
      t L 7 15 0 d (by omega) (by decide) hd hp
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have hK : 9≤K := by omega
  obtain ⟨rest,hlist,htail⟩ :=
    (firstFamilySelected% selected_nongrowing_tail) q [7,15,0] hno hfour
  have hrest := seven_fifteen_zero_nongrowing_tail rest htail
  have hqseven : wordPrefix q 7=[3,6,9,13,13,7,0] := by
    rw [hlist,hrest]
    all_goals rfl
  have hq6 := congrArg (fun xs : List Nat => xs.getD 6 0) hqseven
  change q 6=0 at hq6
  have hd6 := congrArg (fun xs : List Nat => xs.getD 6 0) hp
  change columnSum d L 6=0 at hd6
  have hqout : nextColumns q K 6=0 :=
    (hcols 6 (by omega)).trans hd6
  have hqreverse := nongrowing_zero_actual_reverse q K hq
    (by omega) ho hq6 hqout
  obtain ⟨f,J,hf,_hJfour,hJK,_hnext,hpq,hmode,_hpreviousAge⟩ :=
    (firstFamilySelected% actual_three_six_growing_predecessor)
      (t-1) K e (by omega) he hfour
  let p := columnSum f J
  have hpword : Admissible J p := canonical_admissible _ _ _ hf
  have hJ : 8≤J := by omega
  have himage := (firstFamilySelected% image_seven) p J K e
    (by omega) hpq
  have himage7 : wordPrefix (nextColumns p J) 7=[3,6,9,13,13,7,0] :=
    himage.trans hqseven
  have hfulltail := (firstFamilySelected% three_six_growing_seven_tail)
    13 7 0 J p hpword (by omega) hmode himage7
  obtain ⟨_a,_b,_c,u,s,_ha,_hb,_hc,hu,hsegment,hs⟩ :=
    (sevenFifteenFirstFamily% growing_initial_full_tail)
      6 7 0 (by decide) (by decide) (segment p 1 6) hfulltail
  have hs9 := seven_zero_growing_tail u hu s hs
  rw [hs9] at hsegment
  have hp5 := congrArg (fun xs : List Nat => xs.getD 4 0) hsegment
  have hp6 := congrArg (fun xs : List Nat => xs.getD 5 0) hsegment
  change p 5=10 at hp5
  change p 6=9 at hp6
  have hports := growing_ten_nine_zero_actual_ports p q J K hpword
    hJ hJK hmode hpq hp5 hp6 hq6
  exact GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
    p q J K 7 hpword hq hJK hpq hmode (by decide) (by omega)
    hp6 hports.1 hports.2 hqreverse

end Actual196SixThirteenSevenFifteenZeroObstruction

#print axioms Actual196SixThirteenSevenFifteenZeroObstruction.actual_six_thirteen_seven_fifteen_zero_impossible
