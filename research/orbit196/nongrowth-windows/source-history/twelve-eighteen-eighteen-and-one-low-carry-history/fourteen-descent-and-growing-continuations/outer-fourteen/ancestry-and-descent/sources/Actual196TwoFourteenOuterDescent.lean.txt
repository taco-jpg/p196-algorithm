import P196.Actual196TwoFourteenOuterLastRows
import P196.Actual196TwoFourteenEighteenDescent

/-!
Compose the complete actual seven-row R23/R24/R25 history with the verified
Eighteen return. The p=0 and p=1/z=0 arms remain explicit. In the p=z=1 arm,
the same source returns sixteen actual times earlier at width smaller by five,
unless its second predecessor is the retained c=1 growing residual.
No whole-branch exclusion or assertion about decimal 196 is made here.
-/
namespace Actual196TwoFourteenOuterDescent

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196TwoFourteenOuterAncestry
open Actual196TwoFourteenEighteenDescent
open Actual196FourteenSourceEighteenNongrowingReturn
open Actual196FourteenSourceNineReturnSlice (FiveTwelveGrowingPorts)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def PreviousColumnRow
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) : Prop :=
  Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode

def SevenStepFrame
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,14,11,17] ∧ 8 ≤ L ∧
  (PreviousColumnRow t L d e1 J1 0 ∧ J1 = L ∧
    wordPrefix (columnSum e1 J1) 4 = [1,7,5,18] ∧
    TwoFourteenNongrowingPorts (columnSum e1 J1) J1) ∧
  (PreviousColumnRow (t-1) J1 e1 e2 J2 1 ∧ J2+1 = J1 ∧ 7 ≤ J2 ∧
    OneSevenFiveGrowingPorts (columnSum e2 J2) J2 n0 ∧
    wordPrefix (columnSum e2 J2) 4 = [10,15,9,8] ∧ (J2 = 7 → n0 = 1)) ∧
  (PreviousColumnRow (t-2) J2 e2 e3 J3 0 ∧ J3 = J2 ∧ 7 ≤ J3 ∧
    wordPrefix (columnSum e3 J3) 4 = [5,7,9,14] ∧
    FiveSevenNineNongrowingPorts (columnSum e3 J3) J3) ∧
  (PreviousColumnRow (t-3) J3 e3 e4 J4 1 ∧ J4+1 = J3 ∧ 6 ≤ J4 ∧
    FiveTwelveGrowingPorts (columnSum e4 J4) J4 p z r n4 ∧
    DecimalDigits.carry (columnSum e4 J4) 4 = r ∧
    wordPrefix (columnSum e4 J4) 4 = [14,2+9*p,7+9*z,7+9*r] ∧
    (J4 = 6 → z = r ∧ n4 = p) ∧ (J4 = 7 → r = 1 ∧ n4 = z) ∧
    (J4 = 6 → p = 0 ∧ z = 1 ∧ r = 1 ∧ n4 = 0)) ∧
  (PreviousColumnRow (t-4) J4 e4 e5 J5 0 ∧ J5 = J4 ∧ 6 ≤ J5 ∧
    wordPrefix (columnSum e5 J5) 4 =
      [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r] ∧
    FourteenTwoNongrowingPorts (columnSum e5 J5) J5 p z r) ∧
  (PreviousColumnRow (t-5) J5 e5 e6 J6 0 ∧ J6 = J5 ∧ 6 ≤ J6 ∧
    wordPrefix (columnSum e6 J6) 4 = [3,10+2*p,11+5*p+2*z,6+5*z+2*r] ∧
    SevenOnePlusNongrowingPorts (columnSum e6 J6) J6 p z r) ∧
  (PreviousColumnRow (t-6) J6 e6 e7 J7 1 ∧ J7+1 = J6 ∧ 5 ≤ J7 ∧
    FiveTwelveGrowingPorts (columnSum e7 J7) J7 a b c n7 ∧
    ThreeTenPlusGrowingCases (columnSum e7 J7) p z r a b c n7)

theorem actual_two_fourteen_seven_step_history
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) :
    ∃ e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7,
      SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
        J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 := by
  have history := actual_two_fourteen_earlier_incoming_history t L d hL hd hp
  obtain ⟨hp0,hL0,e1,J1,he1,hJ1,hw1,hcols1,ho1,hp1,hports1,hnext1⟩ := history
  obtain ⟨_hp1,_hL1,e2,J2,he2,hJ2,hL2,hw2,hcols2,ho2,n0,hports2,hp2,hcenter2,hnext2⟩ := hnext1
  obtain ⟨_hp2,_hL2,e3,J3,he3,hJ3,hw3,hcols3,ho3,hp3,hports3,hnext3⟩ := hnext2
  obtain ⟨_hp3,hL3,e4,J4,he4,hJ4,hL4,hw4,hcols4,ho4,p,z,r,n4,hports4,hcarry4,hp4,hsmall46,hsmall47,hnext4,hsmall4⟩ := hnext3
  obtain ⟨_hp4,_hL4,_hpbit,_hzbit,_hrbit,e5,J5,he5,hJ5,hw5,hcols5,ho5,hp5,hports5,hnext5⟩ := hnext4
  obtain ⟨_hp5,hL5,_hpbit5,_hzbit5,_hrbit5,e6,J6,he6,hJ6,hw6,hcols6,ho6,hp6,hports6,hnext6⟩ := hnext5
  obtain ⟨_hp6,hL6,_hpbit6,_hzbit6,_hrbit6,e7,J7,he7,hJ7,hL7,hw7,hcols7,ho7,a,b,c,n7,hports7,hcases7⟩ := hnext6
  have hs1 : PreviousColumnRow t L d e1 J1 0 := ⟨he1,hw1,hcols1,ho1⟩
  have hs2 : PreviousColumnRow (t-1) J1 e1 e2 J2 1 := ⟨he2,hw2,hcols2,ho2⟩
  have hs3 : PreviousColumnRow (t-2) J2 e2 e3 J3 0 :=
    ⟨by simpa only [Nat.sub_sub] using he3,hw3,hcols3,ho3⟩
  have hs4 : PreviousColumnRow (t-3) J3 e3 e4 J4 1 :=
    ⟨by simpa only [Nat.sub_sub] using he4,hw4,hcols4,ho4⟩
  have hs5 : PreviousColumnRow (t-4) J4 e4 e5 J5 0 :=
    ⟨by simpa only [Nat.sub_sub] using he5,hw5,hcols5,ho5⟩
  have hs6 : PreviousColumnRow (t-5) J5 e5 e6 J6 0 :=
    ⟨by simpa only [Nat.sub_sub] using he6,hw6,hcols6,ho6⟩
  have hs7 : PreviousColumnRow (t-6) J6 e6 e7 J7 1 :=
    ⟨by simpa only [Nat.sub_sub] using he7,hw7,hcols7,ho7⟩
  exact ⟨e1,e2,e3,e4,e5,e6,e7,J1,J2,J3,J4,J5,J6,J7,p,z,r,n0,n4,a,b,c,n7,
    hp0,hL0,⟨hs1,hJ1,hp1,hports1⟩,
    ⟨hs2,hJ2,hL2,hports2,hp2,hcenter2⟩,
    ⟨hs3,hJ3,hL3,hp3,hports3⟩,
    ⟨hs4,hJ4,hL4,hports4,hcarry4,hp4,hsmall46,hsmall47,hsmall4⟩,
    ⟨hs5,hJ5,hL5,hp5,hports5⟩,⟨hs6,hJ6,hL6,hp6,hports6⟩,
    ⟨hs7,hJ7,hL7,hports7,hcases7⟩⟩

theorem seven_step_eighteen_return_or_growing
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpone : p = 1) (hzone : z = 1) :
    SixteenStepReturn t L ∨ (c = 1 ∧ OneGrowingResidual (t-7) J7 r) := by
  obtain ⟨_hp,_hL,hs1,hs2,hs3,hs4,hs5,hs6,hs7⟩ := history
  obtain ⟨_step1,hJ1,_pref1,_ports1⟩ := hs1
  obtain ⟨_step2,hJ2,_bound2,_ports2,_pref2,_center2⟩ := hs2
  obtain ⟨_step3,hJ3,_bound3,_pref3,_ports3⟩ := hs3
  obtain ⟨_step4,hJ4,_bound4,ports4,_carry4,_pref4,_small46,_small47,_small4⟩ := hs4
  obtain ⟨_step5,hJ5,_bound5,_pref5,_ports5⟩ := hs5
  obtain ⟨_step6,hJ6,_bound6,_pref6,_ports6⟩ := hs6
  obtain ⟨step7,hJ7,bound7,ports7,cases7⟩ := hs7
  have hr : r < 2 := ports4.2.2.1
  have hc : c < 2 := ports7.2.2.1
  have he7 : Canonical (orbit 196 (t-7)) e7 J7 := by
    simpa only [Nat.sub_sub] using step7.1
  have hshape : wordPrefix (columnSum e7 J7) 4 = [12,18,18,2+2*r+9*c] := by
    rcases cases7 with h | h | h | h
    · have hpzero := h.1
      omega
    · have hzzero := h.2.1
      omega
    · have hzzero := h.2.1
      omega
    · exact h.2.2.2.2.1
  have endpoint : OuterEighteenEndpoint t L r c J7 e7 :=
    ⟨he7,by omega,bound7,hr,hc,hshape⟩
  exact outer_eighteen_return_or_one_growing t L r c J7 e7 endpoint

def RemainingOuterCase
    (t J7 p z r c : Nat) : Prop :=
  p = 0 ∨ (p = 1 ∧ z = 0) ∨
    (p = 1 ∧ z = 1 ∧ c = 1 ∧ OneGrowingResidual (t-7) J7 r)

theorem seven_step_return_or_remaining
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    SixteenStepReturn t L ∨ RemainingOuterCase t J7 p z r c := by
  have ports4 := history.2.2.2.2.2.1.2.2.2.1
  have hpbit : p < 2 := ports4.1
  have hzbit : z < 2 := ports4.2.1
  by_cases hpzero : p = 0
  · exact Or.inr (Or.inl hpzero)
  · have hpone : p = 1 := by omega
    by_cases hzzero : z = 0
    · exact Or.inr (Or.inr (Or.inl ⟨hpone,hzzero⟩))
    · have hzone : z = 1 := by omega
      rcases seven_step_eighteen_return_or_growing t L d e1 e2 e3 e4 e5 e6 e7
        J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history hpone hzone with hret | hgrow
      · exact Or.inl hret
      · exact Or.inr (Or.inr (Or.inr ⟨hpone,hzone,hgrow.1,hgrow.2⟩))

def RemainingOuterOccurrence (t L : Nat) : Prop :=
  ∃ d, Canonical (orbit 196 t) d L ∧
    ∃ e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7,
      SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
        J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
      RemainingOuterCase t J7 p z r c

theorem actual_two_fourteen_return_or_remaining
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) :
    SixteenStepReturn t L ∨ RemainingOuterOccurrence t L := by
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,J1,J2,J3,J4,J5,J6,J7,p,z,r,n0,n4,a,b,c,n7,hframe⟩ :=
    actual_two_fourteen_seven_step_history t L d hL hd hp
  rcases seven_step_return_or_remaining t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 hframe with hret | hremaining
  · exact Or.inl hret
  · exact Or.inr ⟨d,hd,e1,e2,e3,e4,e5,e6,e7,J1,J2,J3,J4,J5,J6,J7,
      p,z,r,n0,n4,a,b,c,n7,hframe,hremaining⟩

theorem actual_two_fourteen_has_narrower_remaining
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) :
    ∃ u K, u ≤ t ∧ K ≤ L ∧ RemainingOuterOccurrence u K := by
  induction L using Nat.strongRecOn generalizing t d with
  | ind L ih =>
    rcases actual_two_fourteen_return_or_remaining t L d hL hd hp with hret | hremaining
    · obtain ⟨e,K,he,hKL,hK,_ht,hless,hsource⟩ := hret
      obtain ⟨u,J,hu,hJ,hrest⟩ := ih K hless (t-16) e (by omega) he hsource
      exact ⟨u,J,by omega,by omega,hrest⟩
    · exact ⟨t,L,Nat.le_refl t,Nat.le_refl L,hremaining⟩

theorem no_two_fourteen_of_no_remaining
    (hclosed : ∀ t L, RemainingOuterOccurrence t L → False)
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) : False := by
  obtain ⟨u,K,_hu,_hK,hrest⟩ := actual_two_fourteen_has_narrower_remaining t L d hL hd hp
  exact hclosed u K hrest

#print axioms actual_two_fourteen_seven_step_history
#print axioms seven_step_eighteen_return_or_growing
#print axioms seven_step_return_or_remaining
#print axioms actual_two_fourteen_return_or_remaining
#print axioms actual_two_fourteen_has_narrower_remaining
#print axioms no_two_fourteen_of_no_remaining

end Actual196TwoFourteenOuterDescent
