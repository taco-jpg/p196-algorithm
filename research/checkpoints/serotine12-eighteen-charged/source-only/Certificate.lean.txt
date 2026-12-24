import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair00
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair01
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair02
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair03
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair04
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair05
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair06
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair07
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair08
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair09
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair10
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair11
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair12
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair13
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair14
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair15
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair16
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair17
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair18
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair19
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair20
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair21
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair22
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair23
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair24
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair25
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair26
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair27
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair28
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair29
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair30
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair31
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair32
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair33
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair34
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair35
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair36
import P196.NeutralNineBoundaryClock.EighteenCharged.Cases.Pair37
import P196.NeutralNineBoundaryClock.EighteenLiteral.Rows.A00
import P196.NeutralNineBoundaryClock.EighteenLiteral.Rows.A01
import P196.NeutralNineBoundaryClock.EighteenLiteral.Rows.A02
import P196.NeutralNineBoundaryClock.EighteenLiteral.Rows.A03
import P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate

/-! Symbolic assembly only. Existing first-coefficient0..3 rows and the
existing nineteen-tail theorem are imported unchanged, with no repeated
trajectory decision. The finite charge premise remains explicit here. -/
namespace NeutralNineBoundaryClock.EighteenCharged
open NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem all_phase_pairs (q j : Nat) (hq : q<38) (hj : j<2) :
    RemainingAt (2*q+j) := by
  have hcases : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25 ∨ q=26 ∨ q=27 ∨ q=28 ∨ q=29 ∨ q=30 ∨ q=31 ∨ q=32 ∨ q=33 ∨ q=34 ∨ q=35 ∨ q=36 ∨ q=37 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_00_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_01_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_02_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_03_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_04_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_05_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_06_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_07_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_08_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_09_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_10_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_11_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_12_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_13_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_14_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_15_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_16_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_17_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_18_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_19_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_20_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_21_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_22_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_23_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_24_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_25_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_26_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_27_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_28_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_29_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_30_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_31_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_32_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_33_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_34_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_35_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_36_rejects ⟨j,hj⟩
  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_37_rejects ⟨j,hj⟩

private theorem remaining_rejects (t : Nat) (ht : t<76) : RemainingAt t := by
  have h := all_phase_pairs (t/2) (t%2) (by omega) (Nat.mod_lt _ (by decide))
  have he : 2*(t/2)+t%2=t := by omega
  simpa only [he] using h

/-- Necessary original rejection under the charge already forced by
the SAME228-row physical cap. This does not assert free-domain emptiness. -/
theorem charged_follows_eq_false (a b t : Nat)
    (ha : a<19) (hb : b<19) (ht : t<76)
    (hcharge : ((a : Int)-(b : Int))%11=rho t) :
    NineteenLiteral.originalFollows 228 t
      ([a,b]++List.replicate 18 9)=false := by
  by_cases hnine : b=9
  · subst b
    have hword : [a,9]++List.replicate 18 9=a::List.replicate 19 9 := by
      simp only [List.cons_append,List.nil_append,List.replicate_succ]
    rw [hword]
    exact NineteenLiteral.follows_228_eq_false a t ha ht
  · by_cases hsmall : a<4
    · have hc : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact EighteenLiteral.fresh_row00_rejects b t hb hnine ht
      · exact EighteenLiteral.fresh_row01_rejects b t hb hnine ht
      · exact EighteenLiteral.fresh_row02_rejects b t hb hnine ht
      · exact EighteenLiteral.fresh_row03_rejects b t hb hnine ht

    · have hrem := remaining_rejects t ht ⟨a-4,by omega⟩ ⟨b,hb⟩ hnine
      have he : a-4+4=a := by omega
      simpa only [he] using hrem (by simpa only [he] using hcharge)

#print axioms charged_follows_eq_false
end NeutralNineBoundaryClock.EighteenCharged
