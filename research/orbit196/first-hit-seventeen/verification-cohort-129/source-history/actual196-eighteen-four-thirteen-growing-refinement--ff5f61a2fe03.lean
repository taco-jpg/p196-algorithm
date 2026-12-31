import P196.Actual196EighteenFourThirteenSecondBit
import P196.Actual196NineThirteenNineIncoming
import P196.Actual196C2BOneJZeroCaseOneGrowingHistory

/-!
The SAME actual growing source retains its complete original port frame.
The new second-bit restriction is appended. The high first-bit case reuses
the accepted earlier-history theorem, without replacing any witness.
-/
namespace Actual196EighteenFourThirteenGrowingRefinement

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196EighteenFourThirteenSecondBit
open Actual196C2BOneJZeroCaseOneGrowingHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure EighteenFourThirteenRefinedFrame
    (t K v : Nat) (e : Nat → Nat) : Prop where
  actual : Canonical (orbit 196 t) e K
  bit : v<2
  previous : NineThirteenNineGrowingFrame K v (columnSum e K)
  width : 11≤K
  third : columnSum e K 2=5
  high_return : columnSum e K 1=13 →
    EighteenThirteenFiveGrowingEarlierHistory t K v e

private theorem growing_second_zero_width
    (K a v : Nat) (q : Nat → Nat)
    (hK : 6≤K) (ha : a<2) (hv : v<2) (hq : Admissible K q)
    (hp : wordPrefix q 6=[18,4+9*a,5,4,9,16+v]) : 11≤K := by
  have _ha_retained := ha
  have h0 : q 0=18 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : q 1=4+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : q 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 : q 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 : q 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 : q 5=16+v := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  by_cases hwide : 11≤K
  · exact hwide
  · have hcases : K=6 ∨ K=7 ∨ K=8 ∨ K=9 ∨ K=10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hr := hq.2.2.2.1 0 (by decide)
      simp only [Nat.reduceSub,h0,h5] at hr
      omega
    · have hr := hq.2.2.2.1 1 (by decide)
      simp only [Nat.reduceSub,h1,h5] at hr
      omega
    · have hr := hq.2.2.2.1 2 (by decide)
      simp only [Nat.reduceSub,h2,h5] at hr
      omega
    · have hr := hq.2.2.2.1 3 (by decide)
      simp only [Nat.reduceSub,h3,h5] at hr
      omega
    · have hr := hq.2.2.2.1 4 (by decide)
      simp only [Nat.reduceSub,h4,h5] at hr
      omega

theorem refine_eighteen_four_thirteen_growing_frame
    (t K v : Nat) (e : Nat → Nat)
    (hK : 6≤K) (hv : v<2) (he : Canonical (orbit 196 t) e K)
    (old : NineThirteenNineGrowingFrame K v (columnSum e K)) :
    EighteenFourThirteenRefinedFrame t K v e := by
  obtain ⟨a,b,_m,ha,hb,_hm,hprefix,_ports⟩ := old.ports
  have hp5 := congrArg (fun xs : List Nat => xs.take 5) hprefix
  change wordPrefix (columnSum e K) 5=[18,4+9*a,5+9*b,4,9] at hp5
  have hb0 := actual_eighteen_fourth_four_second_bit_zero t K a b e hK ha hb he hp5
  have hp6 : wordPrefix (columnSum e K) 6=[18,4+9*a,5,4,9,16+v] := by
    simpa only [hb0,Nat.mul_zero,Nat.add_zero] using hprefix
  have hwide := growing_second_zero_width K a v (columnSum e K)
    hK ha hv (canonical_admissible _ _ _ he) hp6
  refine ⟨he,hv,old,hwide,?_,?_⟩
  · exact congrArg (fun xs : List Nat => xs.getD 2 0) hp6
  · intro hfirst
    have h1 : columnSum e K 1=4+9*a :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hp6
    have ha1 : a=1 := by omega
    have hpHigh : wordPrefix (columnSum e K) 6=[18,13,5,4,9,16+v] := by
      simpa only [ha1,Nat.reduceMul,Nat.reduceAdd] using hp6
    exact actual_eighteen_thirteen_five_four_nine_high_sixth_history
      t K v e (by omega) hv he hpHigh

theorem eighteen_four_thirteen_refined_preserves
    (t K v : Nat) (e : Nat → Nat)
    (h : EighteenFourThirteenRefinedFrame t K v e) :
    NineThirteenNineGrowingFrame K v (columnSum e K) := h.previous

theorem eighteen_four_thirteen_refined_cases
    (t K v : Nat) (e : Nat → Nat)
    (h : EighteenFourThirteenRefinedFrame t K v e) :
    wordPrefix (columnSum e K) 6=[18,4,5,4,9,16+v] ∨
      EighteenThirteenFiveGrowingEarlierHistory t K v e := by
  obtain ⟨a,b,_m,ha,_hb,_hm,hprefix,_ports⟩ := h.previous.ports
  have h2 : columnSum e K 2=5+9*b :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have hb0 : b=0 := by have hthird := h.third; omega
  by_cases ha0 : a=0
  · left
    simpa only [ha0,hb0,Nat.mul_zero,Nat.add_zero] using hprefix
  · have ha1 : a=1 := by omega
    right
    apply h.high_return
    have h1 : columnSum e K 1=4+9*a :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
    simpa only [ha1,Nat.reduceMul,Nat.reduceAdd] using h1

#print axioms refine_eighteen_four_thirteen_growing_frame
#print axioms eighteen_four_thirteen_refined_preserves
#print axioms eighteen_four_thirteen_refined_cases

end Actual196EighteenFourThirteenGrowingRefinement
