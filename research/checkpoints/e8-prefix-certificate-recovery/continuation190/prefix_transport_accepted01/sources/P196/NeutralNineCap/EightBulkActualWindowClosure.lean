import P196.NeutralNineCap.EightBulkPrefixWindow
import P196.NeutralNineCap.EightBulkActualWindowPrefix

/-! Composition of the exact physical-window adapter and prefix-only
periodization. HeadRigid 7 remains an explicit premise. No whole-cap
return, endpoint-inlet equality, or Native625 incidence is asserted.
Pending native Lean 4.19.0 verification. -/
namespace NeutralNineCap.EightBulkActualWindowClosure

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPrefixWindow
open NeutralNineCap.EightBulkActualWindowPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

theorem closed_actual_prefix_window_heads (k : Nat) (R : Nat → List Nat)
    (hrigid : HeadRigid 7) (hk : 0<k)
    (hwidth : ∀ t, t≤304*k → 7≤(R t).length)
    (hbound : ∀ t, t≤304*k → bounded (R t))
    (hwindow : ∀ t, t<304*k →
      (frameWindow (rightFrameAt t) (word t++R t)).take 15 =
        ((rightFrameAt t).targetLeft++word (t+1)++R (t+1)).take 15)
    (hprefix : (R (304*k)).take 7=(R 0).take 7) :
    ∀ t, t<304*k → (R t).headD 0=(word t).headD 0 := by
  have hdata := finite_actual_window_prefix_trace (304*k) R
    hwidth hbound hwindow
  have hrow : ∀ t, t<304*k →
      ((R t).take 7).length=7 ∧ bounded ((R t).take 7) ∧
      exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn≤1 := by
    intro t ht
    have h := hdata.1 t (Nat.le_of_lt ht)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hh := closed_prefix_window_heads 7 k
    (fun t => (R t).take 7)
    (fun t => exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn)
    hrigid hk hrow hdata.2 hprefix
  intro t ht
  exact ((hdata.1 t (Nat.le_of_lt ht)).2.2.2).symm.trans (hh t ht)

theorem repeated_actual_prefix_window_heads (i j : Nat)
    (R : Nat → List Nat) (hrigid : HeadRigid 7) (hij : i<j)
    (hwidth : ∀ t, t≤304*j → 7≤(R t).length)
    (hbound : ∀ t, t≤304*j → bounded (R t))
    (hwindow : ∀ t, t<304*j →
      (frameWindow (rightFrameAt t) (word t++R t)).take 15 =
        ((rightFrameAt t).targetLeft++word (t+1)++R (t+1)).take 15)
    (hprefix : (R (304*j)).take 7=(R (304*i)).take 7) :
    ∀ t, t<304*(j-i) →
      (R (304*i+t)).headD 0=(word (304*i+t)).headD 0 := by
  have hdata := finite_actual_window_prefix_trace (304*j) R
    hwidth hbound hwindow
  have hrow : ∀ t, t<304*j →
      ((R t).take 7).length=7 ∧ bounded ((R t).take 7) ∧
      exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn≤1 := by
    intro t ht
    have h := hdata.1 t (Nat.le_of_lt ht)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hh := repeated_aligned_prefix_heads 7 i j
    (fun t => (R t).take 7)
    (fun t => exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn)
    hrigid hij hrow hdata.2 hprefix
  intro t ht
  have htime : 304*i+t≤304*j := by omega
  exact ((hdata.1 (304*i+t) htime).2.2.2).symm.trans (hh t ht)

#print axioms closed_actual_prefix_window_heads
#print axioms repeated_actual_prefix_window_heads

end NeutralNineCap.EightBulkActualWindowClosure
