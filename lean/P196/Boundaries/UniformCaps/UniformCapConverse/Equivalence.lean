import P196.Boundaries.UniformCaps.UniformCapConverse.Core
import P196.Boundaries.UniformCaps.UniformCapGluing.First228

/-! Exact reduction for periodically accepted original seams with an
aligned uniform interior. Its length is not an independent search parameter. -/
namespace N76UniformCapConverse
open N76UniformCapGluing N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def CutAligned (P : Nat → List Nat) : Prop :=
  ∀ t, t<228 → (P t).length=(P ((t+1)%228)).length

theorem cut_aligned_of_width (P : Nat → List Nat) (width : Nat)
    (h : ∀ t, t<228 → (P t).length=width) : CutAligned P := by
  intro t ht
  rw [h t ht,h ((t+1)%228) (Nat.mod_lt _ (by decide))]

/-- All original transitions recover the two synthetic caps, including the
physical phase-227-to-phase-0 seam. No cap existence is assumed or concluded
without an accepted original seam. -/
theorem first228_splits_caps (P R : Nat → List Nat) (U C D : Nat → Nat) (n : Nat)
    (halign : CutAligned P)
    (hbound : ∀ t, t<228 → U t ≤ 18)
    (hreset : ∀ t, t<228 → ∀ b, b≤1 → (U t+b)/10=C t)
    (hdigit : ∀ t, t<228 → (U t+C t)%10=D t)
    (hnext : ∀ t, t<228 → U ((t+1)%228)=D t+D t)
    (hE : N228Construction.First228 (seam P R U n)) : Caps228 P R U C D := by
  have hl := (literal_first228_iff_original _).mpr hE
  have hs : ∀ t, t<228 →
      Accept (leftFrame (tableFrame (t%76)) (C t) (D t) (U ((t+1)%228)))
        (P t++[U t,U t])
        (P ((t+1)%228)++[U ((t+1)%228),U ((t+1)%228)]) ∧
      Accept (rightFrame (tableFrame (t%76)) (C t) (D t) (U ((t+1)%228)))
        ([U t,U t]++R t)
        ([U ((t+1)%228),U ((t+1)%228)]++R ((t+1)%228)) := by
    intro t ht
    have he := hl t ht
    simp only [seam,Nat.mod_mod,Nat.mod_eq_of_lt ht] at he
    rw [hnext t ht] at he ⊢
    exact collar_split (tableFrame (t%76)) (P t) (R t)
      (P ((t+1)%228)) (R ((t+1)%228)) (U t) (C t) (D t) n
      (table_shape _ (Nat.mod_lt _ (by decide))) (hbound t ht)
      (hreset t ht) (hdigit t ht) (halign t ht) he
  exact ⟨hbound,hreset,hdigit,hnext,fun t ht => (hs t ht).1,fun t ht => (hs t ht).2⟩

/-- Necessary and sufficient exact cap obligations for an aligned original
seam with a prescribed scalar reset trajectory. -/
theorem first228_iff_caps (P R : Nat → List Nat) (U C D : Nat → Nat) (n : Nat)
    (halign : CutAligned P)
    (hbound : ∀ t, t<228 → U t ≤ 18)
    (hreset : ∀ t, t<228 → ∀ b, b≤1 → (U t+b)/10=C t)
    (hdigit : ∀ t, t<228 → (U t+C t)%10=D t)
    (hnext : ∀ t, t<228 → U ((t+1)%228)=D t+D t) :
    N228Construction.First228 (seam P R U n) ↔ Caps228 P R U C D := by
  constructor
  · exact first228_splits_caps P R U C D n halign hbound hreset hdigit hnext
  · intro h
    exact first228_of_caps P R U C D h n

/-- Every uniform interior length at least four has exactly the same
original 228-edge acceptance condition for these fixed boundary streams. -/
theorem interior_length_iff (P R : Nat → List Nat) (U C D : Nat → Nat) (n m : Nat)
    (halign : CutAligned P)
    (hbound : ∀ t, t<228 → U t ≤ 18)
    (hreset : ∀ t, t<228 → ∀ b, b≤1 → (U t+b)/10=C t)
    (hdigit : ∀ t, t<228 → (U t+C t)%10=D t)
    (hnext : ∀ t, t<228 → U ((t+1)%228)=D t+D t) :
    N228Construction.First228 (seam P R U n) ↔
      N228Construction.First228 (seam P R U m) := by
  rw [first228_iff_caps P R U C D n halign hbound hreset hdigit hnext,
    first228_iff_caps P R U C D m halign hbound hreset hdigit hnext]

#print axioms cut_aligned_of_width
#print axioms first228_splits_caps
#print axioms first228_iff_caps
#print axioms interior_length_iff
end N76UniformCapConverse
