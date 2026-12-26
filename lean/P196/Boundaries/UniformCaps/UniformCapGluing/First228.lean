import P196.Boundaries.UniformCaps.UniformCapGluing.Collar
import P196.Boundaries.Seam228.CycleLift.Assembly

namespace N76UniformCapGluing
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem table_shape_data : ∀ i : Fin 76,
    let f := tableFrame i.val
    f.lowIn ≤ 1 ∧ f.highIn ≤ 1 ∧ f.lowHead0.length = 1 ∧ f.lowHead1.length = 1 ∧
    f.highLeft1.length = f.highLeft0.length ∧ f.highRight1.length = f.highRight0.length ∧
    f.highLeft0.length + f.highRight0.length = 1 ∧
    f.targetLeft.length + f.targetRight.length = 1 := by
  decide +kernel

theorem table_shape (t : Nat) (ht : t < 76) : Shape (tableFrame t) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := table_shape_data ⟨t,ht⟩
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

/-- The physical seam assembled from two independently returning caps.
The modulo is 228, so the three original 76-phase laps remain independent. -/
def seam (P R : Nat → List Nat) (U : Nat → Nat) (n t : Nat) : List Nat :=
  P (t%228) ++ List.replicate (n+4) (U (t%228)) ++ R (t%228)

/-- Exact returning cap obligations, including phase 227 back to phase zero. -/
structure Caps228 (P R : Nat → List Nat) (U C D : Nat → Nat) : Prop where
  bound : ∀ t, t < 228 → U t ≤ 18
  reset : ∀ t, t < 228 → ∀ b, b ≤ 1 → (U t+b)/10 = C t
  digit : ∀ t, t < 228 → (U t+C t)%10 = D t
  next : ∀ t, t < 228 → U ((t+1)%228) = D t+D t
  left : ∀ t, t < 228 →
    Accept (leftFrame (tableFrame (t%76)) (C t) (D t) (U ((t+1)%228)))
      (P t++[U t,U t]) (P ((t+1)%228)++[U ((t+1)%228),U ((t+1)%228)])
  right : ∀ t, t < 228 →
    Accept (rightFrame (tableFrame (t%76)) (C t) (D t) (U ((t+1)%228)))
      ([U t,U t]++R t) ([U ((t+1)%228),U ((t+1)%228)]++R ((t+1)%228))

/-- A pair of accepted caps supplies the missing ORIGINAL 228-edge witness,
for every inserted uniform length.  No cap pair is asserted to exist. -/
theorem first228_of_caps (P R : Nat → List Nat) (U C D : Nat → Nat)
    (h : Caps228 P R U C D) (n : Nat) :
    N228Construction.First228 (seam P R U n) := by
  apply (literal_first228_iff_original _).mp
  intro t ht
  have hl := h.left t ht
  have hr := h.right t ht
  rw [h.next t ht] at hl hr
  have he := collar_accept (tableFrame (t%76)) (P t) (R t)
    (P ((t+1)%228)) (R ((t+1)%228)) (U t) (C t) (D t) n
    (table_shape _ (Nat.mod_lt _ (by decide))) (h.bound t ht) (h.reset t ht)
    (h.digit t ht) hl hr
  rw [← h.next t ht] at he
  simpa only [seam,Nat.mod_mod,Nat.mod_eq_of_lt ht] using he

/-- Reuse the published all-time ordinary decimal assembly after exact cap
construction.  This is conditional on the genuine returning cap pair. -/
theorem lychrel_of_caps (P R : Nat → List Nat) (U C D : Nat → Nat)
    (h : Caps228 P R U C D) (n a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < N76CycleLift.seed (seam P R U n) a k ∧
      Agent120.Neutral.Lychrel 10 (N76CycleLift.seed (seam P R U n) a k) := by
  exact N228Construction.lychrel_from_first228 _ (first228_of_caps P R U C D h n) a k ha hk

#print axioms table_shape
#print axioms first228_of_caps
#print axioms lychrel_of_caps
end N76UniformCapGluing
