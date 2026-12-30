import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.Interface

/-! Independent original 228-phase cap obligations for the spatial-four
bulk. All three laps remain independently indexed, including phase227 to0.
The all-time ordinary decimal conclusion reuses the existing assembly. -/
namespace PeriodicCapGluing.SpatialFour
open N228SpatialFourBulk N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem word_mod228 (t s : Nat) : word (t%228) s=word t s := by
  have h : (t%228)%76=t%76 := by omega
  simp only [word,cell,h]

/-- A finite seam with two complete nonconstant tiles between its free
left and right cap words. -/
def seam (P R : Nat → List Nat) (s t : Nat) : List Nat :=
  (P (t%228)++word (t%228) s)++(word (t%228) s++R (t%228))

def LeftCaps228 (P : Nat → List Nat) (s : Nat) : Prop :=
  ∀ t, t<228 →
    Accept (leftFrameAt t s) (P t++word t s)
      (P ((t+1)%228)++word (t+1) s)

def RightCaps228 (R : Nat → List Nat) (s : Nat) : Prop :=
  ∀ t, t<228 →
    Accept (rightFrameAt t s) (word t s++R t)
      (word (t+1) s++R ((t+1)%228))

def CutAligned (P : Nat → List Nat) : Prop :=
  ∀ t, t<228 → (P t).length=(P ((t+1)%228)).length

theorem cut_aligned_of_width (P : Nat → List Nat) (width : Nat)
    (h : ∀ t, t<228 → (P t).length=width) : CutAligned P := by
  intro t ht
  rw [h t ht,h ((t+1)%228) (Nat.mod_lt _ (by decide))]

/-- Independent complete returning caps supply the genuine original
First228 hypothesis. No accepted cap is assumed to exist without data. -/
theorem first228_of_caps (P R : Nat → List Nat) (s : Nat)
    (hL : LeftCaps228 P s) (hR : RightCaps228 R s) :
    N228Construction.First228 (seam P R s) := by
  apply (literal_first228_iff_original _).mp
  intro t ht
  have he := collar_accept t s (P t) (R t)
    (P ((t+1)%228)) (R ((t+1)%228)) (hL t ht) (hR t ht)
  simpa only [seam,Nat.mod_mod,Nat.mod_eq_of_lt ht,word_mod228] using he

/-- At an aligned left cut the two independently returning cap streams
are an exact factorization of the full original acceptance condition. -/
theorem first228_iff_caps (P R : Nat → List Nat) (s : Nat)
    (halign : CutAligned P) :
    N228Construction.First228 (seam P R s) ↔
      LeftCaps228 P s ∧ RightCaps228 R s := by
  constructor
  · intro h
    have hl := (literal_first228_iff_original _).mpr h
    have hs : ∀ t, t<228 →
        Accept (leftFrameAt t s) (P t++word t s)
          (P ((t+1)%228)++word (t+1) s) ∧
        Accept (rightFrameAt t s) (word t s++R t)
          (word (t+1) s++R ((t+1)%228)) := by
      intro t ht
      have he := hl t ht
      simp only [seam,Nat.mod_mod,Nat.mod_eq_of_lt ht,word_mod228] at he
      exact (collar_accept_iff t s (P t) (R t)
        (P ((t+1)%228)) (R ((t+1)%228)) (halign t ht)).mp he
    exact ⟨fun t ht => (hs t ht).1,fun t ht => (hs t ht).2⟩
  · rintro ⟨hL,hR⟩
    exact first228_of_caps P R s hL hR

/-- The published ordinary all-time theorem applies to the exact finite
seam obtained from a compatible spatial-four cap pair. -/
theorem lychrel_of_caps (P R : Nat → List Nat) (s : Nat)
    (hL : LeftCaps228 P s) (hR : RightCaps228 R s)
    (a k : Nat) (ha : 2≤a) (hk : 2≤k) :
    0 < N76CycleLift.seed (seam P R s) a k ∧
      Agent120.Neutral.Lychrel 10 (N76CycleLift.seed (seam P R s) a k) := by
  exact N228Construction.lychrel_from_first228 _ (first228_of_caps P R s hL hR)
    a k ha hk

#print axioms word_mod228
#print axioms cut_aligned_of_width
#print axioms first228_of_caps
#print axioms first228_iff_caps
#print axioms lychrel_of_caps
end PeriodicCapGluing.SpatialFour
