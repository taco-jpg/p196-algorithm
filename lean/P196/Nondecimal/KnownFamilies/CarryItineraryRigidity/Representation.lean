import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base

/-! REPORT_213 sections 6 and 7: exact transplanted columns and the obstruction
to representing unbounded neutral material by bounded fixed blocks together
with nonneutral constant runs. These do not exclude redesigned templates. -/

namespace Paper213

open Agent120.Neutral

/-- The first prescribed base-11 transplant already forces its original base. -/
theorem transplant11_forces_base (b : Nat)
    (h : norm b [8+7] 0 = ([4],1)) : b = 11 := by
  have hm : 15 % b = 4 := by
    simpa [norm] using congrArg (fun r : List Nat × Nat => r.1.headD 0) h
  have hd : 15 / b = 1 := by simpa [norm] using congrArg Prod.snd h
  have he := Nat.mod_add_div 15 b
  rw [hm,hd] at he
  omega

theorem transplant11_column_iff (b : Nat) :
    norm b [8+7] 0 = ([4],1) ↔ b = 11 := by
  constructor
  · exact transplant11_forces_base b
  · intro h; subst b; decide

/-- Preserve 0,...,9 and substitute A=b-7,...,G=b-1 as in the paper. -/
theorem transplant17_forces_base (b : Nat) (hb : 10 ≤ b)
    (h : norm b [(b-6)+(b-7)] 0 = ([4],1)) : b = 17 := by
  have hm : ((b-6)+(b-7)) % b = 4 := by
    simpa [norm] using congrArg (fun r : List Nat × Nat => r.1.headD 0) h
  have hd : ((b-6)+(b-7)) / b = 1 := by
    simpa [norm] using congrArg Prod.snd h
  have he := Nat.mod_add_div ((b-6)+(b-7)) b
  rw [hm,hd] at he
  omega

theorem transplant17_column_iff (b : Nat) (hb : 10 ≤ b) :
    norm b [(b-6)+(b-7)] 0 = ([4],1) ↔ b = 17 := by
  constructor
  · exact transplant17_forces_base b hb
  · intro h; subst b; decide

theorem decimal_transplant_columns :
    norm 10 [8+7] 0 = ([5],1) ∧
    norm 10 [(10-6)+(10-7)] 0 = ([7],0) := by decide

/-- A representation may interleave arbitrarily many fixed blocks and runs. -/
inductive Piece where
  | fixed (w : List Nat)
  | run (symbol length : Nat)
  deriving DecidableEq

def Piece.word : Piece → List Nat
  | .fixed w => w
  | .run s n => List.replicate n s

def Piece.fixedSize : Piece → Nat
  | .fixed w => w.length
  | .run _ _ => 0

def Piece.nonNeutral (neutral : Nat) : Piece → Prop
  | .fixed _ => True
  | .run s _ => s ≠ neutral

def expand : List Piece → List Nat
  | [] => []
  | p :: ps => p.word ++ expand ps

def fixedBudget : List Piece → Nat
  | [] => 0
  | p :: ps => p.fixedSize + fixedBudget ps

theorem neutral_count_le_fixedBudget (neutral : Nat) (ps : List Piece)
    (h : ∀ p ∈ ps, p.nonNeutral neutral) :
    (expand ps).count neutral ≤ fixedBudget ps := by
  induction ps with
  | nil => simp [expand, fixedBudget]
  | cons p ps ih =>
      have hp := h p (by simp)
      have hs : ∀ q ∈ ps, q.nonNeutral neutral := by
        intro q hq
        exact h q (by simp [hq])
      have hi := ih hs
      cases p with
      | fixed w =>
          have hw : w.count neutral ≤ w.length := List.count_le_length
          simp only [expand, fixedBudget, Piece.word, Piece.fixedSize, List.count_append]
          omega
      | run s n =>
          have hn : s ≠ neutral := hp
          have hz : (List.replicate n s).count neutral = 0 := by
            simp [List.count_replicate, hn]
          simpa [expand, fixedBudget, Piece.word, Piece.fixedSize, hz] using hi

/-- Every neutral coefficient must be paid for by one fixed-block position. -/
theorem bounded_representation_requires_budget (neutral n K : Nat) (w : List Nat)
    (ps : List Piece) (hn : 2*n ≤ w.count neutral)
    (hr : w = expand ps) (hc : ∀ p ∈ ps, p.nonNeutral neutral)
    (hK : fixedBudget ps ≤ K) : 2*n ≤ K := by
  have h := neutral_count_le_fixedBudget neutral ps hc
  rw [←hr] at h
  omega

/-- The paper's unbounded-family conclusion, with representations allowed to
vary at every parameter and with no fixed bound on the number of runs. -/
theorem no_bounded_representation_family (neutral K : Nat)
    (words : Nat → List Nat) (hn : ∀ n, 2*n ≤ (words n).count neutral) :
    ¬ ∀ n, ∃ ps : List Piece, words n = expand ps ∧
      (∀ p ∈ ps, p.nonNeutral neutral) ∧ fixedBudget ps ≤ K := by
  intro h
  obtain ⟨ps, hr, hc, hK⟩ := h (K+1)
  have hx := bounded_representation_requires_budget neutral (K+1) K
    (words (K+1)) ps (hn (K+1)) hr hc hK
  omega

/-- Concrete occurrence count for the two neutral bands in the paper. -/
theorem two_neutral_bands_count (neutral n : Nat) (B C D : List Nat) :
    2*n ≤ (B ++ List.replicate n neutral ++ C ++ List.replicate n neutral ++ D).count neutral := by
  simp only [List.count_append, List.count_replicate_self]
  omega

theorem no_bounded_two_neutral_bands (neutral K : Nat) (B C D : Nat → List Nat) :
    ¬ ∀ n, ∃ ps : List Piece,
      B n ++ List.replicate n neutral ++ C n ++ List.replicate n neutral ++ D n = expand ps ∧
      (∀ p ∈ ps, p.nonNeutral neutral) ∧ fixedBudget ps ≤ K := by
  apply no_bounded_representation_family neutral K
  intro n
  exact two_neutral_bands_count neutral n (B n) (C n) (D n)

/-- Both bulk symbols of the decimal saturated checker exclude the neutral 9. -/
theorem complementary_decimal_symbols_nonneutral (c : Nat) (hc : c ≤ 18)
    (hne : c ≠ 9) : c ≠ 9 ∧ 18-c ≠ 9 := by omega

end Paper213
