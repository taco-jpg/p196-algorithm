import P196.Actual196NongrowthAdjacency.NineRuns
import P196.Actual196NongrowthAdjacency.SmallFlankObstruction
import P196.Actual196NongrowthAdjacency.Profiles

/-!
Neutral spacers preserve the entire product state when adjacent to a low
coefficient. This permits reuse of the original three-column obstruction
with two independently arbitrary nonnegative spacer lengths.
-/
namespace P196.Actual196NongrowthAdjacency
open P196.Agent9.InverseFibers
set_option Elab.async false

/-- All nonstationary nine edges have both first-layer carry bits equal to
one. This statement consumes the previously checked exact nine relation. -/
theorem nine_edge_fixed_of_zero_side (p q : ProductState)
    (h9 : edgeB 9 p q = true)
    (hz : low (first p) = 0 ∨ high (first q) = 0) : p = q := by
  have htable : ∀ p q : ProductState,
      (p.val,q.val) ∈ [(3,3),(3,7),(5,5),(6,6),(9,9),
        (10,10),(11,3),(11,7),(13,13),(14,14)] →
      (low (first p) = 0 ∨ high (first q) = 0) → p = q := by
    decide
  exact htable p q ((nine_edge_description p q).mp h9) hz

/-- A run immediately following a low coefficient has identical actual
product states at both ends. The empty run is included. -/
theorem low_flank_nine_chain_stationary
    (x : Symbol) (p : ProductState) (v : Nat → ProductState) (n : Nat)
    (hx : x.val < 9) (hleft : edgeB x p (v 0) = true)
    (h9 : ∀ j, j < n → edgeB 9 (v j) (v (j + 1)) = true) :
    v 0 = v n := by
  by_cases hn : n = 0
  · subst n
    rfl
  · have hcarry : low (first (v 0)) = 0 := by
      simp only [edgeB, decide_eq_true_eq] at hleft
      have hbit : low (first p) ≤ 1 := by
        have hp := (first p).isLt
        unfold low
        omega
      have hzero : (x.val + low (first p)) / 10 = 0 := by omega
      exact hleft.1.symm.trans hzero
    exact nine_edge_fixed_of_zero_side (v 0) (v n)
      (nine_chain_contract v n (by omega) h9) (Or.inl hcarry)

/-- A run immediately preceding a low coefficient has identical actual
product states at both ends. The empty run is included. -/
theorem nine_chain_low_flank_stationary
    (z : Symbol) (s : ProductState) (v : Nat → ProductState) (n : Nat)
    (hz : z.val < 9) (hright : edgeB z (v n) s = true)
    (h9 : ∀ j, j < n → edgeB 9 (v j) (v (j + 1)) = true) :
    v 0 = v n := by
  by_cases hn : n = 0
  · subst n
    rfl
  · have hcarry : high (first (v n)) = 0 := by
      simp only [edgeB, decide_eq_true_eq] at hright
      have hbit : high (first s) ≤ 1 := by
        unfold high
        omega
      have hzero : (z.val + high (first s)) / 10 = 0 := by omega
      exact hright.2.1.symm.trans hzero
    exact nine_edge_fixed_of_zero_side (v 0) (v n)
      (nine_chain_contract v n (by omega) h9) (Or.inr hcarry)

/-- Neither spacer changes the flank interface, so the existing original
three-edge theorem applies without selecting replacement carry states. -/
theorem small_flanks_with_nine_spacers_impossible
    (x y z : Symbol) (p s : ProductState)
    (v w : Nat → ProductState) (a b : Nat)
    (hx : x.val < 9) (hz : z.val < 9)
    (hy : y.val = 4 ∨ y.val = 14)
    (hleft : edgeB x p (v 0) = true)
    (ha : ∀ j, j < a → edgeB 9 (v j) (v (j + 1)) = true)
    (hmiddle : edgeB y (v a) (w 0) = true)
    (hb : ∀ j, j < b → edgeB 9 (w j) (w (j + 1)) = true)
    (hright : edgeB z (w b) s = true) : False := by
  have hv := low_flank_nine_chain_stationary x p v a hx hleft ha
  have hw := nine_chain_low_flank_stationary z s w b hz hright hb
  exact small_flanks_four_or_fourteen_impossible x y z p (v a) (w 0) s
    hx hz hy (by simpa only [hv] using hleft) hmiddle
    (by simpa only [hw] using hright)

/-- Both maximal-nine-run flank tests accept this explicit longer word.
The shared-path theorem above nevertheless excludes it. -/
theorem zero_nine_fourteen_nine_zero_flanks_pass :
    NineFlanks 0 14 ∧ NineFlanks 14 0 := by decide

theorem zero_nine_fourteen_nine_zero_no_shared_path
    (p q r s t u : ProductState)
    (h0 : edgeB 0 p q = true) (h1 : edgeB 9 q r = true)
    (h2 : edgeB 14 r s = true) (h3 : edgeB 9 s t = true)
    (h4 : edgeB 0 t u = true) : False := by
  let v : Nat → ProductState := fun j => if j = 0 then q else r
  let w : Nat → ProductState := fun j => if j = 0 then s else t
  apply small_flanks_with_nine_spacers_impossible 0 14 0 p u v w 1 1
    (by decide) (by decide) (Or.inr rfl)
  · simpa [v] using h0
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    simpa [v] using h1
  · simpa [v, w] using h2
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    simpa [w] using h3
  · simpa [w] using h4

#print axioms nine_edge_fixed_of_zero_side
#print axioms low_flank_nine_chain_stationary
#print axioms nine_chain_low_flank_stationary
#print axioms small_flanks_with_nine_spacers_impossible
#print axioms zero_nine_fourteen_nine_zero_flanks_pass
#print axioms zero_nine_fourteen_nine_zero_no_shared_path

end P196.Actual196NongrowthAdjacency


/-!
The variable-spacer obstruction in the SAME original full profile. The two
spacer lengths are independent and may be zero; odd centre columns retain
their actual reflected carries. Ordinary196 consumes the original three
terminal-carry-zero hypotheses and the exact third-output palindrome.
-/
namespace P196.Actual196NongrowthAdjacency
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- Low original flanks cannot enclose four or fourteen with only neutral
nines between, at any two nonnegative spacer lengths. -/
theorem two_nongrowth_profile_neutral_small_flanks
    (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0) (hc1 : carry (nextColumns q L) L = 0)
    (hsmall : ∀ j, j < L → nextColumns (nextColumns q L) L j ≤ 9)
    (i a b : Nat) (hi : i + a + b + 2 < L)
    (ha : ∀ j, j < a → q (i + 1 + j) = 9)
    (hb : ∀ j, j < b → q (i + a + 2 + j) = 9)
    (hx : q i < 9) (hz : q (i + a + b + 2) < 9) :
    ¬ (q (i + a + 1) = 4 ∨ q (i + a + 1) = 14) := by
  intro hy
  let v : Nat → ProductState := fun j =>
    if hj : j ≤ L then profileState q L hq hc0 j hj else 0
  let c : Nat → Symbol := fun j => ⟨q j % 19, Nat.mod_lt _ (by decide)⟩
  have hv (j : Nat) (hj : j ≤ L) :
      v j = profileState q L hq hc0 j hj := by
    simp only [v, dif_pos hj]
  have hc (j : Nat) (hj : j < L) : (c j).val = q j := by
    exact Nat.mod_eq_of_lt (by have h := hq j hj; omega)
  have hstep (j : Nat) (hj : j < L) :
      edgeB (c j) (v j) (v (j + 1)) = true := by
    have he : c j = ⟨q j, by have h := hq j hj; omega⟩ := Fin.ext (hc j hj)
    rw [he, hv j (by omega), hv (j + 1) (by omega)]
    exact profile_edgeB q L hq hs hc0 hc1 j hj (hsmall j hj)
  let u : Nat → ProductState := fun j => v (i + 1 + j)
  let w : Nat → ProductState := fun j => v (i + a + 2 + j)
  have hleft : edgeB (c i) (v i) (u 0) = true := by
    simpa only [u, Nat.add_zero] using hstep i (by omega)
  have hmiddle : edgeB (c (i + a + 1)) (u a) (w 0) = true := by
    simpa only [u, w, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hstep (i + a + 1) (by omega)
  have hright : edgeB (c (i + a + b + 2)) (w b) (v (i + a + b + 3)) = true := by
    simpa only [w, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hstep (i + a + b + 2) hi
  have hua : ∀ j, j < a → edgeB 9 (u j) (u (j + 1)) = true := by
    intro j hj
    have hh := hstep (i + 1 + j) (by omega)
    have he : c (i + 1 + j) = 9 := by
      apply Fin.ext
      rw [hc (i + 1 + j) (by omega), ha j hj]
      rfl
    rw [he] at hh
    simpa only [u, Nat.add_assoc] using hh
  have hwb : ∀ j, j < b → edgeB 9 (w j) (w (j + 1)) = true := by
    intro j hj
    have hh := hstep (i + a + 2 + j) (by omega)
    have he : c (i + a + 2 + j) = 9 := by
      apply Fin.ext
      rw [hc (i + a + 2 + j) (by omega), hb j hj]
      rfl
    rw [he] at hh
    simpa only [w, Nat.add_assoc] using hh
  exact small_flanks_with_nine_spacers_impossible
    (c i) (c (i + a + 1)) (c (i + a + b + 2))
    (v i) (v (i + a + b + 3)) u w a b
    (by simpa only [hc i (by omega)] using hx)
    (by simpa only [hc (i + a + b + 2) hi] using hz)
    (by simpa only [hc (i + a + 1) (by omega)] using hy)
    hleft hua hmiddle hwb hright

theorem canonical_three_nongrowth_neutral_small_flanks
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (step (step (step n))))
    (i a b : Nat) (hi : i + a + b + 2 < L)
    (ha : ∀ j, j < a → columnSum d L (i + 1 + j) = 9)
    (hb : ∀ j, j < b → columnSum d L (i + a + 2 + j) = 9)
    (hx : columnSum d L i < 9) (hz : columnSum d L (i + a + b + 2) < 9) :
    ¬ (columnSum d L (i + a + 1) = 4 ∨ columnSum d L (i + a + 1) = 14) := by
  exact two_nongrowth_profile_neutral_small_flanks (columnSum d L) L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L) hc0 hc1
    (canonical_three_nongrowth_small n d L hcan hc0 hc1 hc2 hpal)
    i a b hi ha hb hx hz

theorem actual196_three_nongrowth_neutral_small_flanks
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 3)))
    (i a b : Nat) (hi : i + a + b + 2 < L)
    (ha : ∀ j, j < a → columnSum d L (i + 1 + j) = 9)
    (hb : ∀ j, j < b → columnSum d L (i + a + 2 + j) = 9)
    (hx : columnSum d L i < 9) (hz : columnSum d L (i + a + b + 2) < 9) :
    ¬ (columnSum d L (i + a + 1) = 4 ∨ columnSum d L (i + a + 1) = 14) := by
  apply canonical_three_nongrowth_neutral_small_flanks (orbit 196 t) d L hcan
    hc0 hc1 hc2 ?_ i a b hi ha hb hx hz
  simpa only [show t + 3 = ((t + 1) + 1) + 1 by omega, orbit] using hpal

theorem actual196_neutral_small_flanks_exclude_palindrome
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (i a b : Nat) (hi : i + a + b + 2 < L)
    (ha : ∀ j, j < a → columnSum d L (i + 1 + j) = 9)
    (hb : ∀ j, j < b → columnSum d L (i + a + 2 + j) = 9)
    (hx : columnSum d L i < 9) (hz : columnSum d L (i + a + b + 2) < 9)
    (hy : columnSum d L (i + a + 1) = 4 ∨ columnSum d L (i + a + 1) = 14) :
    ¬ Palindrome (orbit 196 (t + 3)) := by
  intro hp
  exact actual196_three_nongrowth_neutral_small_flanks t d L hcan hc0 hc1 hc2
    hp i a b hi ha hb hx hz hy

#print axioms two_nongrowth_profile_neutral_small_flanks
#print axioms canonical_three_nongrowth_neutral_small_flanks
#print axioms actual196_three_nongrowth_neutral_small_flanks
#print axioms actual196_neutral_small_flanks_exclude_palindrome

end P196.Actual196NongrowthAdjacency


/-! A second coherent obstruction: no original product path has labels
nine, twelve, nine. The proof reuses the exact accepted nine-edge support.
Only its64 possible middle twelve-edges require a new finite check. -/
namespace P196.Actual196NongrowthAdjacency
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem nine_twelve_nine_impossible (p q r s : ProductState)
    (hleft : edgeB 9 p q = true) (hmiddle : edgeB 12 q r = true)
    (hright : edgeB 9 r s = true) : False := by
  have htarget : ∀ p q : ProductState,
      (p.val,q.val) ∈ [(3,3),(3,7),(5,5),(6,6),(9,9),
        (10,10),(11,3),(11,7),(13,13),(14,14)] →
      q.val ∈ [3,5,6,7,9,10,13,14] := by decide
  have hsource : ∀ p q : ProductState,
      (p.val,q.val) ∈ [(3,3),(3,7),(5,5),(6,6),(9,9),
        (10,10),(11,3),(11,7),(13,13),(14,14)] →
      p.val ∈ [3,5,6,9,10,11,13,14] := by decide
  have hmid : ∀ q r : ProductState,
      q.val ∈ [3,5,6,7,9,10,13,14] →
      r.val ∈ [3,5,6,9,10,11,13,14] → edgeB 12 q r = false := by decide
  have hq := htarget p q ((nine_edge_description p q).mp hleft)
  have hr := hsource r s ((nine_edge_description r s).mp hright)
  have he := hmid q r hq hr
  rw [he] at hmiddle
  cases hmiddle

/-- The complete word4,9,12,9,4 passes both separate positive-nine-run
flank tables, but its middle three edges are impossible by the new theorem. -/
theorem four_nine_twelve_nine_four_flanks_pass :
    NineFlanks 4 12 ∧ NineFlanks 12 4 := by decide

theorem two_nongrowth_profile_no_nine_twelve_nine
    (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0) (hc1 : carry (nextColumns q L) L = 0)
    (hsmall : ∀ j, j < L → nextColumns (nextColumns q L) L j ≤ 9)
    (i : Nat) (hi : i + 2 < L) :
    ¬ (q i = 9 ∧ q (i + 1) = 12 ∧ q (i + 2) = 9) := by
  rintro ⟨hx, hy, hz⟩
  have h0 := profile_edgeB q L hq hs hc0 hc1 i (by omega) (hsmall i (by omega))
  have h1 := profile_edgeB q L hq hs hc0 hc1 (i + 1) (by omega)
    (hsmall (i + 1) (by omega))
  have h2 := profile_edgeB q L hq hs hc0 hc1 (i + 2) hi (hsmall (i + 2) hi)
  exact nine_twelve_nine_impossible
    (profileState q L hq hc0 i (by omega))
    (profileState q L hq hc0 (i + 1) (by omega))
    (profileState q L hq hc0 (i + 2) (by omega))
    (profileState q L hq hc0 (i + 3) (by omega))
    (by simpa only [hx] using h0)
    (by simpa only [hy, Nat.add_assoc] using h1)
    (by simpa only [hz, Nat.add_assoc] using h2)

theorem actual196_nine_twelve_nine_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (i : Nat) (hi : i + 2 < L)
    (hx : columnSum d L i = 9) (hy : columnSum d L (i + 1) = 12)
    (hz : columnSum d L (i + 2) = 9) :
    ¬ Palindrome (orbit 196 (t + 3)) := by
  intro hpal
  have hp : Palindrome (step (step (step (orbit 196 t)))) := by
    simpa only [show t + 3 = ((t + 1) + 1) + 1 by omega, orbit] using hpal
  exact two_nongrowth_profile_no_nine_twelve_nine (columnSum d L) L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L) hc0 hc1
    (canonical_three_nongrowth_small (orbit 196 t) d L hcan hc0 hc1 hc2 hp)
    i hi ⟨hx, hy, hz⟩

#print axioms nine_twelve_nine_impossible
#print axioms four_nine_twelve_nine_four_flanks_pass
#print axioms two_nongrowth_profile_no_nine_twelve_nine
#print axioms actual196_nine_twelve_nine_excludes_palindrome

end P196.Actual196NongrowthAdjacency
