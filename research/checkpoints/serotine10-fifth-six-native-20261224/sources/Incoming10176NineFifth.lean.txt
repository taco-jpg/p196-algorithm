import P196.Actual196NongrowthAdjacency.Incoming10176FourthCuts

/-!
Original incoming10176 with fourth coefficient9: necessary fifth restrictions.
The existing full-column adjacency and exact fourth carry cuts are reused.
Source-only until strict compilation, same-object replay and full audits.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming10176NineFifth

open Lychrel196 DecimalDigits FoldedDecimal
open Incoming10176Fourth Incoming10176FourthCuts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def NineFifthCases (q s : Nat → Nat) (L : Nat) : Prop :=
  (carry q (L-4) = 0 ∧ s 3 = 15 ∧
    q 4 ∈ [0,1,2,5,6,7] ∧ s 4 = q 4 + 9) ∨
  (carry q (L-4) = 1 ∧ s 3 = 16 ∧
    q 4 ∈ [9,10,11,14,15,16] ∧ s 4 = q 4 % 10)

private theorem fifth_choices : ∀ x : Fin 19, ∀ d e : Fin 2,
    d.val = (x.val + e.val) / 10 →
    Compatible (15 + d.val) (x.val % 10 + (9 + d.val) % 10) →
    (d.val = 0 ∧ x.val ∈ [0,1,2,5,6,7] ∧
      x.val % 10 + (9 + d.val) % 10 = x.val + 9) ∨
    (d.val = 1 ∧ x.val ∈ [9,10,11,14,15,16] ∧
      x.val % 10 + (9 + d.val) % 10 = x.val % 10) := by
  decide

/-- Both physical high-cut alternatives survive; q4=18 does not. -/
theorem incoming10176_nine_fifth (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : carry q L = 1)
    (h0 : carry (nextColumns q L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hsmall : ∀ i, i < L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9)
    (hq0 : q 0 = 10) (hq1 : q 1 = 17) (hq2 : q 2 = 6)
    (hq3 : q 3 = 9) (hs9 : nextColumns q L 1 = 9) :
    NineFifthCases q (nextColumns q L) L ∧ q 4 ≠ 18 := by
  let s := nextColumns q L
  change carry s (L+1) = 0 at h0
  change carry (nextColumns s (L+1)) (L+1) = 0 at h1
  change (∀ i, i < L+1 →
    nextColumns (nextColumns s (L+1)) (L+1) i ≤ 9) at hsmall
  change s 1 = 9 at hs9
  change NineFifthCases q s L ∧ q 4 ≠ 18
  have hf : FourthConsequence q s L :=
    incoming10176_fourth q L ha hL hg h0 h1 hsmall hq0 hq1 hq2 hs9
  have hcuts : FourthCuts q s L :=
    fourth_cuts_of_consequence q L ha hg hq0 hq1 hq2 hf
  have hL5 : 5 ≤ L := hf.1
  have hs : Admissible (L+1) s := by
    have h := NormalizationBridge.admissible_next q L ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hadj : Compatible (s 3) (s 4) :=
    two_nongrowth_profile_adjacent s (L+1) hs.2.2.1 hs.2.2.2.1
      h0 h1 hsmall 3 (by omega)
  have hlo4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    simpa only [hq3, hcuts.2.1] using (show (9 + 0) / 10 = 0 from rfl)
  let d := carry q (L-4)
  let e := carry q (L-1-4)
  have hdb : d < 2 := by
    have h := carry_bounded q L ha.2.2.1 (L-4) (by omega)
    change d ≤ 1 at h
    omega
  have heb : e < 2 := by
    have h := carry_bounded q L ha.2.2.1 (L-1-4) (by omega)
    change e ≤ 1 at h
    omega
  have hxb : q 4 < 19 := by
    have h := ha.2.2.1 4 (by omega)
    omega
  have hs3 : s 3 = 15 + d := by
    rcases hcuts.2.2.2.2 with h8 | h9 | h17 | h18
    · have hx := h8.1
      omega
    · rcases h9.2 with h15 | h16
      · have hd : d = 0 := by
          simpa only [d, show L-1-3 = L-4 by omega] using h15.2.2
        have hx := h15.1
        omega
      · have hd : d = 1 := by
          simpa only [d, show L-1-3 = L-4 by omega] using h16.2.2
        have hx := h16.1
        omega
    · have hx := h17.1
      omega
    · have hx := h18.1
      omega
  have hguard := (folded_carry_transition q L 4 (by omega) ha.2.2.2.1).2
  change d = (q 4 + e) / 10 at hguard
  have hdelay := folded_delay_update q L 3 (by omega) ha.2.2.2.1
  rw [show L-1-3 = L-4 by omega, hq3] at hdelay
  change extended q L (L-4) = (9+d) % 10 at hdelay
  have he4 : s 4 = q 4 % 10 + (9+d) % 10 := by
    have h := folded_emission_overflow q L 4 (by omega) hg
    rw [hlo4, hdelay] at h
    simpa only [Nat.add_zero] using h
  have hcases := fifth_choices ⟨q 4,hxb⟩ ⟨d,hdb⟩ ⟨e,heb⟩ hguard
    (by rw [← hs3, ← he4]; exact hadj)
  have hfifth : NineFifthCases q s L := by
    rcases hcases with ⟨hd,hx,hv⟩ | ⟨hd,hx,hv⟩
    · change d = 0 at hd
      exact Or.inl ⟨hd, by simpa only [hd, Nat.add_zero] using hs3,
        hx, by rw [he4]; exact hv⟩
    · change d = 1 at hd
      exact Or.inr ⟨hd, by simpa only [hd] using hs3,
        hx, by rw [he4]; exact hv⟩
  refine ⟨hfifth, ?_⟩
  intro heighteen
  rcases hfifth with hlow | hhigh
  · have hx := hlow.2.2.1
    rw [heighteen] at hx
    exact (by decide : ¬ (18 ∈ ([0,1,2,5,6,7] : List Nat))) hx
  · have hx := hhigh.2.2.1
    rw [heighteen] at hx
    exact (by decide : ¬ (18 ∈ ([9,10,11,14,15,16] : List Nat))) hx

/-- The same canonical1000 clock supplies the complete small row. -/
theorem canonical_incoming10176_nine_fifth
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 3 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq0 : columnSum d L 0 = 10)
    (hq1 : columnSum d L 1 = 17)
    (hq2 : columnSum d L 2 = 6)
    (hq3 : columnSum d L 3 = 9)
    (hs9 : nextColumns (columnSum d L) L 1 = 9) :
    NineFifthCases (columnSum d L) (nextColumns (columnSum d L) L) L ∧
      columnSum d L 4 ≠ 18 := by
  have hc : Canonical (step n) (extended (columnSum d L) L) (L+1) :=
    canonical_next_overflow n d L hcan hg
  have hqnext : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L+1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hsmall := canonical_three_nongrowth_small (step n)
    (extended (columnSum d L) L) (L+1) hc
    (by simpa only [hqnext] using h0)
    (by simpa only [hqnext] using h1)
    (by simpa only [hqnext] using h2) hpal
  exact incoming10176_nine_fifth (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL hg h0 h1
    (by simpa only [hqnext] using hsmall) hq0 hq1 hq2 hq3 hs9

/-- Literal original196 times t through t+4, on the supplied row at t. -/
theorem actual196_incoming10176_nine_fifth
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 3 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hq0 : columnSum d L 0 = 10)
    (hq1 : columnSum d L 1 = 17)
    (hq2 : columnSum d L 2 = 6)
    (hq3 : columnSum d L 3 = 9)
    (hs9 : nextColumns (columnSum d L) L 1 = 9) :
    NineFifthCases (columnSum d L) (nextColumns (columnSum d L) L) L ∧
      columnSum d L 4 ≠ 18 := by
  apply canonical_incoming10176_nine_fifth (orbit 196 t) d L hcan hL
    hg h0 h1 h2 ?_ hq0 hq1 hq2 hq3 hs9
  simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal

#print axioms incoming10176_nine_fifth
#print axioms canonical_incoming10176_nine_fifth
#print axioms actual196_incoming10176_nine_fifth

end P196.Actual196NongrowthAdjacency.Incoming10176NineFifth
