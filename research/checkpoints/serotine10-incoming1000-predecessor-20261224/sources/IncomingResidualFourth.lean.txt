import P196.Actual196NongrowthAdjacency.IncomingNineParity
import P196.Actual196NongrowthAdjacency.FullWordPath
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
The residual original prefix (10,8,18) before the SAME incoming1000
palindrome window forces the following original coefficient to be 0 or9.
The existing actual adjacent-profile theorem supplies the shared-state
constraint; no independent finite path is substituted for the original row.
Source-only continuation, pending strict compile/replay/imported audits.
-/
namespace P196.Actual196NongrowthAdjacency.IncomingResidualFourth
open DecimalDigits FoldedDecimal Lychrel196
open IncomingNineParity FullWordPath
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem compatible_seventeen_ge_eight (x : Nat)
    (hc : Compatible 17 x) (hx : 8 ≤ x) : x = 9 := by
  have ht : ∀ x : Fin 19, Compatible 17 x.val → 8 ≤ x.val → x.val = 9 := by
    decide
  exact ht ⟨x, hc.2.1⟩ hc hx

theorem incoming1000_residual_fourth (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hg : carry q L = 1)
    (h0 : carry (nextColumns q L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hsmall : ∀ i, i < L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9)
    (hq0 : q 0 = 10) (hq1 : q 1 = 8) (hq2 : q 2 = 18) :
    6 ≤ L ∧ nextColumns q L 3 = 9 ∧ (q 3 = 0 ∨ q 3 = 9) := by
  have hL5 : 5 ≤ L := DecimalPrefixObstruction.prefix_width_ge_five
    q L 10 8 18 ha ⟨hL,hq0,hq1,hq2⟩ (by decide) (by decide)
  have hap : Admissible (L+1) (nextColumns q L) := by
    have h := NormalizationBridge.admissible_next q L ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have hb4 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
  have hq3b := ha.2.2.1 3 (by omega)
  have he2 := next_eq_emission q L 2 ha hg (by decide) (by omega)
    (Or.inr (Or.inl hq1))
  change nextColumns q L 2 = emission (q 1) (q 2) (carry q (L-1-2)) at he2
  rw [show L-1-2 = L-3 by omega, hq1, hq2] at he2
  unfold emission at he2
  have hs2 : nextColumns q L 2 = 17 := by omega
  have hd2 := folded_delay_update q L 2 (by omega) ha.2.2.2.1
  rw [show L-1-2 = L-3 by omega] at hd2
  change extended q L (L-3) = (q 2 + carry q (L-3)) % 10 at hd2
  have he3 := folded_emission_overflow q L 3 (by omega) hg
  have hs3low : 8 ≤ nextColumns q L 3 := by omega
  have hcompat := two_nongrowth_profile_adjacent (nextColumns q L) (L+1)
    hap.2.2.1 hap.2.2.2.1 h0 h1 hsmall 2 (by omega)
  change Compatible (nextColumns q L 2) (nextColumns q L 3) at hcompat
  rw [hs2] at hcompat
  have hs3 : nextColumns q L 3 = 9 :=
    compatible_seventeen_ge_eight _ hcompat hs3low
  have hc2b := carry_bounded q L ha.2.2.1 2 (by omega)
  have hc3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    omega
  rw [hc3, hs3] at he3
  have ht3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  rw [show L-1-3 = L-4 by omega] at ht3
  have hq3 : q 3 = 0 ∨ q 3 = 9 := by
    have hf : ∀ a : Fin 19, ∀ b c : Fin 2,
        9 = (a.val + 1) % 10 + (18 + c.val) % 10 →
        c.val = (a.val + b.val) / 10 → a.val = 0 ∨ a.val = 9 := by
      decide
    exact hf ⟨q 3, Nat.lt_succ_of_le hq3b⟩
      ⟨carry q (L-4), Nat.lt_succ_of_le hb4⟩
      ⟨carry q (L-3), Nat.lt_succ_of_le hb3⟩
      (by simpa only [hd2, hq2] using he3) ht3
  have hL6 : 6 ≤ L := by
    by_cases heq : L = 5
    · have hs := ha.2.2.2.1 1 (by omega)
      have hpair : q 1 = q 3 := by simpa only [heq] using hs
      omega
    · omega
  exact ⟨hL6, hs3, hq3⟩

theorem canonical1000_residual_fourth (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 3 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq0 : columnSum d L 0 = 10) (hq1 : columnSum d L 1 = 8)
    (hq2 : columnSum d L 2 = 18) :
    6 ≤ L ∧ nextColumns (columnSum d L) L 3 = 9 ∧
      (columnSum d L 3 = 0 ∨ columnSum d L 3 = 9) := by
  have ha := NormalizationBridge.canonical_admissible n d L hcan
  have hap : Admissible (L+1) (nextColumns (columnSum d L) L) := by
    have h := NormalizationBridge.admissible_next (columnSum d L) L ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hp := (canonical_incoming1000_iff n d L hcan hg).mpr ⟨h0,h1,h2,hpal⟩
  have hsmall := (closed_path_sound (nextColumns (columnSum d L) L)
    (L+1) hap.2.2.2.1 hp).2.2
  exact incoming1000_residual_fourth (columnSum d L) L ha hL hg h0 h1 hsmall
    hq0 hq1 hq2

theorem actual1961000_residual_fourth (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 3 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hq0 : columnSum d L 0 = 10) (hq1 : columnSum d L 1 = 8)
    (hq2 : columnSum d L 2 = 18) :
    6 ≤ L ∧ nextColumns (columnSum d L) L 3 = 9 ∧
      (columnSum d L 3 = 0 ∨ columnSum d L 3 = 9) := by
  apply canonical1000_residual_fourth (orbit 196 t) d L hcan hL hg h0 h1 h2
    ?_ hq0 hq1 hq2
  simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal

#print axioms incoming1000_residual_fourth
#print axioms canonical1000_residual_fourth
#print axioms actual1961000_residual_fourth
end P196.Actual196NongrowthAdjacency.IncomingResidualFourth
