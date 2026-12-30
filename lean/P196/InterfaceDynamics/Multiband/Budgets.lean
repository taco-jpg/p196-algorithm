import P196.InterfaceDynamics.Multiband.WordBridge

/-! Exact arithmetic budgets for actual ordinary multiband returns. Charges,
width gains, outer return and the optional three-column return are derived
from the literal configuration data. -/

namespace PaperMultiBand

open Agent109 DecimalDigits FoldedDecimal OverflowCarryNormalization
open PaperSuffixBudgets

theorem wrap_prefix_equal (B C C' : Word) (s n n' i : Nat)
    (hi : i < B.length + n) (hi' : i < B.length + n') :
    column (wrap B s n C) i = column (wrap B s n' C') i := by
  unfold column wrap
  simp only [List.append_assoc,List.getElem?_append]
  by_cases hb : i < B.length
  · simp [hb]
  · have h1 : i-B.length < n := by omega
    have h2 : i-B.length < n' := by omega
    simp [hb,h1,h2]

theorem closed_outer (S T : Config) (gs : List Int) (h : ClosedReturn S T gs) :
    column T.word 0 = column S.word 0 := by
  cases h.2 with
  | cons l l' g ls ls' gs hb hs hg hi =>
    change column (wrap T.first.block T.first.symbol (T.first.extra+2)
      (source T.rest T.center)) 0 = _
    rw [hb,hs]
    exact wrap_prefix_equal _ _ _ _ _ _ _ (by omega) (by omega)

theorem closed_prefix (S T : Config) (gs : List Int) (h : ClosedReturn S T gs)
    (hp : ∀ g ∈ gs, 0 ≤ g) (i : Nat)
    (hi : i < S.first.block.length + S.first.extra + 2) :
    column T.word i = column S.word i := by
  cases h.2 with
  | cons l l' g ls ls' gs hb hs hg hr =>
    have hpos := hp g (by simp)
    change column (wrap T.first.block T.first.symbol (T.first.extra+2)
      (source T.rest T.center)) i = _
    rw [hb,hs]
    exact wrap_prefix_equal _ _ _ _ _ _ _ (by omega) (by omega)

theorem Config.word_positive (S : Config) : 0 < S.word.length := by
  simp only [Config.word,source,wrap_length]
  omega

theorem Path.period_bound {S : Nat → Config} {m : Nat} (h : Path S m)
    (n : Nat) (hn : pairWord n = (S 0).word) (hm : m % 6 = 0)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs) (hp : ∀ g ∈ gs, 0 < g) :
    4 * optimalTotal (bandModuli (S 0).labels) ≤ m := by
  have hf := h.folded m (Nat.le_refl m)
  have hc := h.positive_charge_feasible hm gs hr hp
  have he := toNat_sum gs (fun g hg => by have := hp g hg; omega)
  have hw := closed_width (S 0) (S m) gs hr
  have hw' : (iterPairs (column (S 0).word) (S 0).word.length m).1 =
      (S 0).word.length + 2 * (gs.map Int.toNat).sum := by
    rw [hf.1]
    omega
  have ho : (iterPairs (column (S 0).word) (S 0).word.length m).2 0 =
      column (S 0).word 0 :=
    (hf.2 0 (Config.word_positive (S m))).trans (closed_outer _ _ gs hr)
  exact actual_band_period_bound _ _ _ (h.initial_admissible n hn) ho _ _ hw'
    (signed_to_natural _ _ hc)

theorem Path.prefix_period_bound {S : Nat → Config} {m : Nat} (h : Path S m)
    (n : Nat) (hn : pairWord n = (S 0).word) (hm : m % 6 = 0)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs) (hp : ∀ g ∈ gs, 0 < g)
    (hprefix : 3 ≤ (S 0).first.block.length + (S 0).first.extra + 2)
    (hthree : optimalTotal (bandModuli (S 0).labels) % 3 = 0)
    (hodd : optimalTotal (bandModuli (S 0).labels) % 2 = 1) :
    4 * optimalTotal (bandModuli (S 0).labels) + 6 ≤ m := by
  have hf := h.folded m (Nat.le_refl m)
  have hc := h.positive_charge_feasible hm gs hr hp
  have he := toNat_sum gs (fun g hg => by have := hp g hg; omega)
  have hw := closed_width (S 0) (S m) gs hr
  have hL : 3 ≤ (S 0).word.length := by
    simp only [Config.word,source,wrap_length]
    omega
  have hw' : (iterPairs (column (S 0).word) (S 0).word.length m).1 =
      (S 0).word.length + 2 * (gs.map Int.toNat).sum := by
    rw [hf.1]
    omega
  have hLm : 3 ≤ (S m).word.length := by omega
  have hq (i : Nat) (hi : i < 3) :
      (iterPairs (column (S 0).word) (S 0).word.length m).2 i = column (S 0).word i :=
    (hf.2 i (by omega)).trans
      (closed_prefix _ _ gs hr (fun g hg => by have := hp g hg; omega) i (by omega))
  have hret : P196.Agent4.WholeWord.prefix3
      (iterPairs (column (S 0).word) (S 0).word.length m).2 =
      P196.Agent4.WholeWord.prefix3 (column (S 0).word) := by
    unfold P196.Agent4.WholeWord.prefix3
    rw [hq 0 (by omega),hq 1 (by omega),hq 2 (by omega)]
  exact actual_prefix_period_bound _ _ _ (h.initial_admissible n hn) hL hret _ _ hw'
    (signed_to_natural _ _ hc) hthree hodd hm

theorem Path.arithmetic_minimum {S : Nat → Config} {m : Nat} (h : Path S m)
    (hm : m % 6 = 0) (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hp : ∀ g ∈ gs, 0 < g) :
    (optimalTotal (bandModuli (S 0).labels) : Int) ≤ gs.sum :=
  signed_minimum _ _ (h.positive_charge_feasible hm gs hr hp)

theorem Path.every_suffix_bound {S : Nat → Config} {m : Nat} (h : Path S m)
    (hm : m % 6 = 0) (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hp : ∀ g ∈ gs, 0 < g) (j : Nat) :
    optimalTotal ((bandModuli (S 0).labels).drop j) ≤ ((gs.map Int.toNat).drop j).sum :=
  (band_suffix_minima _ _ (signed_to_natural _ _ (h.positive_charge_feasible hm gs hr hp)) j).2

end PaperMultiBand

#print axioms PaperMultiBand.closed_outer
#print axioms PaperMultiBand.closed_prefix
#print axioms PaperMultiBand.Path.period_bound
#print axioms PaperMultiBand.Path.prefix_period_bound
#print axioms PaperMultiBand.Path.arithmetic_minimum
#print axioms PaperMultiBand.Path.every_suffix_bound
