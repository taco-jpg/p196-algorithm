import P196.InterfaceDynamics.Multiband.Returns
import P196.Foundations.PeriodicQuotient.PhaseDynamics.ZeroPeriodDecimalCompatibility
import P196.RunLengthDynamics.SuffixBudgets.Uniform

/-! Exact compatibility with the original indexed ordinary normalization.
The initial admissibility and complete subsequent widths/columns are retained. -/

namespace PaperMultiBand

open Agent109 DecimalDigits FoldedDecimal OverflowCarryNormalization

def column (W : Word) (i : Nat) : Nat := (W[i]?).getD 0

theorem next_width_congr (q r : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → q i = r i) : nextWidth q L = nextWidth r L := by
  simp only [nextWidth,carry_congr_upto q r L h L (Nat.le_refl L)]

theorem next_columns_congr (q r : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → q i = r i) (i : Nat) (hi : i < nextWidth q L) :
    nextColumns q L i = nextColumns r L i := by
  have hc := carry_congr_upto q r L h L (Nat.le_refl L)
  unfold nextColumns
  rw [hc]
  by_cases hz : carry r L = 0
  · have hL : i < L := by simpa only [nextWidth,hc,hz,if_pos rfl] using hi
    simp only [hz,if_pos rfl,ite_true,columnSum,reflected,
      output_congr_upto q r L h i hL,
      output_congr_upto q r L h (L-1-i) (by omega)]
  · simp only [hz,if_false,columnSum,reflected,extended_congr_upto q r L h]

theorem word_next_width (W : Word) :
    (stepWord W).length = nextWidth (column W) W.length := by
  simpa only [Compat.stepWord_eq] using Agent1.Periodic.stepWord_length_nextWidth W

theorem word_next_column (W : Word) (i : Nat) (hi : i < (stepWord W).length) :
    column (stepWord W) i = nextColumns (column W) W.length i := by
  simpa only [Compat.stepWord_eq] using Agent1.Periodic.stepWord_getD_nextColumns W i
    (by simpa only [Compat.stepWord_eq] using hi)

theorem Path.folded {S : Nat → Config} {m : Nat} (h : Path S m)
    (t : Nat) (ht : t ≤ m) :
    (iterPairs (column (S 0).word) (S 0).word.length t).1 = (S t).word.length ∧
      ∀ i, i < (S t).word.length →
        (iterPairs (column (S 0).word) (S 0).word.length t).2 i = column (S t).word i := by
  induction t with
  | zero => exact ⟨rfl,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨hlen,hcol⟩ := ih (by omega)
    have hs := Config.step_word _ _ (h.valid t (by omega)) (h.steps t (by omega))
    have hw := word_next_width (S t).word
    rw [hs] at hw
    simp only [iterPairs,hlen]
    refine ⟨(next_width_congr _ _ _ hcol).trans hw.symm,?_⟩
    intro i hi
    have he := next_columns_congr _ _ _ hcol i (by
      rw [next_width_congr _ _ _ hcol,← hw]
      exact hi)
    rw [he]
    rw [← hs]
    exact (word_next_column (S t).word i (by rwa [hs])).symm

theorem pairWord_admissible (n : Nat) (hL : 0 < (pairWord n).length) :
    Admissible (pairWord n).length (column (pairWord n)) := by
  have hsym : (pairWord n).reverse = pairWord n := by
    unfold pairWord pair
    rw [zipAdd_reverse _ _ (by simp),List.reverse_reverse,zipAdd_comm]
  have hlen : (pairWord n).length = (digits n).length := by
    rw [pairWord,pair,zipAdd_length _ _ (by simp)]
  refine ⟨hL,?_,?_,?_,?_⟩
  · have he : (pairWord n).head? = some ((pairWord n)[0]) := by
      simp [List.head?_eq_getElem?,List.getElem?_eq_getElem hL]
    have hl := congrArg List.getLast? hsym
    rw [List.getLast?_reverse,he] at hl
    have hp := lastPos_pairWord n _ hl.symm
    simpa only [column,List.getElem?_eq_getElem hL,Option.getD_some] using hp
  · intro i hi
    simp only [column,List.getElem?_eq_getElem hi,Option.getD_some]
    exact bounded_pair_digits n _ (List.getElem_mem hi)
  · intro i hi
    have he := congrArg (fun W : Word => (W[i]?).getD 0) hsym
    dsimp only at he
    rw [List.getElem?_reverse hi] at he
    exact he.symm
  · intro i hi hc
    have hd : i < (digits n).length := by omega
    have hp := Agent1.Periodic.pair_getD_columnSum (digits n) i hd
    simp only [Compat.pair_eq] at hp
    change column (pair (digits n)) i % 2 = 0
    unfold column
    rw [hp]
    have hc' : (digits n).length-1-i=i := by omega
    simp only [columnSum,reflected,hc']
    omega

theorem Path.initial_admissible {S : Nat → Config} {m : Nat} (_h : Path S m)
    (n : Nat) (hn : pairWord n = (S 0).word) :
    Admissible (S 0).word.length (column (S 0).word) := by
  have hl : 0 < (S 0).word.length := by
    simp only [Config.word,source,wrap_length]
    omega
  have hp := pairWord_admissible n (by rw [hn]; exact hl)
  simpa only [hn] using hp

end PaperMultiBand

#print axioms PaperMultiBand.Path.folded
#print axioms PaperMultiBand.pairWord_admissible
#print axioms PaperMultiBand.Path.initial_admissible
