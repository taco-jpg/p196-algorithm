import P196.Direct196Overflow.AZeroEvenMiddle
import P196.Direct196Overflow.AZeroEarlierMiddle
import P196.Direct196Overflow.AZeroRunActual
import P196.Direct196Overflow.EvenPrefixWidth

/-!
The follower-zero boundary L=2m+13 is excluded on the SAME actual
H→G→F→E→D history. The local middle alternatives use the physical
central carries; the remaining all-even F is excluded by the existing
positive-time parity-to-palindrome theorem.
-/
namespace Direct196Overflow.AZeroEvenFirstHit
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

/-- Four complete adjacent transitions force the terminal F triple to
14,14,0. Neither the opposite carry nor an earlier row is chosen freely. -/
theorem same_boundary_tail_even (h g f e d : Nat → Nat) (k : Nat)
    (hk : 4 ≤ k)
    (hah : Admissible (2 * k - 1) h)
    (hag : Admissible (2 * k) g)
    (haf : Admissible (2 * k) f)
    (hae : Admissible (2 * k + 1) e)
    (hch : DecimalDigits.carry h (2 * k - 1) = 1)
    (hcg : DecimalDigits.carry g (2 * k) = 0)
    (hcf : DecimalDigits.carry f (2 * k) = 1)
    (hce : DecimalDigits.carry e (2 * k + 1) = 0)
    (hhg : ∀ i, i < 2 * k → nextColumns h (2 * k - 1) i = g i)
    (hgf : ∀ i, i < 2 * k → nextColumns g (2 * k) i = f i)
    (hfe : ∀ i, i < 2 * k + 1 → nextColumns f (2 * k) i = e i)
    (hed : ∀ i, i < 2 * k + 1 → nextColumns e (2 * k + 1) i = d i)
    (hbinary : ∀ i, i < 2 * k + 1 → d i = 0 ∨ d i = 11)
    (hgz : g (k - 4) = 0) (hfz : f (k - 4) = 0)
    (hA : f (k - 3) = 5 ∨ f (k - 3) = 14)
    (hB : f (k - 2) = 5 ∨ f (k - 2) = 14)
    (hhnine : h (k - 4) = 9)
    (hhcarry : DecimalDigits.carry h (k - 3) = 1) :
    f (k - 3) = 14 ∧ f (k - 2) = 14 ∧ f (k - 1) = 0 := by
  have hx := AZeroEvenMiddle.binary_middle_source_cases f e d k
    (by omega) haf hae hcf hce hfe hed hbinary hA hB
  rcases AZeroEvenMiddle.previous_middle_source_cases g f k hk
      hag hcg hgf hgz hfz hA hB hx with hbad | hgood
  · have hout : nextColumns h (2 * k - 1) (k - 3) = 2 :=
      (hhg (k - 3) (by omega)).trans hbad.1
    have hprev : h ((k - 3) - 1) = 9 := by
      simpa only [show k - 3 - 1 = k - 4 by omega] using hhnine
    have hb := (AZeroEarlierMiddle.overflow_two_next_bound
      h (2 * k - 1) (k - 3) hah (by omega) (by omega)
      hch hprev hhcarry hout).2
    rw [show k - 3 + 1 = k - 2 by omega,
      hhg (k - 2) (by omega)] at hb
    omega
  · exact hgood

theorem canonical_step_columns (u K L : Nat) (f e : Nat → Nat)
    (hf : Canonical (orbit 196 u) f K)
    (he : Canonical (orbit 196 (u + 1)) e L) :
    ∀ i, i < L → nextColumns (columnSum f K) K i = columnSum e L i := by
  obtain ⟨g,hg,hrep⟩ := FoldedDecimal.representation_next
    (orbit 196 u) f (columnSum f K) K hf (fun _ _ => rfl)
  change Canonical (orbit 196 (u + 1)) g
    (nextWidth (columnSum f K) K) at hg
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hg he
  rw [hW] at hrep hdigits
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

private theorem tail_values (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    q (m + 3) = a ∧ q (m + 4) = b := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 3) 0 = a := by
      change (List.replicate m 0 ++ [a,b]).getD m 0 = a
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 4) 0 = b := by
      change (List.replicate m 0 ++ [a,b]).getD (m + 1) 0 = b
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he

private theorem tail_zero_prefix (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    wordPrefix q (m + 3) = [14,14] ++ List.replicate (m + 1) 0 := by
  have ht := congrArg (fun w : List Nat => w.take (m + 3)) hp
  have he : (wordPrefix q (m + 5)).take (m + 3) = wordPrefix q (m + 3) := by
    simp only [wordPrefix_eq_range_map,← List.map_take,List.take_range,
      Nat.min_eq_left (show m + 3 ≤ m + 5 by omega)]
  rw [he] at ht
  simpa [ZeroGapASecond.join,List.take_append,List.replicate_succ] using ht

private theorem zero_prefix_value (q : Nat → Nat) (m a : Nat)
    (hp : wordPrefix q (m + 3) = [a,a] ++ List.replicate (m + 1) 0)
    (j : Nat) (hj : j < m + 1) : q (j + 2) = 0 := by
  have hv := ZeroGapBWhole.prefix_value q (m + 3)
    ([a,a] ++ List.replicate (m + 1) 0) hp (j + 2) (by omega)
  change q (j + 2) = (List.replicate (m + 1) 0).getD j 0 at hv
  simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj] using hv

/-- At the even F boundary the remaining all-even central alternative
makes that SAME positive-time F row palindromic before the supposed first
hit. The established actual parity-to-palindrome theorem is reused. -/
theorem actual_zero_tail_boundary_impossible
    (t m a b : Nat) (d e f : Nat → Nat) (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2 * (m + 6) + 1))
    (he : Canonical (orbit 196 (t - 1)) e (2 * (m + 6) + 1))
    (hf : Canonical (orbit 196 (t - 2)) f (2 * (m + 6)))
    (hce : DecimalDigits.carry (columnSum e (2 * (m + 6) + 1))
      (2 * (m + 6) + 1) = 0)
    (hcf : DecimalDigits.carry (columnSum f (2 * (m + 6)))
      (2 * (m + 6)) = 1)
    (hrow : wordPrefix (columnSum f (2 * (m + 6))) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b])
    (ha : a = 5 ∨ a = 14) (hb : b = 5 ∨ b = 14)
    (hbinary : ∀ i, i < 2 * (m + 6) + 1 →
      columnSum d (2 * (m + 6) + 1) i = 0 ∨
      columnSum d (2 * (m + 6) + 1) i = 11)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) : False := by
  let k := m + 6
  let qF := columnSum f (2 * k)
  let qE := columnSum e (2 * k + 1)
  let qD := columnSum d (2 * k + 1)
  have hk : 6 ≤ k := by dsimp [k]; omega
  have hpf := tail_zero_prefix qF m a b hrow
  obtain ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg⟩ :=
    AZeroRunActual.actual_fourteens_zero_predecessors
      (t - 2) (2 * k) (m + 1) f (by omega) (by omega)
      (by dsimp [k]; omega) hf
      (by simpa only [Nat.add_assoc] using hpf)
  let qG := columnSum g (2 * k)
  let qH := columnSum h (2 * k - 1)
  have hpg' : wordPrefix qG (m + 3) =
      [7,7] ++ List.replicate (m + 1) 0 := by
    simpa only [Nat.add_assoc] using hpg
  have hph' : wordPrefix qH (m + 3) =
      [16] ++ List.replicate (m + 2) 9 := by
    simpa only [Nat.add_assoc] using hph
  have hh0 : qH 0 = 16 := by
    simpa using ZeroGapBWhole.prefix_value qH (m + 3)
      ([16] ++ List.replicate (m + 2) 9) hph' 0 (by omega)
  have hnines : ∀ j, j < m + 2 → qH (j + 1) = 9 := by
    intro j hj
    have hv := ZeroGapBWhole.prefix_value qH (m + 3)
      ([16] ++ List.replicate (m + 2) 9) hph' (j + 1) (by omega)
    change qH (j + 1) = (List.replicate (m + 2) 9).getD j 0 at hv
    simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj] using hv
  have hcarryrun : ∀ j, j ≤ m + 2 → DecimalDigits.carry qH (j + 1) = 1 := by
    intro j
    induction j with
    | zero =>
        intro _
        simp only [Nat.zero_add,DecimalDigits.carry,hh0,Nat.add_zero,
          Nat.reduceDiv]
    | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hv := hnines j (by omega)
        have hn : DecimalDigits.carry qH ((j + 1) + 1) = 1 := by
          change (qH (j + 1) + DecimalDigits.carry qH (j + 1)) / 10 = 1
          rw [hv,hprev]
        simpa only [Nat.succ_eq_add_one] using hn
  have hhcarry : DecimalDigits.carry qH (k - 3) = 1 := by
    have h := hcarryrun (m + 2) (Nat.le_refl _)
    simpa only [show m + 2 + 1 = k - 3 by dsimp [k]; omega] using h
  have hhnine : qH (k - 4) = 9 := by
    have h := hnines (m + 1) (by omega)
    simpa only [show m + 1 + 1 = k - 4 by dsimp [k]; omega] using h
  have hgz : qG (k - 4) = 0 := by
    have h := zero_prefix_value qG m 7 hpg' m (by omega)
    simpa only [show m + 2 = k - 4 by dsimp [k]; omega] using h
  have hfz : qF (k - 4) = 0 := by
    have h := zero_prefix_value qF m 14 hpf m (by omega)
    simpa only [show m + 2 = k - 4 by dsimp [k]; omega] using h
  obtain ⟨hfa,hfb⟩ := tail_values qF m a b hrow
  have hA : qF (k - 3) = 5 ∨ qF (k - 3) = 14 := by
    rw [show k - 3 = m + 3 by dsimp [k]; omega,hfa]
    exact ha
  have hB : qF (k - 2) = 5 ∨ qF (k - 2) = 14 := by
    rw [show k - 2 = m + 4 by dsimp [k]; omega,hfb]
    exact hb
  have heStep : Canonical (orbit 196 ((t - 2) + 1)) e (2 * k + 1) := by
    simpa only [show (t - 2) + 1 = t - 1 by omega] using he
  have hdStep : Canonical (orbit 196 ((t - 1) + 1)) d (2 * k + 1) := by
    simpa only [show (t - 1) + 1 = t by omega] using hcan
  have hfe : ∀ i, i < 2 * k + 1 → nextColumns qF (2 * k) i = qE i :=
    canonical_step_columns (t - 2) (2 * k) (2 * k + 1) f e hf heStep
  have hed : ∀ i, i < 2 * k + 1 → nextColumns qE (2 * k + 1) i = qD i :=
    canonical_step_columns (t - 1) (2 * k + 1) (2 * k + 1) e d he hdStep
  obtain ⟨h14a,h14b,h0c⟩ := same_boundary_tail_even qH qG qF qE qD k
    (by omega)
    (NormalizationBridge.canonical_admissible _ _ _ hh)
    (NormalizationBridge.canonical_admissible _ _ _ hg)
    (NormalizationBridge.canonical_admissible _ _ _ hf)
    (NormalizationBridge.canonical_admissible _ _ _ he)
    hch hcg hcf hce hhg hgf hfe hed hbinary hgz hfz hA hB hhnine hhcarry
  have hf0 : qF 0 = 14 := by
    simpa using ZeroGapBWhole.prefix_value qF (m + 3)
      ([14,14] ++ List.replicate (m + 1) 0) hpf 0 (by omega)
  have hf1 : qF 1 = 14 := by
    simpa using ZeroGapBWhole.prefix_value qF (m + 3)
      ([14,14] ++ List.replicate (m + 1) 0) hpf 1 (by omega)
  have heven : ∀ i, i < k → qF i % 2 = 0 := by
    intro i hi
    by_cases h0 : i = 0
    · subst i
      rw [hf0]
    by_cases h1 : i = 1
    · subst i
      rw [hf1]
    by_cases hz : i < k - 3
    · have hj : i - 2 < m + 1 := by dsimp [k] at hz; omega
      have hv := zero_prefix_value qF m 14 hpf (i - 2) hj
      rw [show i - 2 + 2 = i by omega] at hv
      rw [hv]
    by_cases ha : i = k - 3
    · rw [ha,h14a]
    by_cases hb : i = k - 2
    · rw [hb,h14b]
    have hiend : i = k - 1 := by omega
    rw [hiend,h0c]
  have hwidth := EvenPrefixWidth.actual_nonpal_even_prefix_width
    (t - 2) (2 * k) k f (by omega) hf
    (hfirst (t - 2) (by omega)) (by change 10 < qF 0; omega) heven
  omega

/-- Every remaining follower-zero first-hit tail gains one further width.
The SAME supplied canonical d,e,f are used, and two earlier rows are
selected only through the established actual predecessor theorem. -/
theorem actual_zero_follower_fourteen_width
    (t L m : Nat) (d e f : Nat → Nat) (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (he : Canonical (orbit 196 (t - 1)) e L)
    (hf : Canonical (orbit 196 (t - 2)) f (L - 1))
    (hce : DecimalDigits.carry (columnSum e L) L = 0)
    (hcf : DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1)
    (hrow : wordPrefix (columnSum f (L - 1)) (m + 5) ∈
      ASecondZeroSurvivors.rowsZeroSurvivors m)
    (hbase : 2 * m + 13 ≤ L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    2 * m + 14 ≤ L := by
  by_cases hlarge : 2 * m + 14 ≤ L
  · exact hlarge
  · exfalso
    have hL : L = 2 * (m + 6) + 1 := by omega
    have hK : L - 1 = 2 * (m + 6) := by omega
    have hd' : Canonical (orbit 196 t) d (2 * (m + 6) + 1) := by
      simpa only [hL] using hcan
    have he' : Canonical (orbit 196 (t - 1)) e (2 * (m + 6) + 1) := by
      simpa only [hL] using he
    have hf' : Canonical (orbit 196 (t - 2)) f (2 * (m + 6)) := by
      simpa only [hK] using hf
    have hce' : DecimalDigits.carry (columnSum e (2 * (m + 6) + 1))
        (2 * (m + 6) + 1) = 0 := by
      simpa only [hL] using hce
    have hcf' : DecimalDigits.carry (columnSum f (2 * (m + 6)))
        (2 * (m + 6)) = 1 := by
      simpa only [hK] using hcf
    have hpalStep : Palindrome (step (value d L)) := by
      rw [hcan.2.2.2]
      exact hpal
    have hbinary : ∀ i, i < L → columnSum d L i = 0 ∨ columnSum d L i = 11 :=
      ((DecimalDigits.step_palindrome_iff_overflow d L hcan.1
        hcan.2.1 hcan.2.2.1 hc).mp hpalStep).2
    have hbinary' : ∀ i, i < 2 * (m + 6) + 1 →
        columnSum d (2 * (m + 6) + 1) i = 0 ∨
        columnSum d (2 * (m + 6) + 1) i = 11 := by
      simpa only [hL] using hbinary
    rw [hK,(ASecondZeroSurvivors.zero_survivors_explicit m).1] at hrow
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false] at hrow
    rcases hrow with h55 | h514 | h145 | h1414
    · exact actual_zero_tail_boundary_impossible t m 5 5 d e f ht
        hd' he' hf' hce' hcf' h55 (Or.inl rfl) (Or.inl rfl) hbinary' hfirst
    · exact actual_zero_tail_boundary_impossible t m 5 14 d e f ht
        hd' he' hf' hce' hcf' h514 (Or.inl rfl) (Or.inr rfl) hbinary' hfirst
    · exact actual_zero_tail_boundary_impossible t m 14 5 d e f ht
        hd' he' hf' hce' hcf' h145 (Or.inr rfl) (Or.inl rfl) hbinary' hfirst
    · exact actual_zero_tail_boundary_impossible t m 14 14 d e f ht
        hd' he' hf' hce' hcf' h1414 (Or.inr rfl) (Or.inr rfl) hbinary' hfirst

#print axioms canonical_step_columns
#print axioms same_boundary_tail_even
#print axioms actual_zero_tail_boundary_impossible
#print axioms actual_zero_follower_fourteen_width
end Direct196Overflow.AZeroEvenFirstHit
