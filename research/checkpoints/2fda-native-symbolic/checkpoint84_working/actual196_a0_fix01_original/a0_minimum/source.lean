import P196.Direct196Overflow.ALatePrefixExclusion
import P196.Direct196Overflow.ZeroGapAFirstHit

/-!
A centre obstruction for the shortest nonfull A0 word on the actual 196 orbit.

The existing all-gap A second-inverse list is retained. At width 2*m+8,
reflection identifies its two middle coefficients. The late actual guards
remove the old [14,5,0] and [14,14,9] alternatives. The remaining middle
pair is either [5,5] or [14,14]. The first has no genuine ordinary
predecessor: an even emitted outer half preserves both zero carry ports,
so it cannot end in an odd middle pair. The second makes the entire
actual profile even and therefore gives the already proved earlier
palindrome.

No new forward invariant, inverse enumeration, or occurrence of an
arbitrary admissible word is asserted. Every actual predecessor below
is selected at the same ordinary196 time and keeps its full next-column
identity. This does not exclude larger nonfull A0 words or the B branch.
-/

namespace Actual196AZeroMinimum

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth CarryHistory
open SevenColumnProjection NormalizationBridge Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

/-- The half-word form used by the existing second-inverse rows. -/
def middleRow (m a b : Nat) : List Nat :=
  14 :: 14 :: (List.replicate (m + 1) 0 ++ [a,b])

private theorem even_emission_preserves_zero_ports
    (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L)
    (hg : DecimalDigits.carry q L = 0)
    (hl : DecimalDigits.carry q i = 0)
    (hh : DecimalDigits.carry q (L - i) = 0)
    (heven : nextColumns q L i % 2 = 0) :
    DecimalDigits.carry q (i + 1) = 0 ∧
      DecimalDigits.carry q (L - (i + 1)) = 0 := by
  have ht := folded_carry_transition q L i hi ha.2.2.2.1
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hg
  have hb := carry_bounded q L ha.2.2.1 (L - 1 - i) (by omega)
  rw [hl,hh] at ht he
  simp only [Nat.add_zero, Nat.zero_add] at ht he
  have hc : DecimalDigits.carry q (i + 1) = 0 := by omega
  have hd : DecimalDigits.carry q (L - 1 - i) = 0 := by
    rw [hc] at he
    omega
  exact ⟨hc,by simpa only [show L - (i + 1) = L - 1 - i by omega] using hd⟩

/-- The first odd emitted pair cannot be the last pair of an even-width
nongrowth word. Both inward ports are carries of the same symmetric row. -/
private theorem centre_five_impossible
    (q : Nat → Nat) (m : Nat)
    (ha : Admissible (2 * m + 8) q)
    (hg : DecimalDigits.carry q (2 * m + 8) = 0)
    (heven : ∀ i, i < m + 3 →
      nextColumns q (2 * m + 8) i % 2 = 0)
    (hfive : nextColumns q (2 * m + 8) (m + 3) = 5) : False := by
  have hports : ∀ n, n ≤ m + 3 →
      DecimalDigits.carry q n = 0 ∧
      DecimalDigits.carry q (2 * m + 8 - n) = 0 := by
    intro n
    induction n with
    | zero =>
        intro _
        exact ⟨rfl,by simpa only [Nat.sub_zero] using hg⟩
    | succ n ih =>
        intro hn
        obtain ⟨hl,hh⟩ := ih (by omega)
        exact even_emission_preserves_zero_ports q (2 * m + 8) n ha
          (by omega) hg hl hh (heven n (by omega))
  obtain ⟨hl,hh⟩ := hports (m + 3) (Nat.le_refl _)
  have he := next_column_no_overflow q (2 * m + 8) (m + 3)
    (by omega) ha.2.2.2.1 hg
  have ht := (folded_carry_transition q (2 * m + 8) (m + 3)
    (by omega) ha.2.2.2.1).1
  have hb := carry_bounded q (2 * m + 8) ha.2.2.1 (m + 4) (by omega)
  rw [hfive,hl,hh,
    show m + 3 + 1 = m + 4 by omega,
    show 2 * m + 8 - 1 - (m + 3) = m + 4 by omega] at he
  rw [hl,show m + 3 + 1 = m + 4 by omega] at ht
  simp only [Nat.add_zero, Nat.zero_add] at he ht
  have hc : DecimalDigits.carry q (m + 4) = 0 ∨
      DecimalDigits.carry q (m + 4) = 1 := by omega
  rcases hc with hc | hc <;> rw [hc] at he ht <;> omega

private theorem row_outer (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) = middleRow m a b) : q 0 = 14 := by
  simpa [middleRow] using
    ZeroGapBWhole.prefix_value q (m + 5) (middleRow m a b) hp 0 (by omega)

private theorem row_middle (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) = middleRow m a b) :
    q (m + 3) = a ∧ q (m + 4) = b := by
  have hva := ZeroGapBWhole.prefix_value q (m + 5) (middleRow m a b)
    hp (m + 3) (by omega)
  have hvb := ZeroGapBWhole.prefix_value q (m + 5) (middleRow m a b)
    hp (m + 4) (by omega)
  have ha : (middleRow m a b).getD (m + 3) 0 = a := by
    change (List.replicate (m + 1) 0 ++ [a,b]).getD (m + 1) 0 = a
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    simp
  have hb : (middleRow m a b).getD (m + 4) 0 = b := by
    change (List.replicate (m + 1) 0 ++ [a,b]).getD (m + 2) 0 = b
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    simp only [List.length_replicate]
    rw [show m + 2 - (m + 1) = 1 by omega] <;> rfl
  exact ⟨hva.trans ha,hvb.trans hb⟩

private theorem row_outer_half_even (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) = middleRow m a b) :
    ∀ i, i < m + 3 → q i % 2 = 0 := by
  intro i hi
  have hv := ZeroGapBWhole.prefix_value q (m + 5)
    (middleRow m a b) hp i (by omega)
  cases i with
  | zero =>
      change q 0 = 14 at hv
      omega
  | succ i =>
      cases i with
      | zero =>
          change q 1 = 14 at hv
          change q 1 % 2 = 0
          omega
      | succ j =>
          have hj : j < m + 1 := by omega
          have he : (middleRow m a b).getD (j + 1 + 1) 0 = 0 := by
            change (List.replicate (m + 1) 0 ++ [a,b]).getD j 0 = 0
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simpa only [List.length_replicate] using hj)]
            simp [List.getElem?_replicate,hj]
          have hz : q (j + 1 + 1) = 0 := hv.trans he
          omega

private theorem large_outer_no_overflow
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (houter : nextColumns q L 0 = 14) :
    DecimalDigits.carry q L = 0 := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
  by_cases hz : DecimalDigits.carry q L = 0
  · exact hz
  · have hg : DecimalDigits.carry q L = 1 := by omega
    have he := next_column_overflow_outer q L ha.1 hg
    have hc : DecimalDigits.carry q 1 = q 0 / 10 := by rfl
    have hq := ha.2.2.1 0 ha.1
    rw [houter,hc] at he
    omega

/-- An actual positive-time row cannot have this shortest odd-centre
completion. The canonical ordinary predecessor is selected once; its
complete next-column identity supplies every emitted coefficient. -/
theorem actual_middle_five_impossible (t m : Nat) (d : Nat → Nat)
    (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d (2 * m + 8))
    (hp : wordPrefix (columnSum d (2 * m + 8)) (m + 5) =
      middleRow m 5 5) : False := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t (2 * m + 8) d ht hcan
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hout : nextColumns q K 0 = 14 :=
    (hcols 0 (by omega)).trans
      (row_outer (columnSum d (2 * m + 8)) m 5 5 hp)
  have hg : DecimalDigits.carry q K = 0 :=
    large_outer_no_overflow q K ha hout
  have hK : K = 2 * m + 8 := by
    change nextWidth q K = 2 * m + 8 at hW
    simpa [nextWidth,hg] using hW
  subst K
  have hprefixEven : ∀ i, i < m + 3 →
      nextColumns (columnSum e (2 * m + 8)) (2 * m + 8) i % 2 = 0 := by
    intro i hi
    rw [hcols i (by omega)]
    exact row_outer_half_even (columnSum d (2 * m + 8)) m 5 5 hp i hi
  have hmiddle : nextColumns (columnSum e (2 * m + 8))
      (2 * m + 8) (m + 3) = 5 :=
    (hcols (m + 3) (by omega)).trans
      (row_middle (columnSum d (2 * m + 8)) m 5 5 hp).1
  exact centre_five_impossible (columnSum e (2 * m + 8)) m ha hg
    hprefixEven hmiddle

private theorem row_reflection (q : Nat → Nat) (m a b : Nat)
    (ha : Admissible (2 * m + 8) q)
    (hp : wordPrefix q (m + 5) = middleRow m a b) : a = b := by
  obtain ⟨hqa,hqb⟩ := row_middle q m a b hp
  have hs := ha.2.2.2.1 (m + 3) (by omega)
  rw [hqa,show 2 * m + 8 - 1 - (m + 3) = m + 4 by omega,hqb] at hs
  exact hs

private theorem row_fourteen_even (q : Nat → Nat) (m : Nat)
    (ha : Admissible (2 * m + 8) q)
    (hp : wordPrefix q (m + 5) = middleRow m 14 14) :
    PaperEvenProfiles.AllEven q (2 * m + 8) := by
  have hlist : ∀ a ∈ middleRow m 14 14, a % 2 = 0 := by
    intro a h
    simp only [middleRow,List.mem_cons,List.mem_append,
      List.mem_replicate,List.not_mem_nil,or_false] at h
    omega
  have hlen : (middleRow m 14 14).length = m + 5 := by
    simp only [middleRow,List.length_cons,List.length_append,
      List.length_replicate,List.length_nil]
  have hhalf : ∀ i, i < m + 5 → q i % 2 = 0 := by
    intro i hi
    have hiw : i < (middleRow m 14 14).length := by omega
    have hv : (middleRow m 14 14)[i] % 2 = 0 :=
      hlist _ (List.mem_of_getElem (rfl :
        (middleRow m 14 14)[i] = (middleRow m 14 14)[i]))
    have hread := ZeroGapBWhole.prefix_value q (m + 5)
      (middleRow m 14 14) hp i hi
    rw [hread]
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hiw] using hv
  intro i hi
  by_cases hleft : i < m + 5
  · exact hhalf i hleft
  · have hr : 2 * m + 8 - 1 - i < m + 5 := by omega
    rw [ha.2.2.2.1 i hi]
    exact hhalf _ hr

/-- This is the same fixed lookup already used by ZeroGapAFull.
It is not a newly generated forward invariant or predecessor search. -/
private theorem excluded_fourteen_five_zero :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [14,5,0]) = none := by
  decide +kernel

private theorem actual_fourteen_five_zero_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 100 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,5,0]) : False := by
  have hg := (ForwardPrefix.late_prefix_mem t L d hcan ht).2
  unfold Agent124.Forward.Mem at hg
  rw [hp,excluded_fourteen_five_zero] at hg
  exact Bool.false_ne_true hg

private theorem row_three (q : Nat → Nat) (m x c a b : Nat)
    (hp : wordPrefix q (m + 5) =
      14 :: x :: c :: (List.replicate m c ++ [a,b])) :
    wordPrefix q 3 = [14,x,c] := by
  have h0 : q 0 = 14 := by
    simpa using ZeroGapBWhole.prefix_value q (m + 5) _ hp 0 (by omega)
  have h1 : q 1 = x := by
    simpa using ZeroGapBWhole.prefix_value q (m + 5) _ hp 1 (by omega)
  have h2 : q 2 = c := by
    simpa using ZeroGapBWhole.prefix_value q (m + 5) _ hp 2 (by omega)
  change [q 0,q 1,q 2] = [14,x,c]
  rw [h0,h1,h2]

/-- Reflection at the real centre filters the existing eleven families.
Only the two equal middle pairs remain after the existing late guards. -/
private theorem actual_middle_options
    (t m : Nat) (d : Nat → Nat) (ht : 102 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2 * m + 8))
    (hhead : columnSum d (2 * m + 8) 0 = 14)
    (hrows : wordPrefix (columnSum d (2 * m + 8)) (m + 5) ∈
      ZeroGapASecond.rowsZero m) :
    wordPrefix (columnSum d (2 * m + 8)) (m + 5) = middleRow m 5 5 ∨
    wordPrefix (columnSum d (2 * m + 8)) (m + 5) = middleRow m 14 14 := by
  let q := columnSum d (2 * m + 8)
  have ha : Admissible (2 * m + 8) q := canonical_admissible _ _ _ hcan
  change q 0 = 14 at hhead
  change wordPrefix q (m + 5) ∈ ZeroGapASecond.rowsZero m at hrows
  have hbad5 : wordPrefix q 3 = [14,5,0] → False := by
    intro hp
    exact actual_fourteen_five_zero_impossible t (2 * m + 8) d
      (by omega) hcan hp
  have hbad9 : wordPrefix q 3 = [14,14,9] → False := by
    intro hp
    exact ALatePrefixExclusion.actual_14149_impossible t (2 * m + 8)
      d ht hcan hp
  simp [ZeroGapASecond.rowsZero,ZeroGapASecond.join] at hrows
  rcases hrows with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · have hv : q 0 = 2 := by
      simpa using ZeroGapBWhole.prefix_value q (m + 5) _ h0 0 (by omega)
    omega
  · exact False.elim (hbad5 (row_three q m 5 0 5 5 h1))
  · exact False.elim (hbad5 (row_three q m 5 0 5 14 h2))
  · exact False.elim (hbad5 (row_three q m 5 0 14 5 h3))
  · exact False.elim (hbad5 (row_three q m 5 0 14 14 h4))
  · exact Or.inl (by simpa only [middleRow,List.replicate_succ] using h5)
  · have hp : wordPrefix q (m + 5) = middleRow m 5 14 := by
      simpa only [middleRow,List.replicate_succ] using h6
    have hm := row_reflection q m 5 14 ha hp
    omega
  · have hp : wordPrefix q (m + 5) = middleRow m 14 5 := by
      simpa only [middleRow,List.replicate_succ] using h7
    have hm := row_reflection q m 14 5 ha hp
    omega
  · exact Or.inr (by simpa only [middleRow,List.replicate_succ] using h8)
  · exact False.elim (hbad9 (row_three q m 14 9 14 5 h9))
  · exact False.elim (hbad9 (row_three q m 14 9 14 14 h10))

/-- At the shortest nonfull A0 width, the SAME actual second predecessor
is the even completion and is already palindromic. The actual target
need not be a palindrome and no final-carry assumption is used. -/
theorem actual_A0_minimum_predecessor_palindrome
    (t m : Nat) (d : Nat → Nat) (ht : 104 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 5) =
      ZeroGapA.target m 0) :
    ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 2)) f (2 * m + 8) ∧
      DecimalDigits.carry (columnSum f (2 * m + 8)) (2 * m + 8) = 1 ∧
      wordPrefix (columnSum f (2 * m + 8)) (m + 5) =
        middleRow m 14 14 ∧
      Palindrome (orbit 196 (t - 2)) := by
  obtain ⟨e,he,_hce,hsource,_hwidth⟩ :=
    ZeroGap196Strong.previous_A_prefix t (2 * m + 9) m 0 d
      (by omega) hcan (Or.inl rfl) (by omega) hp
  have hsource10 :
      wordPrefix (columnSum e (2 * m + 9)) (m + 5) =
        ZeroGapA.source m 10 := by
    rcases hsource with h | h
    · exact h.2
    · omega
  obtain ⟨f,hf,hcarry,hhead,hrows⟩ :=
    ZeroGapASecondActual.previous_source_prefix (t - 1) (2 * m + 9)
      m 10 e (by omega) hm (by omega) he (Or.inl rfl) hsource10
  rw [show (t - 1) - 1 = t - 2 by omega,
    show 2 * m + 9 - 1 = 2 * m + 8 by omega] at hf
  rw [show 2 * m + 9 - 1 = 2 * m + 8 by omega] at hcarry hhead hrows
  have hzrows : wordPrefix (columnSum f (2 * m + 8)) (m + 5) ∈
      ZeroGapASecond.rowsZero m := by
    rcases hrows with h | h
    · exact h.2
    · omega
  rcases actual_middle_options (t - 2) m f (by omega) hf hhead hzrows with
    hfive | hfourteen
  · exact False.elim (actual_middle_five_impossible (t - 2) m f
      (by omega) hf hfive)
  · have hall := row_fourteen_even (columnSum f (2 * m + 8)) m
      (canonical_admissible _ _ _ hf) hfourteen
    have hpal := ZeroGapAFirstHit.actual_even_high_head_palindrome
      (t - 2) (2 * m + 8) f (by omega) hf hall (by omega)
    exact ⟨f,hf,hcarry,hfourteen,hpal⟩

/-- Thus an overflowing first-hit reduction cannot use this minimum
nonfull A0 width. Larger A0 words and every B alternative stay open. -/
theorem first_hit_A0_minimum_impossible
    (t m : Nat) (d : Nat → Nat) (ht : 104 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 5) =
      ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) : False := by
  obtain ⟨f,_hf,_hcarry,_hword,hpal⟩ :=
    actual_A0_minimum_predecessor_palindrome t m d ht hm hcan hp
  exact hfirst (t - 2) (by omega) hpal

#print axioms actual_middle_five_impossible
#print axioms actual_A0_minimum_predecessor_palindrome
#print axioms first_hit_A0_minimum_impossible

end Actual196AZeroMinimum
