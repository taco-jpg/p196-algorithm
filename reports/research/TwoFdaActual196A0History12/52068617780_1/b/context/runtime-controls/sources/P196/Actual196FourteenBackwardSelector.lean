import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ForwardPrefix

/-!
A two-step inverse selector for actual prefixes beginning with 14.
The first ordinary predecessor has prefix [7,3] or [7,8].
The next genuine predecessor respectively has prefix [3,11] with
no growth or [16,10] with growth. W3 is used only on that complete
older canonical row, never on an interior substring.

The five interface helpers are exact attributed copies from
Actual196AZeroEarlierInverse; their defining dependencies are all
accepted modules imported above. No pending module is imported.
-/

namespace Actual196FourteenBackwardSelector

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def FourteenPrefix (q : Nat → Nat) : Prop :=
  q 0 = 14 ∧ (q 1 = 7 ∨ q 1 = 16)

def FirstBack (q : Nat → Nat) (L u : Nat) : Prop :=
  q 0 = 7 ∧ DecimalDigits.carry q 1 = 0 ∧
    DecimalDigits.carry q 2 = 0 ∧
    DecimalDigits.carry q (L - 1) = 0 ∧
    ((u = 7 ∧ q 1 = 3 ∧ DecimalDigits.carry q (L - 2) = 1) ∨
      (u = 16 ∧ q 1 = 8 ∧ DecimalDigits.carry q (L - 2) = 0))

def SevenPrefix (q : Nat → Nat) : Prop :=
  q 0 = 7 ∧ (q 1 = 3 ∨ q 1 = 8)

def SevenBack (q : Nat → Nat) (L u : Nat) : Prop :=
  (u = 3 ∧ DecimalDigits.carry q L = 0 ∧
    q 0 = 3 ∧ q 1 = 11 ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 1 ∧
    DecimalDigits.carry q (L - 1) = 1 ∧
    DecimalDigits.carry q (L - 2) = 1) ∨
  (u = 8 ∧ DecimalDigits.carry q L = 1 ∧
    q 0 = 16 ∧ q 1 = 10 ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = 1 ∧
    DecimalDigits.carry q (L - 1) = 1)

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem actual_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) :
    DecimalDigits.carry q 1 = q 0 / 10 ∧
      DecimalDigits.carry q 2 = (q 1 + DecimalDigits.carry q 1) / 10 ∧
      DecimalDigits.carry q 3 = (q 2 + DecimalDigits.carry q 2) / 10 ∧
      DecimalDigits.carry q L =
        (q 0 + DecimalDigits.carry q (L - 1)) / 10 ∧
      DecimalDigits.carry q (L - 1) =
        (q 1 + DecimalDigits.carry q (L - 2)) / 10 ∧
      DecimalDigits.carry q (L - 2) =
        (q 2 + DecimalDigits.carry q (L - 3)) / 10 := by
  have hp0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hp2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hp0
  rw [show L - 1 - 1 = L - 2 by omega] at hp1
  rw [show L - 1 - 2 = L - 3 by omega] at hp2
  refine ⟨?_,rfl,rfl,hp0,hp1,hp2⟩
  change (q 0 + 0) / 10 = q 0 / 10
  rw [Nat.add_zero]

private theorem zero_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 0) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 =
        2 * q 0 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 1 + 10 *
          (DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 1)) =
        2 * q 1 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 2) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 2)) =
        2 * q 2 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 3) := by
  have h0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  have h1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have h2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  simp only [Nat.zero_add,Nat.sub_zero,hg,hc0,Nat.add_zero] at h0
  simp only [Nat.reduceAdd,show L - 1 - 1 = L - 2 by omega] at h1
  simp only [Nat.reduceAdd,show L - 1 - 2 = L - 3 by omega] at h2
  exact ⟨h0,h1,h2⟩

private theorem one_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 1) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 = q 0 + 1 ∧
      nextColumns q L 1 + 10 * (DecimalDigits.carry q 2 + 1) =
        q 1 + q 0 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 1)) =
        q 2 + q 1 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 2) := by
  have h0 := next_column_overflow_outer q L ha.1 hg
  have h1 := next_column_overflow_interior q L 1 (by decide) (by omega)
    ha.2.2.2.1 hg
  have h2 := next_column_overflow_interior q L 2 (by decide) (by omega)
    ha.2.2.2.1 hg
  simp only [Nat.reduceAdd,Nat.reduceSub,
    show L - 1 + 1 = L by omega,hg] at h1
  simp only [Nat.reduceAdd,Nat.reduceSub,
    show L - 2 + 1 = L - 1 by omega] at h2
  exact ⟨h0,h1,h2⟩

private theorem member_not_word (q : Nat → Nat) (w : List Nat)
    (hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3))
    (hn : Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode w) = none) :
    wordPrefix q 3 ≠ w := by
  intro hp
  unfold Agent124.Forward.Mem at hm
  rw [hp,hn] at hm
  exact Bool.false_ne_true hm

private theorem no_three_fourteen (z : Fin 19) :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [3,14,z.val]) = none := by
  have h : ∀ a : Fin 19,
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode [3,14,a.val]) = none := by
    decide +kernel
  exact h z

private theorem no_sixteen_one (z : Fin 19) :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [16,1,z.val]) = none := by
  have h : ∀ a : Fin 19,
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode [16,1,a.val]) = none := by
    decide +kernel
  exact h z

private theorem outer_fourteen_zero (a c r : Nat)
    (hr : r ≤ 1) (hc : c = a / 10) (hg : (a + r) / 10 = 0)
    (he : 14 + 10 * c = 2 * a + r) :
    a = 7 ∧ c = 0 ∧ r = 0 := by
  have ha : a < 10 := by omega
  have hc0 : c = 0 := by rw [hc]; exact Nat.div_eq_of_lt ha
  exact ⟨by omega,hc0,by omega⟩

private theorem overflow_fourteen_impossible (a c : Nat)
    (ha : a ≤ 18) (hc : c = a / 10)
    (he : 14 + 10 * c = a + 1) : False := by
  have hcbit : c ≤ 1 := by
    clear he
    rw [hc]
    omega
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with h0 | h1 <;> omega

private theorem middle_fourteen_zero (u a c r : Nat)
    (hu : u = 7 ∨ u = 16) (hr : r ≤ 1)
    (hc : c = a / 10) (hback : 0 = (a + r) / 10)
    (he : u + 10 * c = 2 * a + r) :
    c = 0 ∧ ((u = 7 ∧ a = 3 ∧ r = 1) ∨
      (u = 16 ∧ a = 8 ∧ r = 0)) := by
  have ha : a < 10 := by omega
  have hc0 : c = 0 := by rw [hc]; exact Nat.div_eq_of_lt ha
  rcases hu with h7 | h16
  · exact ⟨hc0,Or.inl ⟨h7,by omega,by omega⟩⟩
  · exact ⟨hc0,Or.inr ⟨h16,by omega,by omega⟩⟩

private theorem outer_seven_zero (a c r : Nat)
    (hr : r ≤ 1) (hc : c = a / 10) (hg : (a + r) / 10 = 0)
    (he : 7 + 10 * c = 2 * a + r) :
    a = 3 ∧ c = 0 ∧ r = 1 := by
  have ha : a < 10 := by
    clear hr hc he
    omega
  have hc0 : c = 0 := by rw [hc]; exact Nat.div_eq_of_lt ha
  exact ⟨by omega,hc0,by omega⟩

private theorem outer_seven_one (a c r : Nat)
    (hr : r ≤ 1) (hc : c = a / 10) (hg : (a + r) / 10 = 1)
    (he : 7 + 10 * c = a + 1) :
    a = 16 ∧ c = 1 := by
  have hcases : c = 0 ∨ c = 1 := by rw [hc]; omega
  rcases hcases with h0 | h1
  · exfalso
    omega
  · exact ⟨by omega,h1⟩

private theorem middle_seven_zero (u a c r : Nat)
    (hu : u = 3 ∨ u = 8) (hr : r ≤ 1)
    (hc : c = a / 10) (hback : 1 = (a + r) / 10)
    (he : u + 10 * (c + 1) = 2 * a + r) :
    (u = 3 ∧ a = 11 ∧ c = 1 ∧ r = 1) ∨
      (u = 8 ∧ a = 14 ∧ c = 1 ∧ r = 0) := by
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hu with h3 | h8
  · rcases hcases with h0 | h1
    · exfalso
      omega
    · exact Or.inl ⟨h3,by omega,h1,by omega⟩
  · rcases hcases with h0 | h1
    · exfalso
      omega
    · exact Or.inr ⟨h8,by omega,h1,by omega⟩

private theorem middle_seven_one (u a c r s : Nat)
    (hu : u = 3 ∨ u = 8) (hr : r ≤ 1) (hs : s ≤ 1)
    (hc : c = (a + 1) / 10) (hback : r = (a + s) / 10)
    (he : u + 10 * (c + 1) = a + 16 + 1 + r) :
    u = 8 ∧ ((a = 1 ∧ c = 0 ∧ r = 0) ∨
      (a = 10 ∧ c = 1 ∧ r = 1)) := by
  rcases hu with h3 | h8
  · exfalso
    omega
  · have hcases : c = 0 ∨ c = 1 := by rw [hc]; omega
    rcases hcases with h0 | h1
    · exact ⟨h8,Or.inl ⟨by omega,h0,by omega⟩⟩
    · exact ⟨h8,Or.inr ⟨by omega,h1,by omega⟩⟩

/-- The first inverse stage is nongrowing and uses the actual mirrored ports.
The second target coefficient selects the complete first-prefix alternative. -/
theorem fourteen_source_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : FourteenPrefix (nextColumns q L)) :
    DecimalDigits.carry q L = 0 ∧
      FirstBack q L (nextColumns q L 1) := by
  change nextColumns q L 0 = 14 ∧
    (nextColumns q L 1 = 7 ∨ nextColumns q L 1 = 16) at hp
  obtain ⟨hl1,hl2,_hl3,hr0,hr1,_hr2⟩ := actual_ports q L ha hL
  have hq0 := ha.2.2.1 0 ha.1
  have hglobal := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,_he2⟩ := zero_emissions q L ha hL hg
    rw [hp.1] at he0
    obtain ⟨h07,hc10,hr10⟩ :=
      outer_fourteen_zero (q 0) (DecimalDigits.carry q 1)
        (DecimalDigits.carry q (L - 1)) hrb1 hl1
        (hr0.symm.trans hg) he0
    rw [hc10,Nat.add_zero] at hl2
    rw [hr10] at hr1
    rw [hr10,hc10,Nat.add_zero] at he1
    obtain ⟨hc20,hcases⟩ :=
      middle_fourteen_zero (nextColumns q L 1) (q 1)
        (DecimalDigits.carry q 2) (DecimalDigits.carry q (L - 2))
        hp.2 hrb2 hl2 hr1 he1
    exact ⟨hg,h07,hc10,hc20,hr10,hcases⟩
  · have hone : DecimalDigits.carry q L = 1 := by omega
    have he := next_column_overflow_outer q L ha.1 hone
    rw [hp.1] at he
    exact False.elim (overflow_fourteen_impossible (q 0)
      (DecimalDigits.carry q 1) hq0 hl1 he)

/-- W3 is applied to the same complete source row. It removes all
[3,14,*] and [16,1,*] candidates and determines the second inverse clock. -/
theorem seven_source_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : SevenPrefix (nextColumns q L))
    (hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    SevenBack q L (nextColumns q L 1) := by
  change nextColumns q L 0 = 7 ∧
    (nextColumns q L 1 = 3 ∨ nextColumns q L 1 = 8) at hp
  obtain ⟨hl1,hl2,_hl3,hr0,hr1,_hr2⟩ := actual_ports q L ha hL
  have hq2 := ha.2.2.1 2 (by omega)
  have hglobal := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,_he2⟩ := zero_emissions q L ha hL hg
    rw [hp.1] at he0
    obtain ⟨h03,hc10,hr11⟩ :=
      outer_seven_zero (q 0) (DecimalDigits.carry q 1)
        (DecimalDigits.carry q (L - 1)) hrb1 hl1
        (hr0.symm.trans hg) he0
    rw [hc10,Nat.add_zero] at hl2
    rw [hr11] at hr1
    rw [hr11,hc10,Nat.add_zero] at he1
    have hcases :=
      middle_seven_zero (nextColumns q L 1) (q 1)
        (DecimalDigits.carry q 2) (DecimalDigits.carry q (L - 2))
        hp.2 hrb2 hl2 hr1 he1
    rcases hcases with ⟨hu3,h111,hc21,hr21⟩ | ⟨_hu8,h114,_hc21,_hr20⟩
    · exact Or.inl ⟨hu3,hg,h03,h111,hc10,hc21,hr11,hr21⟩
    · have hnone :
          Agent124.CodeCert.lookupC Agent124.FwdW3.fset
            (SevenColumn.Certificate.wordCode [3,14,q 2]) = none :=
        no_three_fourteen ⟨q 2,by omega⟩
      have hbad := member_not_word q [3,14,q 2] hm hnone
      exact False.elim (hbad (by rw [prefix_three,h03,h114]))
  · have hone : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨he0,he1,_he2⟩ := one_emissions q L ha hL hone
    rw [hp.1] at he0
    obtain ⟨h016,hc11⟩ :=
      outer_seven_one (q 0) (DecimalDigits.carry q 1)
        (DecimalDigits.carry q (L - 1)) hrb1 hl1
        (hr0.symm.trans hone) he0
    rw [hc11] at hl2
    rw [h016,hc11] at he1
    obtain ⟨hu8,hcases⟩ :=
      middle_seven_one (nextColumns q L 1) (q 1)
        (DecimalDigits.carry q 2) (DecimalDigits.carry q (L - 1))
        (DecimalDigits.carry q (L - 2)) hp.2 hrb1 hrb2 hl2 hr1 he1
    rcases hcases with ⟨h11,_hc20,_hr10⟩ | ⟨h110,hc21,hr11⟩
    · have hnone :
          Agent124.CodeCert.lookupC Agent124.FwdW3.fset
            (SevenColumn.Certificate.wordCode [16,1,q 2]) = none :=
        no_sixteen_one ⟨q 2,by omega⟩
      have hbad := member_not_word q [16,1,q 2] hm hnone
      exact False.elim (hbad (by rw [prefix_three,h016,h11]))
    · exact Or.inr ⟨hu8,hone,h016,h110,hc11,hc21,hr11⟩

/-- Both inverse stages are the original canonical predecessors.
The first width is L. The second width is L for the [14,7] branch,
and its successor width is L for the [14,16] branch. -/
theorem actual_fourteen_two_before (t L : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : FourteenPrefix (columnSum d L)) :
    ∃ e f : Nat → Nat, ∃ K : Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f K ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      FirstBack (columnSum e L) L (columnSum d L 1) ∧
      SevenBack (columnSum f K) K (columnSum e L 1) ∧
      ((columnSum d L 1 = 7 ∧ K = L) ∨
        (columnSum d L 1 = 16 ∧ K + 1 = L)) ∧
      (∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum f K) K i = columnSum e L i) := by
  obtain ⟨e,J,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  let q := columnSum e J
  change nextWidth q J = L at hW
  change (∀ i, i < L → nextColumns q J i = columnSum d L i) at hcols
  have ha : Admissible J q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q J
  have hJ : 3 ≤ J := by omega
  have hnext : FourteenPrefix (nextColumns q J) := by
    change nextColumns q J 0 = 14 ∧
      (nextColumns q J 1 = 7 ∨ nextColumns q J 1 = 16)
    rw [hcols 0 (by omega),hcols 1 (by omega)]
    exact hp
  obtain ⟨hge,hfirst⟩ := fourteen_source_ports q J ha hJ hnext
  have hJL : J = L := by
    simpa only [nextWidth,hge,if_true] using hW
  subst J
  rw [hcols 1 (by omega)] at hfirst
  have heprefix : SevenPrefix (columnSum e L) := by
    refine ⟨hfirst.1,?_⟩
    rcases hfirst.2.2.2.2 with ⟨_hu7,he3,_hr2⟩ | ⟨_hu16,he8,_hr2⟩
    · exact Or.inl he3
    · exact Or.inr he8
  obtain ⟨f,K,hf,hW2,hfcols⟩ :=
    ZeroGapASecondActual.previous_columns (t - 1) L e (by omega) he
  rw [show t - 1 - 1 = t - 2 by omega] at hf
  let p := columnSum f K
  change nextWidth p K = L at hW2
  change (∀ i, i < L → nextColumns p K i = columnSum e L i) at hfcols
  have hfa : Admissible K p := canonical_admissible _ _ _ hf
  have hmax2 := Agent124.PrefixK.nextWidth_le_succ p K
  have hK : 3 ≤ K := by omega
  have hnext2 : SevenPrefix (nextColumns p K) := by
    change nextColumns p K 0 = 7 ∧
      (nextColumns p K 1 = 3 ∨ nextColumns p K 1 = 8)
    rw [hfcols 0 (by omega),hfcols 1 (by omega)]
    exact heprefix
  have hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix p 3) :=
    (ForwardPrefix.late_prefix_mem (t - 2) K f hf (by omega)).2
  have hsecond := seven_source_ports p K hfa hK hnext2 hm
  rw [hfcols 1 (by omega)] at hsecond
  have hwidths :
      (columnSum d L 1 = 7 ∧ K = L) ∨
        (columnSum d L 1 = 16 ∧ K + 1 = L) := by
    rcases hfirst.2.2.2.2 with ⟨hu7,he3,_hr2⟩ | ⟨hu16,he8,_hr2⟩
    · rcases hsecond with h3 | h8
      · have hg0 := h3.2.1
        have hKL : K = L := by
          simpa only [nextWidth,hg0,if_true] using hW2
        exact Or.inl ⟨hu7,hKL⟩
      · have heq8 := h8.1
        change columnSum e L 1 = 3 at he3
        omega
    · rcases hsecond with h3 | h8
      · have heq3 := h3.1
        change columnSum e L 1 = 8 at he8
        omega
      · have hg1 := h8.2.1
        have hKL : K + 1 = L := by
          simpa only [nextWidth,hg1,show (1:Nat) ≠ 0 by decide,if_false] using hW2
        exact Or.inr ⟨hu16,hKL⟩
  exact ⟨e,f,K,he,hf,hge,hfirst,hsecond,hwidths,hcols,hfcols⟩

#print axioms fourteen_source_ports
#print axioms seven_source_ports
#print axioms actual_fourteen_two_before

end Actual196FourteenBackwardSelector
