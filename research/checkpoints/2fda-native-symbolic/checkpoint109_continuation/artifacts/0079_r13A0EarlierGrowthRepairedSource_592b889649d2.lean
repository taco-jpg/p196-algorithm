import P196.Actual196AZeroTagTwoPredecessor

/-!
The next genuine predecessor of the retained tag-two history must grow.
The accepted actual W3 invariant excludes both nongrowing predecessors
of [5,12,10/15] and two additional overflowing prefixes.

All low and reflected carries below belong to the same named source row.
The five local interface helpers are exact attributed copies from
Actual196AZeroEarlierInverse. No local frontier is asserted reachable,
and no bound on the A0 gap is concluded by this module.
-/

namespace Actual196AZeroTagTwoEarlierGrowth

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroEarlierInverse Actual196AZeroTagTwoPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def TenthPrefix (q : Nat → Nat) : Prop :=
  q 0 = 5 ∧ q 1 = 12 ∧ (q 2 = 10 ∨ q 2 = 15)

def EleventhPorts (q : Nat → Nat) (L z : Nat) : Prop :=
  q 0 = 14 ∧ DecimalDigits.carry q 1 = 1 ∧
    ((q 1 = 7 ∧ DecimalDigits.carry q 2 = 0 ∧
        DecimalDigits.carry q (L - 1) = 0) ∨
      (q 1 = 16 ∧ DecimalDigits.carry q 2 = 1 ∧
        DecimalDigits.carry q (L - 1) = 1)) ∧
    ((z = 10 ∧
        ((q 2 = 3 ∧ DecimalDigits.carry q 3 = 0 ∧
            DecimalDigits.carry q (L - 2) = 0) ∨
          (q 1 = 16 ∧ q 2 = 12 ∧ DecimalDigits.carry q 3 = 1 ∧
            DecimalDigits.carry q (L - 2) = 1))) ∨
      (z = 15 ∧
        ((q 2 = 8 ∧ DecimalDigits.carry q 3 = 0 ∧
            DecimalDigits.carry q (L - 2) = 0) ∨
          (q 1 = 16 ∧ q 2 = 17 ∧ DecimalDigits.carry q 3 = 1 ∧
            DecimalDigits.carry q (L - 2) = 1))))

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

private theorem excluded_eleventh_prefixes :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [2,16,4]) = none ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [2,16,7]) = none ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [14,7,12]) = none ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [14,7,17]) = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

private theorem outer_five_zero (a c r : Nat)
    (hr : r ≤ 1) (hc : c = a / 10) (_hg : (a + r) / 10 = 0)
    (he : 5 + 10 * c = 2 * a + r) :
    a = 2 ∧ c = 0 ∧ r = 1 := by
  have hsmall : a < 10 := by omega
  have hc0 : c = 0 := by rw [hc]; exact Nat.div_eq_of_lt hsmall
  exact ⟨by omega,hc0,by omega⟩

private theorem middle_twelve_zero (a c r : Nat)
    (hr : r ≤ 1) (hc : c = a / 10) (hback : 1 = (a + r) / 10)
    (he : 12 + 10 * (c + 1) = 2 * a + r) :
    a = 16 ∧ c = 1 ∧ r = 0 := by
  have hc_cases : c = 0 ∨ c = 1 := by omega
  rcases hc_cases with hc0 | hc1
  · exfalso
    omega
  · exact ⟨by omega,hc1,by omega⟩

private theorem third_zero (z a c r : Nat)
    (hz : z = 10 ∨ z = 15) (hr : r ≤ 1)
    (hc : c = (a + 1) / 10) (hback : (a + r) / 10 = 0)
    (he : z + 10 * c = 2 * a + 1 + r) :
    c = 0 ∧ ((z = 10 ∧ a = 4 ∧ r = 1) ∨
      (z = 15 ∧ a = 7 ∧ r = 0)) := by
  have hc_cases : c = 0 ∨ c = 1 := by rw [hc]; omega
  rcases hz with h10 | h15
  · rcases hc_cases with hc0 | hc1
    · exact ⟨hc0,Or.inl ⟨h10,by omega,by omega⟩⟩
    · exfalso
      omega
  · rcases hc_cases with hc0 | hc1
    · exact ⟨hc0,Or.inr ⟨h15,by omega,by omega⟩⟩
    · exfalso
      omega

private theorem outer_five_one (a c r : Nat)
    (hr : r ≤ 1) (hc : c = a / 10) (hg : (a + r) / 10 = 1)
    (he : 5 + 10 * c = a + 1) :
    a = 14 ∧ c = 1 := by
  have hc_cases : c = 0 ∨ c = 1 := by rw [hc]; omega
  rcases hc_cases with hc0 | hc1
  · exfalso
    omega
  · exact ⟨by omega,hc1⟩

private theorem middle_twelve_one (a c r s : Nat)
    (hr : r ≤ 1) (hs : s ≤ 1)
    (hc : c = (a + 1) / 10) (hback : r = (a + s) / 10)
    (he : 12 + 10 * (c + 1) = a + 14 + 1 + r) :
    (a = 7 ∧ c = 0 ∧ r = 0) ∨ (a = 16 ∧ c = 1 ∧ r = 1) := by
  have hc_cases : c = 0 ∨ c = 1 := by rw [hc]; omega
  rcases hc_cases with hc0 | hc1
  · exact Or.inl ⟨by omega,hc0,by omega⟩
  · exact Or.inr ⟨by omega,hc1,by omega⟩

private theorem third_one (z a c r s : Nat)
    (hz : z = 10 ∨ z = 15) (hc : c ≤ 1) (hr : r ≤ 1) (hs : s ≤ 1)
    (hback : r = (a + s) / 10)
    (he : z + 10 * c = a + 7 + r) :
    (z = 10 ∧ ((a = 3 ∧ c = 0 ∧ r = 0) ∨
      (a = 12 ∧ c = 1 ∧ r = 1))) ∨
    (z = 15 ∧ ((a = 8 ∧ c = 0 ∧ r = 0) ∨
      (a = 17 ∧ c = 1 ∧ r = 1))) := by
  have hc_cases : c = 0 ∨ c = 1 := by omega
  rcases hz with h10 | h15
  · left
    refine ⟨h10,?_⟩
    rcases hc_cases with hc0 | hc1
    · exact Or.inl ⟨by omega,hc0,by omega⟩
    · exact Or.inr ⟨by omega,hc1,by omega⟩
  · right
    refine ⟨h15,?_⟩
    rcases hc_cases with hc0 | hc1
    · exact Or.inl ⟨by omega,hc0,by omega⟩
    · exact Or.inr ⟨by omega,hc1,by omega⟩

private theorem third_balance_sixteen (z a c r : Nat)
    (he : z + 10 * (c + 1) = a + 16 + 1 + r) :
    z + 10 * c = a + 7 + r := by
  omega

/-- W3 membership is required for the same complete source row.
It excludes both nongrowing possibilities and preserves the correlated
second and third columns of every remaining overflowing possibility. -/
theorem tenth_source_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : TenthPrefix (nextColumns q L))
    (hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    DecimalDigits.carry q L = 1 ∧
      EleventhPorts q L (nextColumns q L 2) := by
  change nextColumns q L 0 = 5 ∧ nextColumns q L 1 = 12 ∧
    (nextColumns q L 2 = 10 ∨ nextColumns q L 2 = 15) at hp
  obtain ⟨hl1,hl2,hl3,hr0,hr1,hr2⟩ := actual_ports q L ha hL
  have hglobal := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hc3 := DecimalDigits.carry_bounded q L ha.2.2.1 3 hL
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hrb3 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,he2⟩ := zero_emissions q L ha hL hg
    rw [hp.1] at he0
    obtain ⟨h02,hc10,hr11⟩ :=
      outer_five_zero (q 0) (DecimalDigits.carry q 1)
        (DecimalDigits.carry q (L - 1)) hrb1 hl1
        (hr0.symm.trans hg) he0
    rw [hc10,Nat.add_zero] at hl2
    rw [hr11] at hr1
    rw [hp.2.1,hr11,hc10,Nat.add_zero] at he1
    obtain ⟨h116,hc21,hr20⟩ :=
      middle_twelve_zero (q 1) (DecimalDigits.carry q 2)
        (DecimalDigits.carry q (L - 2)) hrb2 hl2 hr1 he1
    rw [hc21] at hl3
    rw [hr20] at hr2
    rw [hc21,hr20,Nat.add_zero] at he2
    obtain ⟨_hc30,hthird⟩ :=
      third_zero (nextColumns q L 2) (q 2)
        (DecimalDigits.carry q 3) (DecimalDigits.carry q (L - 3))
        hp.2.2 hrb3 hl3 hr2.symm he2
    rcases hthird with ⟨_hz,h24,_hr31⟩ | ⟨_hz,h27,_hr30⟩
    · have hbad := member_not_word q [2,16,4] hm excluded_eleventh_prefixes.1
      exact False.elim (hbad (by rw [prefix_three,h02,h116,h24]))
    · have hbad := member_not_word q [2,16,7] hm excluded_eleventh_prefixes.2.1
      exact False.elim (hbad (by rw [prefix_three,h02,h116,h27]))
  · have hone : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨he0,he1,he2⟩ := one_emissions q L ha hL hone
    rw [hp.1] at he0
    obtain ⟨h014,hc11⟩ :=
      outer_five_one (q 0) (DecimalDigits.carry q 1)
        (DecimalDigits.carry q (L - 1)) hrb1 hl1
        (hr0.symm.trans hone) he0
    rw [hc11] at hl2
    rw [hp.2.1,h014,hc11] at he1
    have hmiddle :=
      middle_twelve_one (q 1) (DecimalDigits.carry q 2)
        (DecimalDigits.carry q (L - 1)) (DecimalDigits.carry q (L - 2))
        hrb1 hrb2 hl2 hr1 he1
    have hnorm :
        nextColumns q L 2 + 10 * DecimalDigits.carry q 3 =
          q 2 + 7 + DecimalDigits.carry q (L - 2) := by
      rcases hmiddle with ⟨h17,hc20,hr10⟩ | ⟨h116,hc21,hr11⟩
      · simpa only [h17,hc20,hr10,Nat.add_zero] using he2
      · rw [h116,hc21,hr11] at he2
        exact third_balance_sixteen (nextColumns q L 2) (q 2)
          (DecimalDigits.carry q 3) (DecimalDigits.carry q (L - 2)) he2
    have hthird :=
      third_one (nextColumns q L 2) (q 2) (DecimalDigits.carry q 3)
        (DecimalDigits.carry q (L - 2)) (DecimalDigits.carry q (L - 3))
        hp.2.2 hc3 hrb2 hrb3 hr2 hnorm
    have hlarge12 : q 2 = 12 → q 1 = 16 := by
      intro h212
      rcases hmiddle with ⟨h17,_hc20,_hr10⟩ | h16
      · have hbad := member_not_word q [14,7,12] hm
          excluded_eleventh_prefixes.2.2.1
        exact False.elim (hbad (by rw [prefix_three,h014,h17,h212]))
      · exact h16.1
    have hlarge17 : q 2 = 17 → q 1 = 16 := by
      intro h217
      rcases hmiddle with ⟨h17,_hc20,_hr10⟩ | h16
      · have hbad := member_not_word q [14,7,17] hm
          excluded_eleventh_prefixes.2.2.2
        exact False.elim (hbad (by rw [prefix_three,h014,h17,h217]))
      · exact h16.1
    refine ⟨hone,h014,hc11,hmiddle,?_⟩
    rcases hthird with ⟨hz,hcase⟩ | ⟨hz,hcase⟩
    · left
      refine ⟨hz,?_⟩
      rcases hcase with hsmall | hlarge
      · exact Or.inl hsmall
      · exact Or.inr ⟨hlarge12 hlarge.1,hlarge⟩
    · right
      refine ⟨hz,?_⟩
      rcases hcase with hsmall | hlarge
      · exact Or.inl hsmall
      · exact Or.inr ⟨hlarge17 hlarge.1,hlarge⟩

/-- The actual predecessor of a tenth-row prefix has width L-1 and
overflow1. The W3 invariant is applied to that exact prior canonical word. -/
theorem actual_tenth_earlier_overflow (t L : Nat) (d : Nat → Nat)
    (ht : 101 ≤ t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : TenthPrefix (columnSum d L)) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      EleventhPorts (columnSum e (L - 1)) (L - 1) (columnSum d L 2) ∧
      (∀ i, i < L →
        nextColumns (columnSum e (L - 1)) (L - 1) i = columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  change (∀ i, i < L → nextColumns q K i = columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3 ≤ K := by omega
  have hnext : TenthPrefix (nextColumns q K) := by
    change nextColumns q K 0 = 5 ∧ nextColumns q K 1 = 12 ∧
      (nextColumns q K 2 = 10 ∨ nextColumns q K 2 = 15)
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
    exact hp
  have hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3) :=
    (ForwardPrefix.late_prefix_mem (t - 1) K e he (by omega)).2
  obtain ⟨hg,hports⟩ := tenth_source_ports q K ha hK hnext hm
  have hwidth : K + 1 = L := by
    simpa only [nextWidth,hg,show (1:Nat) ≠ 0 by decide,if_false] using hW
  have hKL : K = L - 1 := by omega
  subst K
  rw [hcols 2 (by omega)] at hports
  exact ⟨e,he,hg,hports,hcols⟩

/-- Two predecessors of the same selected tag-two word. Their exit bits
are exactly0 then1, and the older canonical width is exactly one smaller.
Both full ordinary addition links and all correlated ports are retained. -/
theorem actual_tag_two_two_before (t L : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : NinthPrefix 2 (columnSum d L)) :
    ∃ e f : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      TenthPorts (columnSum e L) L (columnSum d L 2) ∧
      EleventhPorts (columnSum f (L - 1)) (L - 1) (columnSum e L 2) ∧
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum f (L - 1)) (L - 1) i = columnSum e L i) := by
  obtain ⟨e,he,hge,hports,hcols⟩ :=
    actual_tag_two_tenth t L d (by omega) hL hcan hp
  have hprefix : TenthPrefix (columnSum e L) := by
    rcases hports with ⟨h0,h1,_hc1,_hc2,_hc3,_hr1,_hr2,hthird⟩
    refine ⟨h0,h1,?_⟩
    rcases hthird with ⟨_hz,h10,_hc⟩ | ⟨_hz,h15,_hc⟩
    · exact Or.inl h10
    · exact Or.inr h15
  obtain ⟨f,hf,hgf,hfports,hfcols⟩ :=
    actual_tenth_earlier_overflow (t - 1) L e (by omega) hL he hprefix
  rw [show t - 1 - 1 = t - 2 by omega] at hf
  exact ⟨e,f,he,hf,hge,hgf,hports,hfports,hcols,hfcols⟩

#print axioms tenth_source_ports
#print axioms actual_tenth_earlier_overflow
#print axioms actual_tag_two_two_before

end Actual196AZeroTagTwoEarlierGrowth
