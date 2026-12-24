import P196.Direct196Overflow.AZeroEarlierRoute

/-!
Two further SAME-history predecessors of the remaining A zero entrance.
An overflow image with outer coefficient at most9 cannot fall by more than
one in its second coefficient. Thus the actual boundaries8,4 and4,2
force nongrowth and the preceding boundaries4,2 and2,1.
The ordinary adapters retain every successor column and both original clocks.
-/
namespace Direct196Overflow.AZeroOuterHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

/-- The possible outer digit10 is deliberately excluded: at that value
the delayed reflected digit may wrap. All other overflow outer digits
give this exact lower bound on the next coefficient. -/
theorem overflow_front_drop_bound (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hg : DecimalDigits.carry q L = 1)
    (hsmall : nextColumns q L 0 ≤ 9) :
    nextColumns q L 0 ≤ nextColumns q L 1 + 1 := by
  have he0 := folded_emission_overflow q L 0 ha.1 hg
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  simp only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,hg,
    hc0,Nat.add_zero] at he0
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  have hd := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.zero_add,Nat.sub_zero] at hd
  rw [hd] at he1
  have hb := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hr : q 0 % 10 ≤ 8 := by omega
  have hsum : q 0 % 10 + DecimalDigits.carry q (L - 1) < 10 := by omega
  have hdigit : (q 0 + DecimalDigits.carry q (L - 1)) % 10 =
      q 0 % 10 + DecimalDigits.carry q (L - 1) := by
    rw [Nat.add_mod,
      Nat.mod_eq_of_lt (show DecimalDigits.carry q (L - 1) < 10 by omega),
      Nat.mod_eq_of_lt hsum]
  rw [hdigit] at he1
  omega

/-- This is a physical boundary statement for the same complete source,
not independently selected inbound carry bits. -/
theorem halving_boundary (q : Nat → Nat) (L a : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L) (ha24 : a = 2 ∨ a = 4)
    (h0 : nextColumns q L 0 = 2 * a)
    (h1 : nextColumns q L 1 = a) :
    DecimalDigits.carry q L = 0 ∧ q 0 = a ∧ q 1 = a / 2 ∧
      DecimalDigits.carry q 2 = 0 ∧
      DecimalDigits.carry q (L - 2) = 0 := by
  have hbL := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hh1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hh2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hg : DecimalDigits.carry q L = 0 := by
    by_cases hz : DecimalDigits.carry q L = 0
    · exact hz
    · have hone : DecimalDigits.carry q L = 1 := by omega
      have hdrop := overflow_front_drop_bound q L ha hL hone (by omega)
      omega
  have htop := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero,hg] at htop
  have hsmall0 : q 0 < 10 := by omega
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    simpa only [Nat.add_zero] using Nat.div_eq_of_lt hsmall0
  have he0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  simp only [h0,hc0,hc1,hg,Nat.sub_zero,Nat.zero_add,Nat.add_zero,
    Nat.mul_zero,Nat.reduceAdd] at he0
  have hv0 : q 0 = a := by omega
  have hh10 : DecimalDigits.carry q (L - 1) = 0 := by omega
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega,hh10] at hp1
  have hsmall1 : q 1 < 10 := by omega
  have hc2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1 + DecimalDigits.carry q 1) / 10 = 0
    rw [hc1,Nat.add_zero]
    exact Nat.div_eq_of_lt hsmall1
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  simp only [h1,hc1,hc2,hh10,
    show L - 1 - 1 = L - 2 by omega,Nat.reduceAdd,Nat.add_zero,
    Nat.zero_add,Nat.mul_zero] at he1
  have hv1 : q 1 = a / 2 := by rcases ha24 with rfl | rfl <;> omega
  have hh20 : DecimalDigits.carry q (L - 2) = 0 := by
    rcases ha24 with rfl | rfl <;> omega
  exact ⟨hg,hv0,hv1,hc2,hh20⟩

/-- Select the actual ordinary predecessor once, prove its width is
unchanged, and keep the full successor-column identity. -/
theorem previous_halving_pair (t L a : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L) (ha24 : a = 2 ∨ a = 4)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 2 * a) (h1 : columnSum d L 1 = a) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      columnSum e L 0 = a ∧ columnSum e L 1 = a / 2 ∧
      DecimalDigits.carry (columnSum e L) 2 = 0 ∧
      DecimalDigits.carry (columnSum e L) (L - 2) = 0 ∧
      ∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i := by
  obtain ⟨e,K,hprev,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  have ha : Admissible K q := NormalizationBridge.canonical_admissible _ _ _ hprev
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK2 : 2 ≤ K := by omega
  have he0 : nextColumns q K 0 = 2 * a := (hcols 0 (by omega)).trans h0
  have he1 : nextColumns q K 1 = a := (hcols 1 (by omega)).trans h1
  obtain ⟨hg,hv0,hv1,hc2,hh2⟩ :=
    halving_boundary q K a ha hK2 ha24 he0 he1
  have hKL : K = L := by simpa only [nextWidth,hg,if_pos rfl] using hW
  subst K
  exact ⟨e,hprev,hg,hv0,hv1,hc2,hh2,hcols⟩

/-- Both predecessor rows belong to the same original orbit and keep the
same width. All identities refer to these selected rows. -/
theorem previous_two_halvings (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 3 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 8) (h1 : columnSum d L 1 = 4) :
    ∃ e f : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      columnSum e L 0 = 4 ∧ columnSum e L 1 = 2 ∧
      Canonical (orbit 196 (t - 2)) f L ∧
      DecimalDigits.carry (columnSum f L) L = 0 ∧
      columnSum f L 0 = 2 ∧ columnSum f L 1 = 1 ∧
      (∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum f L) L i = columnSum e L i) := by
  obtain ⟨e,he,hge,he0,he1,_,_,hcolsE⟩ :=
    previous_halving_pair t L 4 d (by omega) hL (Or.inr rfl) hcan h0 h1
  obtain ⟨f,hf,hgf,hf0,hf1,_,_,hcolsF⟩ :=
    previous_halving_pair (t - 1) L 2 e (by omega) hL (Or.inl rfl) he he0 he1
  have hf' : Canonical (orbit 196 (t - 2)) f L := by
    simpa only [show t - 1 - 1 = t - 2 by omega] using hf
  exact ⟨e,f,he,hge,he0,he1,hf',hgf,hf0,hf1,hcolsE,hcolsF⟩

/-- These are exact queries of the unchanged saved4194-key tree. Membership
is only a necessary relaxation, not an assertion of actual196 occurrence. -/
theorem saved_prefix_lookups :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [4,2,4]) = some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [4,2,7]) = some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [2,1,2]) = some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [2,1,3]) = some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [1,0,11]) = some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [10,9,1]) = some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [5,4,10]) = none ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [9,9,11]) = some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [4,9,15]) = some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [4,14,15]) = some 0 := by
  decide +kernel

#print axioms overflow_front_drop_bound
#print axioms halving_boundary
#print axioms previous_halving_pair
#print axioms previous_two_halvings
#print axioms saved_prefix_lookups

end Direct196Overflow.AZeroOuterHistory
