import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Exact three-column image constraints after the outer folded value one.
The source width is at least three. The constructive converse uses width
eight, and the actual196 wrapper retains the supplied canonical row.
No occurrence of an allowed prefix on orbit196 is asserted. -/

def AllowedTail (j k : Nat) : Prop :=
  j ≤ 10 ∧ k ≤ 18 ∧ (j = 0 → 9 ≤ k) ∧
    (0 < j → j ≤ k + 2 ∧ k ≤ j + 9)

private theorem nongrowing_outer_scalar
    (x y : Nat) (hx : 0 < x)
    (hback : (x + y) / 10 = 0)
    (hout : x % 10 + (x + y) % 10 = 1) : False := by
  omega

private theorem growing_outer_one_scalar
    (x a : Nat) (hx : 0 < x) (ha : a ≤ 1)
    (hout : 1 + 10 * a = x + 1) : x = 10 ∧ a = 1 := by
  omega

private theorem nongrowing_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hng : carry p L = 0) (hzero : nextColumns p L 0 = 1) : False := by
  have hc0 : carry p 0 = 0 := rfl
  have hback := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2
  have hback' : (p 0 + carry p (L - 1)) / 10 = 0 := by
    simpa only [Nat.sub_zero, hng] using hback.symm
  have he := folded_emission_no_overflow p L 0 ha.1 ha.2.2.2.1 hng
  have hout : p 0 % 10 + (p 0 + carry p (L - 1)) % 10 = 1 := by
    simpa only [Nat.sub_zero, hc0, Nat.add_zero] using he.symm.trans hzero
  exact nongrowing_outer_scalar (p 0) (carry p (L - 1)) ha.2.1 hback' hout


private theorem tail_scalar_certificate :
    ∀ x : Fin 19, ∀ b c : Fin 2, ∀ r : Fin 10,
      (x.val + c.val) / 10 = b.val →
      AllowedTail ((x.val + 1) % 10 + b.val)
        (r.val + (x.val + c.val) % 10) := by
  unfold AllowedTail
  decide

private theorem tail_scalar
    (x y b c : Nat) (hx : x ≤ 18)
    (hb : b ≤ 1) (hc : c ≤ 1)
    (hback1 : (x + c) / 10 = b) :
    AllowedTail ((x + 1) % 10 + b)
      ((y + (x + 1) / 10) % 10 + (x + c) % 10) := by
  have hr : (y + (x + 1) / 10) % 10 < 10 :=
    Nat.mod_lt _ (by decide)
  exact tail_scalar_certificate ⟨x, by omega⟩ ⟨b, by omega⟩
    ⟨c, by omega⟩ ⟨(y + (x + 1) / 10) % 10, hr⟩ hback1

private theorem growing_tail_constraints
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 3 ≤ L) (hg : carry p L = 1)
    (hzero : nextColumns p L 0 = 1) :
    AllowedTail (nextColumns p L 1) (nextColumns p L 2) := by
  have hfirst := carry_bounded p L ha.2.2.1 1 (by omega)
  have houter := next_column_overflow_outer p L ha.1 hg
  rw [hzero] at houter
  obtain ⟨hpzero, hlowone⟩ :=
    growing_outer_one_scalar (p 0) (carry p 1) ha.2.1 hfirst houter
  have hlast : L - 1 < L := by omega
  have hinner : L - 2 < L := by omega
  have hb := carry_bounded p L ha.2.2.1 (L - 1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hindex1 : L - 1 - 1 = L - 2 := by omega
  have hsymzero : p (L - 1) = p 0 := by
    simpa only [Nat.sub_zero] using (ha.2.2.2.1 0 ha.1).symm
  have hsymone : p (L - 2) = p 1 := by
    simpa only [hindex1] using (ha.2.2.2.1 1 (by omega)).symm
  have hextone :
      extended p L (L - 1) = (10 + carry p (L - 1)) % 10 := by
    simp only [extended, if_pos hlast, output, hsymzero, hpzero]
  have hexttwo :
      extended p L (L - 2) = (p 1 + carry p (L - 2)) % 10 := by
    simp only [extended, if_pos hinner, output, hsymone]
  have hmod : (10 + carry p (L - 1)) % 10 = carry p (L - 1) := by omega
  have hl2 : carry p 2 = (p 1 + 1) / 10 := by
    change (p 1 + carry p 1) / 10 = (p 1 + 1) / 10
    rw [hlowone]
  have heone := folded_emission_overflow p L 1 (by omega) hg
  rw [hlowone, hextone, hmod] at heone
  have hetwo := folded_emission_overflow p L 2 (by omega) hg
  rw [hl2, hexttwo] at hetwo
  have hback1 := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).2
  have hback1' : (p 1 + carry p (L - 2)) / 10 = carry p (L - 1) := by
    simpa only [hindex1] using hback1.symm
  have hs := tail_scalar (p 1) (p 2) (carry p (L - 1))
    (carry p (L - 2)) (ha.2.2.1 1 (by omega)) hb hc hback1'
  simpa only [heone, hetwo] using hs

/-- Necessary inequalities for every admissible predecessor emitting outer one. -/
theorem outer_one_tail_constraints (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 3 ≤ L) (hzero : nextColumns p L 0 = 1) :
    (nextColumns p L 1) ≤ 10 ∧ (nextColumns p L 2) ≤ 18 ∧ ((nextColumns p L 1) = 0 → 9 ≤ (nextColumns p L 2)) ∧
      (0 < (nextColumns p L 1) → (nextColumns p L 1) ≤ (nextColumns p L 2) + 2 ∧ (nextColumns p L 2) ≤ (nextColumns p L 1) + 9) := by
  have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
  by_cases hng : carry p L = 0
  · exact False.elim (nongrowing_impossible p L ha hng hzero)
  · have hg : carry p L = 1 := by omega
    exact growing_tail_constraints p L ha hL hg hzero

private def witnessParameters (j k : Nat) : Nat × Nat × Nat :=
  if j = 0 then (9, if k = 9 then 9 else k - 10, 0)
  else if j = 1 then (0, if k = 10 then 9 else k, if k = 10 then 18 else 0)
  else if k = j - 2 then (j + 8, 9, 0)
  else if k ≤ j + 7 then (j + 8, k + 1 - j, 0)
  else if k = j + 8 then (j + 8, 18, 0)
  else (j - 1, 9, 18)

private def witnessColumns (j k : Nat) : Nat → Nat :=
  let v := witnessParameters j k
  fun i => ([10, v.1, v.2.1, v.2.2, v.2.2, v.2.1, v.1, 10] : List Nat).getD i 0

private theorem witness_certificate :
    ∀ j k : Fin 19, AllowedTail j.val k.val →
      0 < witnessColumns j.val k.val 0 ∧
      (∀ i : Fin 8,
        witnessColumns j.val k.val i.val ≤ 18 ∧
        witnessColumns j.val k.val i.val = witnessColumns j.val k.val (7 - i.val)) ∧
      nextWidth (witnessColumns j.val k.val) 8 = 9 ∧
      nextColumns (witnessColumns j.val k.val) 8 0 = 1 ∧
      nextColumns (witnessColumns j.val k.val) 8 1 = j.val ∧
      nextColumns (witnessColumns j.val k.val) 8 2 = k.val := by
  unfold AllowedTail
  decide

/-- Every permitted tail has a positive canonical numeric predecessor of width eight. -/
theorem allowed_tail_numeric_realization (j k : Nat) (hr : j ≤ 10 ∧ k ≤ 18 ∧ (j = 0 → 9 ≤ k) ∧
      (0 < j → j ≤ k + 2 ∧ k ≤ j + 9)) :
    ∃ n : Nat, ∃ d e : Nat → Nat,
      0 < n ∧ Canonical n d 8 ∧ Canonical (step n) e 9 ∧
      columnSum e 9 0 = 1 ∧ columnSum e 9 1 = j ∧ columnSum e 9 2 = k := by
  have hj : j < 19 := by have := hr.1; omega
  have hk : k < 19 := by have := hr.2.1; omega
  have hf := witness_certificate ⟨j, hj⟩ ⟨k, hk⟩ hr
  have ha : Admissible 8 (witnessColumns j k) := by
    refine ⟨by decide, hf.1, ?_, ?_, ?_⟩
    · intro i hi
      exact (hf.2.1 ⟨i, hi⟩).1
    · intro i hi
      exact (hf.2.1 ⟨i, hi⟩).2
    · intro i hi he
      omega
  obtain ⟨n, d, hn, hcan, hcols⟩ := valid_word_realizable (witnessColumns j k) 8
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  obtain ⟨e, he, hnext⟩ := representation_next n d (witnessColumns j k) 8 hcan hcols
  rw [hf.2.2.1] at he hnext
  refine ⟨n, d, e, hn, hcan, he, ?_, ?_, ?_⟩
  · exact (hnext 0 (by decide)).trans hf.2.2.2.1
  · exact (hnext 1 (by decide)).trans hf.2.2.2.2.1
  · exact (hnext 2 (by decide)).trans hf.2.2.2.2.2

private theorem same_canonical_columns
    (n : Nat) (d e : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (he : Canonical n e L) :
    ∀ i : Nat, i < L → columnSum d L i = columnSum e L i := by
  have heq := value_injective d e L hd.2.1 he.2.1
    (hd.2.2.2.trans he.2.2.2.symm)
  intro i hi
  have hm : L - 1 - i < L := by omega
  simp only [columnSum, reflected, heq i hi, heq (L - 1 - i) hm]


/-- The same necessary tail language holds on the supplied actual196 canonical row. -/
theorem actual196_outer_one_tail_constraints (t : Nat) (d : Nat → Nat) (W : Nat)
    (hc : Canonical (orbit 196 t) d W) (hW : 4 ≤ W)
    (hzero : columnSum d W 0 = 1) :
    (columnSum d W 1) ≤ 10 ∧ (columnSum d W 2) ≤ 18 ∧ ((columnSum d W 1) = 0 → 9 ≤ (columnSum d W 2)) ∧
      (0 < (columnSum d W 1) → (columnSum d W 1) ≤ (columnSum d W 2) + 2 ∧ (columnSum d W 2) ≤ (columnSum d W 1) + 9) := by
  cases t with
  | zero =>
    have hlength := DecimalQuantitativeMass.decimalLength_of_canonical 196 d W hc
    obtain ⟨e, L, he, _, hupp⟩ := DecimalWidthGrowth.numeric196_width_bounds 0
    have hlength' := DecimalQuantitativeMass.decimalLength_of_canonical 196 e L he
    omega
  | succ t =>
    have hpos := DecimalDigits.orbit_positive 196 (by decide) t
    obtain ⟨e, L, hprev⟩ := canonical_exists (orbit 196 t) hpos
    let p : Nat → Nat := columnSum e L
    have ha : Admissible L p :=
      NormalizationBridge.canonical_admissible (orbit 196 t) e L hprev
    obtain ⟨f, hf, hcols⟩ :=
      representation_next (orbit 196 t) e p L hprev (fun _ _ => rfl)
    have hcur : Canonical (step (orbit 196 t)) d W := hc
    have hwidth : W = nextWidth p L :=
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 t)) d W hcur).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 t)) f (nextWidth p L) hf)
    subst W
    have hmax : nextWidth p L ≤ L + 1 := by
      unfold nextWidth
      split <;> omega
    have hL : 3 ≤ L := by omega
    have hz : nextColumns p L 0 = 1 := by
      have hfit : 0 < nextWidth p L := by omega
      have heq := same_canonical_columns (step (orbit 196 t)) d f
        (nextWidth p L) hcur hf 0 hfit
      exact (hcols 0 hfit).symm.trans (heq.symm.trans hzero)
    have hout1 : columnSum d (nextWidth p L) 1 = nextColumns p L 1 := by
      have hfit : 1 < nextWidth p L := by omega
      exact (same_canonical_columns (step (orbit 196 t)) d f
        (nextWidth p L) hcur hf 1 hfit).trans (hcols 1 hfit)
    have hout2 : columnSum d (nextWidth p L) 2 = nextColumns p L 2 := by
      have hfit : 2 < nextWidth p L := by omega
      exact (same_canonical_columns (step (orbit 196 t)) d f
        (nextWidth p L) hcur hf 2 hfit).trans (hcols 2 hfit)
    rw [hout1, hout2]
    exact outer_one_tail_constraints p L ha hL hz

/-- The [1,10] case rules out every third coefficient below eight. -/
theorem actual196_one_ten_third_at_least_eight
    (t : Nat) (d : Nat → Nat) (W : Nat)
    (hc : Canonical (orbit 196 t) d W) (hW : 4 ≤ W)
    (hzero : columnSum d W 0 = 1) (hone : columnSum d W 1 = 10) :
    8 ≤ columnSum d W 2 := by
  have hr := actual196_outer_one_tail_constraints t d W hc hW hzero
  have hpos : 0 < columnSum d W 1 := by omega
  have hlow := (hr.2.2.2 hpos).1
  omega

#print axioms P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage.outer_one_tail_constraints
#print axioms P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage.allowed_tail_numeric_realization
#print axioms P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage.actual196_outer_one_tail_constraints
#print axioms P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage.actual196_one_ten_third_at_least_eight

end P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage
