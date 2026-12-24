import P196.Actual196NongrowthAdjacency.OuterElevenNinePriorClocks
import P196.Actual196NongrowthAdjacency.OuterElevenSupport
import P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport

/-! Necessary correlated second coefficients along the SAME three-step
physical history ending in(11,9). Existing000 scalar support is consumed.
The new mixed correlations retain the actual high-carry linkage. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenNineSecondCorrelations
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open P196.Actual196NongrowthAdjacency.OuterElevenNinePriorClocks
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def Triples000 (a b c : Nat) : Prop :=
  (a = 4 ∧ b = 9 ∧ c = 9) ∨
  (a = 7 ∧ b = 14 ∧ c = 9) ∨
  (a = 8 ∧ b = 17 ∧ c = 14)

def Triples010 (a b c : Nat) : Prop :=
  (a = 2 ∧ b = 4 ∧ c = 9) ∨
  (a = 6 ∧ b = 13 ∧ c = 9) ∨
  (a = 9 ∧ b = 18 ∧ c = 14)

def Triples100 (a b c : Nat) : Prop :=
  (a = 7 ∧ b = 9 ∧ c = 9) ∨
  (a = 16 ∧ b = 9 ∧ c = 9)

def SecondCases (q : Nat → Nat) (L : Nat) : Prop :=
  let T := iterPairs q L 1
  let R := iterPairs q L 2
  (carry q L = 0 ∧ carry T.2 T.1 = 0 ∧ carry R.2 R.1 = 0 ∧
    Triples000 (q 1) (T.2 1) (R.2 1)) ∨
  (carry q L = 0 ∧ carry T.2 T.1 = 1 ∧ carry R.2 R.1 = 0 ∧
    Triples010 (q 1) (T.2 1) (R.2 1)) ∨
  (carry q L = 1 ∧ carry T.2 T.1 = 0 ∧ carry R.2 R.1 = 0 ∧
    Triples100 (q 1) (T.2 1) (R.2 1))

private theorem nongrowth_second_data (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L) (hg : carry q L = 0)
    (hsmall : q 0 ≤ 8) :
    q 1 ≤ 18 ∧ carry q (L-2) ≤ 1 ∧ carry q (L-1) ≤ 1 ∧
    nextColumns q L 0 = 2 * q 0 + carry q (L-1) ∧
    carry q (L-1) = (q 1 + carry q (L-2)) / 10 ∧
    nextColumns q L 1 = emit (q 1) (carry q (L-2)) := by
  have hi : 1 < L := by omega
  have hlow : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    omega
  have hz : carry q 0 = 0 := rfl
  have houter := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  simp only [Nat.zero_add, Nat.sub_zero, hlow, hg, hz,
    Nat.add_zero, Nat.mul_zero] at houter
  have htr := (folded_carry_transition q L 1 hi ha.2.2.2.1).2
  have hind : L-1-1 = L-2 := by omega
  rw [hind] at htr
  have he := folded_emission_no_overflow q L 1 hi ha.2.2.2.1 hg
  simp only [hind, hlow, Nat.add_zero] at he
  exact ⟨ha.2.2.1 1 hi,
    carry_bounded q L ha.2.2.1 (L-2) (by omega),
    carry_bounded q L ha.2.2.1 (L-1) (by omega),
    houter, htr, he⟩

private theorem growth_second_data (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L) (hg : carry q L = 1) :
    q 1 ≤ 18 ∧ carry q (L-2) ≤ 1 ∧ carry q (L-1) ≤ 1 ∧
    carry q (L-1) = (q 1 + carry q (L-2)) / 10 ∧
    nextColumns q L 1 =
      (q 1 + q 0 / 10) % 10 + (q 0 + carry q (L-1)) % 10 := by
  have hi : 1 < L := by omega
  have hlow : carry q 1 = q 0 / 10 := by simp [carry]
  have hind : L-1-1 = L-2 := by omega
  have ht := (folded_carry_transition q L 1 hi ha.2.2.2.1).2
  rw [hind] at ht
  have hd := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero] at hd
  have he := folded_emission_overflow q L 1 hi hg
  rw [hlow, hd] at he
  exact ⟨ha.2.2.1 1 hi,
    carry_bounded q L ha.2.2.1 (L-2) (by omega),
    carry_bounded q L ha.2.2.1 (L-1) (by omega), ht, he⟩

private theorem last_second_cases (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hg : carry q L = 0) (hq : q 0 = 5)
    (h0 : nextColumns q L 0 = 11)
    (h1 : nextColumns q L 1 = 9) : q 1 = 9 ∨ q 1 = 14 := by
  obtain ⟨ha1, hh, hk, hout, htrans, hemit⟩ :=
    nongrowth_second_data q L ha hL hg (by omega)
  rw [h0, hq] at hout
  have hback : carry q (L-1) = 1 := by omega
  rw [hback] at htrans
  rw [h1] at hemit
  unfold emit at hemit
  omega

private theorem scalar000 (a b c h k j : Nat)
    (hd : ScalarData a b c 9 h k j) : Triples000 a b c := by
  have hs := (scalar_support_iff a b c 9 h k j).mp hd
  unfold Support at hs
  unfold Triples000
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨ha, hb, hc, hz, hh, hk, hj⟩
  all_goals omega

private theorem finite010 :
    ∀ a : Fin 10, ∀ h j : Fin 2,
      (a.val + h.val) / 10 = 0 →
      let b := emit a.val h.val
      let c := (b + 1) % 10 + (14 + (b + j.val) / 10) % 10
      (c = 9 ∨ c = 14) →
      ((a.val = 2 ∧ b = 4 ∧ c = 9) ∨
       (a.val = 6 ∧ b = 13 ∧ c = 9) ∨
       (a.val = 9 ∧ b = 18 ∧ c = 14)) := by
  decide +kernel

private theorem scalar010 (a b c h j : Nat)
    (hh : h ≤ 1) (hj : j ≤ 1)
    (hzero : (a+h)/10 = 0)
    (hb : b = emit a h)
    (hc : c = (b+1)%10 + (14 + (b+j)/10)%10)
    (hcases : c = 9 ∨ c = 14) : Triples010 a b c := by
  have ha : a < 10 := by omega
  subst b
  subst c
  exact finite010 ⟨a, ha⟩ ⟨h, by omega⟩ ⟨j, by omega⟩ hzero hcases

private theorem finite100 :
    ∀ a : Fin 19, ∀ k j : Fin 2,
      let h := (a.val + k.val) / 10
      let b := (a.val + 1) % 10 + (11 + h) % 10
      let c := emit b j.val
      (b + j.val) / 10 = 1 →
      (c = 9 ∨ c = 14) →
      ((a.val = 7 ∧ b = 9 ∧ c = 9) ∨
       (a.val = 16 ∧ b = 9 ∧ c = 9)) := by
  decide +kernel

private theorem scalar100 (a b c k j : Nat)
    (ha : a ≤ 18) (hk : k ≤ 1) (hj : j ≤ 1)
    (hb : b = (a+1)%10 + (11+(a+k)/10)%10)
    (hone : (b+j)/10 = 1) (hc : c = emit b j)
    (hcases : c = 9 ∨ c = 14) : Triples100 a b c := by
  subst b
  subst c
  exact finite100 ⟨a, by omega⟩ ⟨k, by omega⟩ ⟨j, by omega⟩ hone hcases

private theorem fixed000 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (cu : carry q L = 0)
    (ct : carry (OuterElevenSupport.T q L) L = 0)
    (cr : carry (OuterElevenSupport.R q L) L = 0)
    (h0 : OuterElevenSupport.Q q L 0 = 11)
    (h1 : OuterElevenSupport.Q q L 1 = 9) :
    Triples000 (q 1) (OuterElevenSupport.T q L 1)
      (OuterElevenSupport.R q L 1) := by
  obtain ⟨ha1, hb1, hc1, hh, hk, hj, hU, hT, hR0, hR, hQ0, hQ⟩ :=
    OuterElevenSupport.second_column_data q L ha hL cu ct cr h0
  rw [h1] at hQ
  have hd : ScalarData (q 1) (OuterElevenSupport.T q L 1)
      (OuterElevenSupport.R q L 1) 9
      (carry q (L-2)) (carry (OuterElevenSupport.T q L) (L-2))
      (carry (OuterElevenSupport.R q L) (L-2)) :=
    ⟨ha1, hb1, hc1, hh, hk, hj, hU, hT, hR0, hR, hQ0, hQ, by decide⟩
  exact scalar000 _ _ _ _ _ _ hd

/-- The correlations are conditioned on the SAME actual predecessor clock.
The000 case reuses the previously accepted scalar support classification. -/
theorem correlated_second_classification (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (h0 : (iterPairs q L 3).2 0 = 11)
    (h1 : (iterPairs q L 3).2 1 = 9) :
    ((iterPairs q L 2).2 1 = 9 ∨ (iterPairs q L 2).2 1 = 14) ∧
      SecondCases q L := by
  let T := iterPairs q L 1
  let R := iterPairs q L 2
  let Q := iterPairs q L 3
  have haT : Admissible T.1 T.2 := iterPairs_admissible q L 1 ha
  have haR : Admissible R.1 R.2 := iterPairs_admissible q L 2 ha
  obtain ⟨hL, hclock⟩ := three_preceding_clock_classifier q L ha h0 h1
  have hlast : R.2 1 = 9 ∨ R.2 1 = 14 := by
    rcases hclock with hc | hc | hc
    all_goals
      rcases hc with ⟨cu, ct, cr, hu, ht, hr, wt, wr, wq⟩
      exact last_second_cases R.2 R.1 haR (by omega) cr hr h0 h1
  refine ⟨hlast, ?_⟩
  rcases hclock with hc | hc | hc
  · rcases hc with ⟨cu, ct, cr, hu, ht, hr, wt, wr, wq⟩
    have hTf : T.2 = OuterElevenSupport.T q L := rfl
    have hRf : R.2 = OuterElevenSupport.R q L := by
      change nextColumns T.2 T.1 = nextColumns (OuterElevenSupport.T q L) L
      rw [wt, hTf]
    have hQf : Q.2 = OuterElevenSupport.Q q L := by
      change nextColumns R.2 R.1 = nextColumns (OuterElevenSupport.R q L) L
      rw [wr, hRf]
    have hcT : carry (OuterElevenSupport.T q L) L = 0 := by
      simpa only [wt, hTf] using ct
    have hcR : carry (OuterElevenSupport.R q L) L = 0 := by
      simpa only [wr, hRf] using cr
    have hQzero : OuterElevenSupport.Q q L 0 = 11 := by
      have h : Q.2 0 = 11 := h0
      rw [hQf] at h
      exact h
    have hQone : OuterElevenSupport.Q q L 1 = 9 := by
      have h : Q.2 1 = 9 := h1
      rw [hQf] at h
      exact h
    have htrip : Triples000 (q 1) (T.2 1) (R.2 1) := by
      rw [hTf, hRf]
      exact fixed000 q L ha hL cu hcT hcR hQzero hQone
    exact Or.inl ⟨cu, ct, cr, htrip⟩
  · rcases hc with ⟨cu, ct, cr, hu, ht, hr, wt, wr, wq⟩
    obtain ⟨ua, uh2, uh1, uHead, uTrans, uEmit⟩ :=
      nongrowth_second_data q L ha (by omega) cu (by omega)
    change T.2 0 = 2 * q 0 + carry q (L-1) at uHead
    rw [ht, hu] at uHead
    have uBack : carry q (L-1) = 0 := by omega
    rw [uBack] at uTrans
    change T.2 1 = emit (q 1) (carry q (L-2)) at uEmit
    obtain ⟨ta, th2, th1, tTrans, tEmit⟩ :=
      growth_second_data T.2 T.1 haT (by omega) ct
    change R.2 1 = (T.2 1 + T.2 0 / 10) % 10 +
      (T.2 0 + carry T.2 (T.1-1)) % 10 at tEmit
    rw [ht] at tEmit
    change R.2 1 = (T.2 1 + 1) % 10 +
      (14 + carry T.2 (T.1-1)) % 10 at tEmit
    rw [tTrans] at tEmit
    have htrip : Triples010 (q 1) (T.2 1) (R.2 1) :=
      scalar010 _ _ _ _ _ uh2 th2 uTrans.symm uEmit tEmit hlast
    exact Or.inr (Or.inl ⟨cu, ct, cr, htrip⟩)
  · rcases hc with ⟨cu, ct, cr, hu, ht, hr, wt, wr, wq⟩
    obtain ⟨ua, uh2, uh1, uTrans, uEmit⟩ :=
      growth_second_data q L ha (by omega) cu
    change T.2 1 = (q 1 + q 0 / 10) % 10 +
      (q 0 + carry q (L-1)) % 10 at uEmit
    rw [hu] at uEmit
    change T.2 1 = (q 1 + 1) % 10 +
      (11 + carry q (L-1)) % 10 at uEmit
    rw [uTrans] at uEmit
    obtain ⟨ta, th2, th1, tHead, tTrans, tEmit⟩ :=
      nongrowth_second_data T.2 T.1 haT (by omega) ct (by omega)
    change R.2 0 = 2 * T.2 0 + carry T.2 (T.1-1) at tHead
    rw [hr, ht] at tHead
    have tBack : carry T.2 (T.1-1) = 1 := by omega
    rw [tBack] at tTrans
    change R.2 1 = emit (T.2 1) (carry T.2 (T.1-2)) at tEmit
    have htrip : Triples100 (q 1) (T.2 1) (R.2 1) :=
      scalar100 _ _ _ _ _ ua uh2 th2 uEmit tTrans.symm tEmit hlast
    exact Or.inr (Or.inr ⟨cu, ct, cr, htrip⟩)

/-- The same penultimate physical row has second coefficient9 or14,
without any supplied incoming clock. -/
theorem last_predecessor_second_cases (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (h0 : (iterPairs q L 3).2 0 = 11)
    (h1 : (iterPairs q L 3).2 1 = 9) :
    (iterPairs q L 2).2 1 = 9 ∨ (iterPairs q L 2).2 1 = 14 :=
  (correlated_second_classification q L ha h0 h1).1

#print axioms correlated_second_classification
#print axioms last_predecessor_second_cases
end P196.Actual196NongrowthAdjacency.OuterElevenNineSecondCorrelations
