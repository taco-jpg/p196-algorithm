import P196.Prefix10176.FifthChain7114
import P196.Prefix10176.RemainingPredecessorFourth

/-! SOURCE_ONLY_UNCOMPILED. One shared A -> B -> C -> D -> E -> F -> Q
physical history, with explicit L>=5 for every fifth physical index.
The three earlier head branches are supplied, not reproved. Fifth and
accepted earlier fourth tables provide the input cases. No predecessor
before A, realizability, or all-time exclusion is asserted. Outside all
currently active native gates. -/

namespace P196.Prefix10176.SparseSeventeenAncestry

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem b9_sparse
    (S X b : Nat)
    (_hSle : S ≤ 18) (_hb : b ≤ 1)
    (_hQuot : 0 = (S + b) / 10)
    (_hEmit : X = S % 10 + 9)
    (_hXcases : X = 14 ∨ X = 16) :
    (S = 5 ∧ X = 14) ∨ (S = 7 ∧ X = 16) := by
  have hSsmall : S ≤ 9 := by omega
  rcases _hXcases with hX14 | hX16
  · left
    exact ⟨by omega, hX14⟩
  · right
    exact ⟨by omega, hX16⟩

private theorem b18_sparse
    (S X b e : Nat)
    (_hSle : S ≤ 18) (_hb : b ≤ 1) (_he : e ≤ 1)
    (_hQuot : e = (S + b) / 10)
    (_hEmit : X = (S + 1) % 10 + (18 + e) % 10)
    (_hXcases : X = 14 ∨ X = 16) :
    (S = 5 ∧ X = 14 ∧ e = 0) ∨
      (S = 7 ∧ X = 16 ∧ e = 0) ∨
      (S = 14 ∧ X = 14 ∧ e = 1) ∨
      (S = 16 ∧ X = 16 ∧ e = 1) := by
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases heCases with he0 | he1
  · rcases _hXcases with hX14 | hX16
    · left
      exact ⟨by omega, hX14, he0⟩
    · right
      left
      exact ⟨by omega, hX16, he0⟩
  · rcases _hXcases with hX14 | hX16
    · right
      right
      left
      exact ⟨by omega, hX14, he1⟩
    · right
      right
      right
      exact ⟨by omega, hX16, he1⟩

private theorem a639_low_sparse
    (T S a : Nat)
    (_hTle : T ≤ 18) (_ha : a ≤ 1)
    (_hQuot : 1 = (T + a) / 10)
    (_hEmit : S = T % 10 + (T + a) % 10)
    (_hScases : S = 5 ∨ S = 7) :
    (T = 12 ∧ S = 5 ∧ a = 1) ∨
      (T = 13 ∧ S = 7 ∧ a = 1) := by
  rcases _hScases with hS5 | hS7
  · left
    exact ⟨by omega, hS5, by omega⟩
  · right
    exact ⟨by omega, hS7, by omega⟩

private theorem a639_high_sparse
    (T S a : Nat)
    (_hTle : T ≤ 18) (_ha : a ≤ 1)
    (_hQuot : 1 = (T + a) / 10)
    (_hEmit : S = (T + 1) % 10 + (T + a) % 10)
    (_hScases : S = 5 ∨ S = 7) :
    (T = 12 ∧ S = 5 ∧ a = 0) ∨
      (T = 13 ∧ S = 7 ∧ a = 0) := by
  rcases _hScases with hS5 | hS7
  · left
    exact ⟨by omega, hS5, by omega⟩
  · right
    exact ⟨by omega, hS7, by omega⟩

private theorem a6314_sparse
    (T S a : Nat)
    (_hTle : T ≤ 18) (_ha : a ≤ 1)
    (_hQuot : 0 = (T + a) / 10)
    (_hEmit : S = (T + 1) % 10 + (T + a) % 10)
    (_hScases : S = 5 ∨ S = 7) :
    (T = 2 ∧ S = 5 ∧ a = 0) ∨
      (T = 3 ∧ S = 7 ∧ a = 0) := by
  rcases _hScases with hS5 | hS7
  · left
    exact ⟨by omega, hS5, by omega⟩
  · right
    exact ⟨by omega, hS7, by omega⟩

private theorem a689_sparse
    (T S a : Nat)
    (_hTle : T ≤ 18) (_ha : a ≤ 1)
    (_hQuot : 0 = (T + a) / 10)
    (_hEmit : S = T % 10 + (T + a) % 10)
    (_hScases : S = 5 ∨ S = 7 ∨ S = 14 ∨ S = 16) :
    (T = 2 ∧ S = 5 ∧ a = 1) ∨
      (T = 3 ∧ S = 7 ∧ a = 1) ∨
      (T = 7 ∧ S = 14 ∧ a = 0) ∨
      (T = 8 ∧ S = 16 ∧ a = 0) := by
  rcases _hScases with hS5 | hS7 | hS14 | hS16
  · left
    exact ⟨by omega, hS5, by omega⟩
  · right
    left
    exact ⟨by omega, hS7, by omega⟩
  · right
    right
    left
    exact ⟨by omega, hS14, by omega⟩
  · right
    right
    right
    exact ⟨by omega, hS16, by omega⟩


theorem physical_sparse_ancestor_fifth_cases
    (A B C D E F Q : Nat → Nat) (L : Nat)
    (hL : 5 ≤ L) (haA : Admissible L A)
    (hAB : PhysicalStep A B L L)
    (hBC : PhysicalStep B C L (L + 1))
    (hCD : PhysicalStep C D (L + 1) (L + 1))
    (hDE : PhysicalStep D E (L + 1) (L + 1))
    (hEF : PhysicalStep E F (L + 1) (L + 2))
    (hFQ : PhysicalStep F Q (L + 2) (L + 2))
    (hzA : carry A L = 0) (hgB : carry B L = 1)
    (hzC : carry C (L + 1) = 0) (hzD : carry D (L + 1) = 0)
    (hgE : carry E (L + 1) = 1) (hzF : carry F (L + 2) = 0)
    (hHeads :
      ((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 9) ∧ (B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9)) ∨
      ((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 14) ∧ (B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9)) ∨
      ((A 0 = 6 ∧ A 1 = 8 ∧ A 2 = 9) ∧ (B 0 = 12 ∧ B 1 = 16 ∧ B 2 = 18)))
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hEp : E 0 = 14 ∧ E 1 = 3 ∧ E 2 = 9)
    (hFp : F 0 = 5 ∧ F 1 = 8 ∧ F 2 = 13)
    (hQp : Q 0 = 10 ∧ Q 1 = 17 ∧ Q 2 = 6)
    (hC3 : C 3 = 18) (hQ3 : Q 3 = 17) :
    (((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 9) ∧
       (B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9) ∧
       B 3 = 9 ∧ carry B (L - 4) = 0 ∧ carry A (L - 4) = 1 ∧
       ((A 3 = 9 ∧ carry A (L - 5) = 1) ∨
        (A 3 = 14 ∧ carry A (L - 5) = 0)) ∧
       ((A 4 = 12 ∧ B 4 = 5 ∧ C 4 = 14) ∨
        (A 4 = 13 ∧ B 4 = 7 ∧ C 4 = 16))) ∨
     ((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 14) ∧
       (B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9) ∧
       A 3 = 14 ∧ B 3 = 9 ∧ carry A (L - 4) = 0 ∧
       carry A (L - 5) = 0 ∧ carry B (L - 4) = 0 ∧
       ((A 4 = 2 ∧ B 4 = 5 ∧ C 4 = 14) ∨
        (A 4 = 3 ∧ B 4 = 7 ∧ C 4 = 16))) ∨
     ((A 0 = 6 ∧ A 1 = 8 ∧ A 2 = 9) ∧
       (B 0 = 12 ∧ B 1 = 16 ∧ B 2 = 18) ∧
       A 3 = 9 ∧ B 3 = 18 ∧ carry A (L - 4) = 0 ∧
       ((A 4 = 2 ∧ B 4 = 5 ∧ C 4 = 14 ∧
           carry A (L - 5) = 1 ∧ carry B (L - 4) = 0) ∨
        (A 4 = 3 ∧ B 4 = 7 ∧ C 4 = 16 ∧
           carry A (L - 5) = 1 ∧ carry B (L - 4) = 0) ∨
        (A 4 = 7 ∧ B 4 = 14 ∧ C 4 = 14 ∧
           carry A (L - 5) = 0 ∧ carry B (L - 4) = 1) ∨
        (A 4 = 8 ∧ B 4 = 16 ∧ C 4 = 16 ∧
           carry A (L - 5) = 0 ∧ carry B (L - 4) = 1)))) := by
  have haB := physical_step_admissible A B L L haA hAB
  have haC := physical_step_admissible B C L (L + 1) haB hBC
  have hQset : Q 3 = 8 ∨ Q 3 = 9 ∨ Q 3 = 17 ∨ Q 3 = 18 :=
    Or.inr (Or.inr (Or.inl hQ3))
  have hFifth := P196.Prefix10176.FifthChain7114.physical_fifth_chain_correlations
    C D E F Q (L + 1) (by omega) haC hCD hDE hEF hFQ
    hzC hzD hgE hzF hCp hDp hEp hFp hQp hQset
  have hCsparse : C 4 = 14 ∨ C 4 = 16 := by
    rcases hFifth.2 with ⟨hc16, _⟩ | ⟨_, hq8, _⟩ | ⟨_, hq9, _⟩ |
      ⟨_, _, hs⟩ | ⟨_, hq18, _⟩
    · omega
    · omega
    · omega
    · exact hs
    · omega
  have hA4le := haA.2.2.1 4 (by omega)
  have hB4le := haB.2.2.1 4 (by omega)
  have hA5le := carry_bounded A L haA.2.2.1 (L - 5) (by omega)
  have hB5le := carry_bounded B L haB.2.2.1 (L - 5) (by omega)
  have hBcutle := carry_bounded B L haB.2.2.1 (L - 4) (by omega)
  have hi4 : L - 1 - 3 = L - 4 := by omega
  have hi5 : L - 1 - 4 = L - 5 := by omega
  have hAB4 : B 4 = (A 4 + carry A 4) % 10 +
      (A 4 + carry A (L - 5)) % 10 := by
    simpa only [hi5] using physical_nongrowth A B L L 4 hAB haA hzA (by omega)
  have hBC4 : C 4 = (B 4 + carry B 4) % 10 +
      (B 3 + carry B (L - 4)) % 10 := by
    have he := physical_growth_shifted B C L (L + 1) 3 hBC haB hgB (by omega)
    change C 4 = (B 4 + carry B 4) % 10 + (B 3 + carry B (L - 1 - 3)) % 10 at he
    simpa only [hi4] using he
  have htA : carry A (L - 4) = (A 4 + carry A (L - 5)) / 10 := by
    simpa only [hi5] using (local_facts A L 4 haA (by omega)).high_eq
  have htB : carry B (L - 4) = (B 4 + carry B (L - 5)) / 10 := by
    simpa only [hi5] using (local_facts B L 4 haB (by omega)).high_eq
  have hB1279 : (B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9) →
      B 3 = 9 ∧ carry B (L - 4) = 0 ∧
        ((B 4 = 5 ∧ C 4 = 14) ∨ (B 4 = 7 ∧ C 4 = 16)) := by
    intro hBp
    have hg := P196.Prefix10176.GrowingPredecessorFourth.physical_growth_fourth_cases
      B C L (by omega) haB hBC hgB hBp hCp (by omega)
    have hB3 : B 3 = 9 := by
      have he := hg.2.2.1
      omega
    have hBcut : carry B (L - 4) = 0 := hg.2.2.2.2 hB3
    have hBlow3 : carry B 3 = 0 := by simp [carry, hBp.1, hBp.2.1, hBp.2.2]
    have hBlow4 : carry B 4 = 0 := by
      change (B 3 + carry B 3) / 10 = 0
      rw [hB3, hBlow3]
    have he : C 4 = B 4 % 10 + 9 := by
      simpa [hBlow4, hB3, hBcut] using hBC4
    have hq : 0 = (B 4 + carry B (L - 5)) / 10 := by
      simpa only [hBcut] using htB
    exact ⟨hB3, hBcut,
      b9_sparse (B 4) (C 4) (carry B (L - 5)) hB4le hB5le hq he hCsparse⟩
  rcases hHeads with ⟨hAp, hBp⟩ | ⟨hAp, hBp⟩ | ⟨hAp, hBp⟩
  · obtain ⟨hB3, hBcut, hBpairs⟩ := hB1279 hBp
    have hS : B 4 = 5 ∨ B 4 = 7 := by
      rcases hBpairs with ⟨h5, _⟩ | ⟨h7, _⟩
      · exact Or.inl h5
      · exact Or.inr h7
    have hOld := P196.Prefix10176.GrowingPredecessorFourth.physical_nongrowth_growth_fourth_cases
      A B C L (by omega) haA hAB hBC hzA hgB hAp hBp hCp (by omega)
    have hAbranches : (A 3 = 9 ∧ carry A (L - 4) = 1) ∨
        (A 3 = 14 ∧ carry A (L - 4) = 1) := by
      rcases hOld.2 with ⟨_, _, hc16, _⟩ | ⟨_, _, hc17, _⟩ |
        ⟨ha9, _, _, hin⟩ | ⟨ha14, _, _, hin⟩
      · omega
      · omega
      · exact Or.inl ⟨ha9, hin⟩
      · exact Or.inr ⟨ha14, hin⟩
    have hAlow3 : carry A 3 = 0 := by simp [carry, hAp.1, hAp.2.1, hAp.2.2]
    rcases hAbranches with ⟨hA3, hAcut⟩ | ⟨hA3, hAcut⟩
    · have hAlow4 : carry A 4 = 0 := by
        change (A 3 + carry A 3) / 10 = 0
        rw [hA3, hAlow3]
      have he : B 4 = A 4 % 10 + (A 4 + carry A (L - 5)) % 10 := by
        simpa [hAlow4] using hAB4
      have hq : 1 = (A 4 + carry A (L - 5)) / 10 := by
        simpa only [hAcut] using htA
      have hm := a639_low_sparse (A 4) (B 4) (carry A (L - 5))
        hA4le hA5le hq he hS
      have hAin5 : carry A (L - 5) = 1 := by
        rcases hm with ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;> exact hi
      have hTriples : (A 4 = 12 ∧ B 4 = 5 ∧ C 4 = 14) ∨
          (A 4 = 13 ∧ B 4 = 7 ∧ C 4 = 16) := by
        rcases hm with ⟨ha12, hb5, _⟩ | ⟨ha13, hb7, _⟩
        · left
          refine ⟨ha12, hb5, ?_⟩
          rcases hBpairs with ⟨_, hc14⟩ | ⟨hb7', _⟩
          · exact hc14
          · omega
        · right
          refine ⟨ha13, hb7, ?_⟩
          rcases hBpairs with ⟨hb5', _⟩ | ⟨_, hc16⟩
          · omega
          · exact hc16
      left
      refine ⟨hAp, hBp, hB3, hBcut, hAcut, ?_, hTriples⟩
      exact Or.inl ⟨hA3, hAin5⟩
    · have hAlow4 : carry A 4 = 1 := by
        change (A 3 + carry A 3) / 10 = 1
        rw [hA3, hAlow3]
      have he : B 4 = (A 4 + 1) % 10 + (A 4 + carry A (L - 5)) % 10 := by
        simpa [hAlow4] using hAB4
      have hq : 1 = (A 4 + carry A (L - 5)) / 10 := by
        simpa only [hAcut] using htA
      have hm := a639_high_sparse (A 4) (B 4) (carry A (L - 5))
        hA4le hA5le hq he hS
      have hAin5 : carry A (L - 5) = 0 := by
        rcases hm with ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;> exact hi
      have hTriples : (A 4 = 12 ∧ B 4 = 5 ∧ C 4 = 14) ∨
          (A 4 = 13 ∧ B 4 = 7 ∧ C 4 = 16) := by
        rcases hm with ⟨ha12, hb5, _⟩ | ⟨ha13, hb7, _⟩
        · left
          refine ⟨ha12, hb5, ?_⟩
          rcases hBpairs with ⟨_, hc14⟩ | ⟨hb7', _⟩
          · exact hc14
          · omega
        · right
          refine ⟨ha13, hb7, ?_⟩
          rcases hBpairs with ⟨hb5', _⟩ | ⟨_, hc16⟩
          · omega
          · exact hc16
      left
      refine ⟨hAp, hBp, hB3, hBcut, hAcut, ?_, hTriples⟩
      exact Or.inr ⟨hA3, hAin5⟩
  · obtain ⟨hB3, hBcut, hBpairs⟩ := hB1279 hBp
    have hS : B 4 = 5 ∨ B 4 = 7 := by
      rcases hBpairs with ⟨h5, _⟩ | ⟨h7, _⟩
      · exact Or.inl h5
      · exact Or.inr h7
    have hOld := P196.Prefix10176.RemainingPredecessorFourth.physical_6314_predecessor_fourth_cases
      A B C L (by omega) haA hAB hBC hzA hgB hAp hBp hCp (by omega)
    obtain ⟨hA3, hAcut⟩ : A 3 = 14 ∧ carry A (L - 4) = 0 := by
      rcases hOld.2 with ⟨_, _, hc16, _⟩ | ⟨_, _, hc17, _⟩ | ⟨ha14, _, _, hin⟩
      · omega
      · omega
      · exact ⟨ha14, hin⟩
    have hAlow3 : carry A 3 = 1 := by simp [carry, hAp.1, hAp.2.1, hAp.2.2]
    have hAlow4 : carry A 4 = 1 := by
      change (A 3 + carry A 3) / 10 = 1
      rw [hA3, hAlow3]
    have he : B 4 = (A 4 + 1) % 10 + (A 4 + carry A (L - 5)) % 10 := by
      simpa only [hAlow4] using hAB4
    have hq : 0 = (A 4 + carry A (L - 5)) / 10 := by
      simpa only [hAcut] using htA
    have hm := a6314_sparse (A 4) (B 4) (carry A (L - 5)) hA4le hA5le hq he hS
    have hAin5 : carry A (L - 5) = 0 := by
      rcases hm with ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;> exact hi
    have hTriples : (A 4 = 2 ∧ B 4 = 5 ∧ C 4 = 14) ∨
        (A 4 = 3 ∧ B 4 = 7 ∧ C 4 = 16) := by
      rcases hm with ⟨ha2, hb5, _⟩ | ⟨ha3, hb7, _⟩
      · left
        refine ⟨ha2, hb5, ?_⟩
        rcases hBpairs with ⟨_, hc14⟩ | ⟨hb7', _⟩
        · exact hc14
        · omega
      · right
        refine ⟨ha3, hb7, ?_⟩
        rcases hBpairs with ⟨hb5', _⟩ | ⟨_, hc16⟩
        · omega
        · exact hc16
    right
    left
    exact ⟨hAp, hBp, hA3, hB3, hAcut, hAin5, hBcut, hTriples⟩
  · have hOld := P196.Prefix10176.RemainingPredecessorFourth.physical_689_predecessor_fourth_cases
      A B C L (by omega) haA hAB hBC hzA hgB hAp hBp hCp (by omega)
    obtain ⟨_haBack3, _haSmall, _hbBack2, hBlow3, _hCemit, hAcases⟩ := hOld
    obtain ⟨hA3, hB3, hAcut⟩ : A 3 = 9 ∧ B 3 = 18 ∧ carry A (L - 4) = 0 := by
      rcases hAcases with ⟨_, _, hc16, _, _⟩ | ⟨_, _, hc17, _, _⟩ |
        ⟨_, _, hc16, _, _⟩ | ⟨_, _, hc17, _, _⟩ | ⟨ha9, hb18, _, hin, _⟩
      · omega
      · omega
      · omega
      · omega
      · exact ⟨ha9, hb18, hin⟩
    have hBlow4 : carry B 4 = 1 := by
      change (B 3 + carry B 3) / 10 = 1
      rw [hB3, hBlow3]
    have heB : C 4 = (B 4 + 1) % 10 + (18 + carry B (L - 4)) % 10 := by
      simpa only [hBlow4, hB3] using hBC4
    have hBmap := b18_sparse (B 4) (C 4) (carry B (L - 5)) (carry B (L - 4))
      hB4le hB5le hBcutle htB heB hCsparse
    have hS : B 4 = 5 ∨ B 4 = 7 ∨ B 4 = 14 ∨ B 4 = 16 := by
      rcases hBmap with ⟨h5, _, _⟩ | ⟨h7, _, _⟩ | ⟨h14, _, _⟩ | ⟨h16, _, _⟩
      · exact Or.inl h5
      · exact Or.inr (Or.inl h7)
      · exact Or.inr (Or.inr (Or.inl h14))
      · exact Or.inr (Or.inr (Or.inr h16))
    have hAlow3 : carry A 3 = 0 := by simp [carry, hAp.1, hAp.2.1, hAp.2.2]
    have hAlow4 : carry A 4 = 0 := by
      change (A 3 + carry A 3) / 10 = 0
      rw [hA3, hAlow3]
    have heA : B 4 = A 4 % 10 + (A 4 + carry A (L - 5)) % 10 := by
      simpa [hAlow4] using hAB4
    have hqA : 0 = (A 4 + carry A (L - 5)) / 10 := by
      simpa only [hAcut] using htA
    have hAmap := a689_sparse (A 4) (B 4) (carry A (L - 5)) hA4le hA5le hqA heA hS
    right
    right
    refine ⟨hAp, hBp, hA3, hB3, hAcut, ?_⟩
    rcases hAmap with ⟨ha2, hb5, hai1⟩ | ⟨ha3, hb7, hai1⟩ |
      ⟨ha7, hb14, hai0⟩ | ⟨ha8, hb16, hai0⟩
    · left
      rcases hBmap with ⟨hb5', hc14, hbi0⟩ | ⟨hb7', hc16, hbi0⟩ |
        ⟨hb14', hc14, hbi1⟩ | ⟨hb16', hc16, hbi1⟩
      · exact ⟨ha2, hb5, hc14, hai1, hbi0⟩
      · omega
      · omega
      · omega
    · right
      left
      rcases hBmap with ⟨hb5', hc14, hbi0⟩ | ⟨hb7', hc16, hbi0⟩ |
        ⟨hb14', hc14, hbi1⟩ | ⟨hb16', hc16, hbi1⟩
      · omega
      · exact ⟨ha3, hb7, hc16, hai1, hbi0⟩
      · omega
      · omega
    · right
      right
      left
      rcases hBmap with ⟨hb5', hc14, hbi0⟩ | ⟨hb7', hc16, hbi0⟩ |
        ⟨hb14', hc14, hbi1⟩ | ⟨hb16', hc16, hbi1⟩
      · omega
      · omega
      · exact ⟨ha7, hb14, hc14, hai0, hbi1⟩
      · omega
    · right
      right
      right
      rcases hBmap with ⟨hb5', hc14, hbi0⟩ | ⟨hb7', hc16, hbi0⟩ |
        ⟨hb14', hc14, hbi1⟩ | ⟨hb16', hc16, hbi1⟩
      · omega
      · omega
      · omega
      · exact ⟨ha8, hb16, hc16, hai0, hbi1⟩

#print axioms physical_sparse_ancestor_fifth_cases

end P196.Prefix10176.SparseSeventeenAncestry
