import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenTailAttachment
import P196.Direct196Nongrowth.Q1127161716NineTailStep
import P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveExit

/-! Exact Q16 coefficient-five continuation on the SAME actual current row.
The complete attachment parent and arbitrary-index Q tail profile are retained.
The next actual coefficient is ten, with correlated cases and universal
statements for the SAME canonical predecessor rows. Source-only until the
original strict compilation, same-object replay and full imported audit. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveContinuation
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem five_next_scalar
    (x eta theta phi a b q : Nat)
    (he : eta ≤ 1) (ht : theta ≤ 1) (hp : phi ≤ 1)
    (hUBack : 1 = (x+eta)/10)
    (hT : a = x%10+(x+eta)%10)
    (hTBack : 0 = (a+theta)/10)
    (hR : b = (a+1)%10+(a+theta)%10)
    (hRBack : 0 = (b+phi)/10)
    (hQ : q = b%10+(b+phi)%10)
    (hCases : q=0 ∨ q=1 ∨ q=2 ∨ q=4 ∨ q=9) :
    x=10 ∧ (q=2 ∨ q=4 ∨ q=9) ∧
    ((eta=0 ∧ a=0 ∧ phi=0 ∧ b=1+theta ∧ q=2+2*theta ∧
        (q=2 ∨ q=4)) ∨
     (eta=1 ∧ theta=1 ∧ phi=1 ∧ a=1 ∧ b=4 ∧ q=9)) := by
  have haBound : a ≤ 9 := by omega
  have hbBound : b ≤ 9 := by omega
  have hqBound : q ≤ 9 := by omega
  have hQLinear : q = 2*b+phi := by omega
  have hbSmall : b ≤ 4 := by omega
  have haNotNine : a ≠ 9 := by
    intro haNine
    have hthetaZero : theta = 0 := by omega
    have hbNine : b = 9 := by omega
    omega
  have haSmall : a ≤ 8 := by omega
  have hRLinear : b = 2*a+1+theta := by omega
  have haOne : a ≤ 1 := by omega
  have hxNotNine : x ≠ 9 := by
    intro hxNine
    have hetaOne : eta = 1 := by omega
    have haNine : a = 9 := by omega
    omega
  have hxTen : 10 ≤ x := by omega
  have hTLinear : a+20 = 2*x+eta := by omega
  have hx10 : x = 10 := by omega
  have haEta : a = eta := by omega
  have hProfile :
      (eta=0 ∧ a=0 ∧ phi=0 ∧ b=1+theta ∧ q=2+2*theta ∧
        (q=2 ∨ q=4)) ∨
      (eta=1 ∧ theta=1 ∧ phi=1 ∧ a=1 ∧ b=4 ∧ q=9) := by
    by_cases heZero : eta = 0
    · have haZero : a = 0 := by omega
      have hbEq : b = 1+theta := by omega
      have hqEq : q = 2+2*theta+phi := by omega
      have hpZero : phi = 0 := by omega
      have hqFinal : q = 2+2*theta := by omega
      exact Or.inl ⟨heZero,haZero,hpZero,hbEq,hqFinal,by omega⟩
    · have heOne : eta = 1 := by omega
      have haOneEq : a = 1 := by omega
      have hbEq : b = 3+theta := by omega
      have hqEq : q = 6+2*theta+phi := by omega
      have htOne : theta = 1 := by omega
      have hpOne : phi = 1 := by omega
      have hbFour : b = 4 := by omega
      have hqNine : q = 9 := by omega
      exact Or.inr ⟨heOne,htOne,hpOne,haOneEq,hbFour,hqNine⟩
  have hqRefined : q=2 ∨ q=4 ∨ q=9 := by
    rcases hProfile with hzero | hone
    · exact Or.elim hzero.2.2.2.2.2 (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr hone.2.2.2.2.2)
  exact ⟨hx10,hqRefined,hProfile⟩

private theorem physical_five_next
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 11 < L)
    (hcU : carry u L = 0)
    (hcT : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hUL11 : carry u 11 = 0) (hUB11 : carry u (L-11) = 1)
    (hTL11 : carry (nextColumns u L) 11 = 1)
    (hTB11 : carry (nextColumns u L) (L-11) = 0)
    (hRL11 : carry (nextColumns (nextColumns u L) L) 11 = 0)
    (hRB11 : carry (nextColumns (nextColumns u L) L) (L-11) = 0)
    (hQCases :
      nextColumns (nextColumns (nextColumns u L) L) L 11 = 0 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 11 = 1 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 11 = 2 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 11 = 4 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 11 = 9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let eta := carry u (L-12)
    let theta := carry T (L-12)
    let phi := carry R (L-12)
    u 11 = 10 ∧ (Q 11 = 2 ∨ Q 11 = 4 ∨ Q 11 = 9) ∧
    carry u 12 = 1 ∧ carry T 12 = 0 ∧ carry R 12 = 0 ∧
    ((eta = 0 ∧ T 11 = 0 ∧ phi = 0 ∧ R 11 = 1+theta ∧
        Q 11 = 2+2*theta ∧ (Q 11 = 2 ∨ Q 11 = 4)) ∨
     (eta = 1 ∧ theta = 1 ∧ phi = 1 ∧ T 11 = 1 ∧ R 11 = 4 ∧ Q 11 = 9)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have htNG : carry T L = 0 := hcT
  have hrNG : carry R L = 0 := hcR
  have hTL : carry T 11 = 1 := hTL11
  have hTB : carry T (L-11) = 0 := hTB11
  have hRL : carry R 11 = 0 := hRL11
  have hRB : carry R (L-11) = 0 := hRB11
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hcU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,htNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-12) (Nat.sub_le L 12)
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-12) (Nat.sub_le L 12)
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-12) (Nat.sub_le L 12)
  have hi : L-1-11 = L-12 := by omega
  have hUBack := (folded_carry_transition u L 11 hL hu.2.2.2.1).2
  rw [hi] at hUBack
  change carry u (L-11) = (u 11+carry u (L-12))/10 at hUBack
  rw [hUB11] at hUBack
  have hTBack := (folded_carry_transition T L 11 hL hTAdm.2.2.2.1).2
  rw [hi] at hTBack
  change carry T (L-11) = (T 11+carry T (L-12))/10 at hTBack
  rw [hTB] at hTBack
  have hRBack := (folded_carry_transition R L 11 hL hRAdm.2.2.2.1).2
  rw [hi] at hRBack
  change carry R (L-11) = (R 11+carry R (L-12))/10 at hRBack
  rw [hRB] at hRBack
  have hT := folded_emission_no_overflow u L 11 hL hu.2.2.2.1 hcU
  rw [hi] at hT
  change T 11 = (u 11+carry u 11)%10+(u 11+carry u (L-12))%10 at hT
  rw [hUL11,Nat.add_zero] at hT
  have hR := folded_emission_no_overflow T L 11 hL hTAdm.2.2.2.1 htNG
  rw [hi] at hR
  change R 11 = (T 11+carry T 11)%10+(T 11+carry T (L-12))%10 at hR
  rw [hTL] at hR
  have hQ := folded_emission_no_overflow R L 11 hL hRAdm.2.2.2.1 hrNG
  rw [hi] at hQ
  change Q 11 = (R 11+carry R 11)%10+(R 11+carry R (L-12))%10 at hQ
  rw [hRL,Nat.add_zero] at hQ
  obtain ⟨hU11,hCases,hProfile⟩ := five_next_scalar
    (u 11) (carry u (L-12)) (carry T (L-12)) (carry R (L-12))
    (T 11) (R 11) (Q 11) hEta hTheta hPhi hUBack hT hTBack hR hRBack hQ hQCases
  have hTBound : T 11 ≤ 1 := by
    rcases hProfile with hzero | hone
    · have h := hzero.2.1
      omega
    · have h := hone.2.2.2.1
      omega
  have hRBound : R 11 ≤ 4 := by
    rcases hProfile with hzero | hone
    · have h := hzero.2.2.2.1
      omega
    · have h := hone.2.2.2.2.1
      omega
  have hUL12 : carry u 12 = 1 := by
    change (u 11+carry u 11)/10 = 1
    rw [hU11,hUL11]
  have hTL12 : carry T 12 = 0 := by
    change (T 11+carry T 11)/10 = 0
    rw [hTL]
    omega
  have hRL12 : carry R 12 = 0 := by
    change (R 11+carry R 11)/10 = 0
    rw [hRL,Nat.add_zero]
    omega
  exact ⟨hU11,hCases,hUL12,hTL12,hRL12,hProfile⟩

theorem actual196_q_sixteen_five_next
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (nextColumns (columnSum d L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1)
    (hcS : carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1) = 0)
    (hcZ : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+7))) :
    (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let eta := carry u (L-11)
    let theta := carry T (L-11)
    let phi := carry R (L-11)
    (
    ((((10 ≤ L ∧ (Q 5 = 15 ∨ Q 5 = 16 ∨ Q 5 = 17) ∧
    (u 6 = 1 ∨ u 6 = 2 ∨ u 6 = 3 ∨ u 6 = 9) ∧
    (Q 5 = 16 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 0) ∧
    (Q 5 = 17 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 1)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      11 ≤ L ∧ u 7 = 9 ∧ T 7 = 9 ∧ R 7 = 9 ∧
      carry u (L-8) = 0 ∧ carry T (L-8) = 1 ∧
      carry R (L-8) = Q 5 - 16 ∧
      carry u 8 = 1 ∧ carry T 8 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      12 ≤ L ∧ u 8 = 9 ∧ T 8 = 9 ∧ R 8 = 9 ∧
      carry u (L-9) = 0 ∧ carry T (L-9) = 1 ∧
      carry R (L-9) = Q 5 - 16 ∧
      carry u 9 = 1 ∧ carry T 9 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      16 ≤ L ∧ u 9 = 9 ∧ T 9 = 9 ∧ R 9 = 9 ∧
      carry u (L-10) = 0 ∧ carry T (L-10) = 1 ∧
      carry R (L-10) = Q 5 - 16 ∧
      carry u 10 = 1 ∧ carry T 10 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      18 ≤ L ∧ (eta ≤ 1 ∧ theta ≤ 1 ∧ phi ≤ 1 ∧
    (u 10 = 4 ∨ u 10 = 5 ∨ u 10 = 9) ∧
    (u 10 = 9 →
      eta = 0 ∧ T 10 = 9 ∧ theta = 1 ∧ R 10 = 9 ∧
      carry R (L-10) = phi ∧ carry u 11 = 1 ∧ carry T 11 = 0) ∧
    (u 10 = 4 → eta = 0 →
      T 10 = 9 ∧ R 10 = 9 ∧ theta = 1 ∧ carry R (L-10) = phi ∧
      carry u 11 = 0 ∧ carry T 11 = 0) ∧
    (u 10 = 4 → eta = 1 →
      T 10 = 10 ∧ R 10 = theta ∧ carry R (L-10) = 0 ∧
      carry u 11 = 0 ∧ carry T 11 = 1) ∧
    (u 10 = 5 →
      T 10 = 11+eta ∧ R 10 = 2+2*eta+theta ∧ R 10 ≤ 5 ∧
      carry R (L-10) = 0 ∧ carry u 11 = 0 ∧ carry T 11 = 1)) ∧
      carry R (L-10) = Q 5 - 16 ∧
      (u 10 = 5 → Q 5 = 16) ∧
      (u 10 = 4 → eta = 1 → Q 5 = 16) ∧
      (Q 5 = 17 →
        eta = 0 ∧ theta = 1 ∧ phi = 1 ∧ T 10 = 9 ∧ R 10 = 9 ∧
        carry T 11 = 0 ∧
        ((u 10 = 4 ∧ carry u 11 = 0) ∨ (u 10 = 9 ∧ carry u 11 = 1))))
    ) ∧
    (Q 5 = 16 ∨ Q 5 = 17 → 21 ≤ L ∧ (Q 5 = 17 → 23 ≤ L)) ∧
    (Q 5 = 16 →
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      let W := nextColumns Z (L+1)
      (
    W 0 = 9 ∧ (∀ i, i < L+1 → W i ≤ 9) ∧
      carry Q (L-6) = 0 ∧ carry S (L+1-7) = 1 ∧ carry Z (L+1-7) = 0 ∧
      carry Q (L-10) = 0 ∧ carry S (L+1-10) = 1 ∧ carry Z (L+1-10) = 0 ∧
      (Q 10 = 0 ∨ Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4 ∨ Q 10 = 9) ∧
      (Q 10 = 2 → carry S (L+1-11) = 0 ∧ carry Z (L+1-11) = 0) ∧
      (Q 10 = 4 → carry S (L+1-11) = 1 ∧ carry Z (L+1-11) = 0) ∧
      (Q 10 = 9 → carry Q (L-11) = 0 ∧ carry S (L+1-11) = 1 ∧
        carry Z (L+1-11) = 0 ∧ S 10 = 9 ∧ Z 10 = 9 ∧ W 10 = 9 ∧
        carry Q 11 = 1 ∧ carry S 11 = 0 ∧ carry Z 11 = 1)
      ) ∧
      1 ≤ Q 10 ∧ (Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4 ∨ Q 10 = 9) ∧
      (u 10 = 9 → Q 10 = 9) ∧
      (u 10 = 4 → eta = 0 → Q 10 = 9) ∧
      (u 10 = 4 → eta = 1 →
        Q 10 = 1+2*theta+phi ∧ (Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4)) ∧
      (u 10 = 5 →
        Q 10 = 9 ∧ T 10 = 12 ∧ R 10 = 4 ∧
        eta = 1 ∧ theta = 0 ∧ phi = 0 ∧ carry R 11 = 0))
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    let eta := carry u (L-12)
    let theta := carry T (L-12)
    let phi := carry R (L-12)
    (
    (Q 11 = 0 ∨ Q 11 = 1 ∨ Q 11 = 2 ∨ Q 11 = 4 ∨ Q 11 = 9) ∧
    (Q 11 = 2 → carry S (L+1-(11+1)) = 0 ∧ carry Z (L+1-(11+1)) = 0) ∧
    (Q 11 = 4 → carry S (L+1-(11+1)) = 1 ∧ carry Z (L+1-(11+1)) = 0) ∧
    (Q 11 = 9 → carry Q (L-(11+1)) = 0 ∧ carry S (L+1-(11+1)) = 1 ∧
      carry Z (L+1-(11+1)) = 0 ∧ S 11 = 9 ∧ Z 11 = 9 ∧ W 11 = 9 ∧
      carry Q (11+1) = 1 ∧ carry S (11+1) = 0 ∧ carry Z (11+1) = 1)
    ) ∧ (
    u 11 = 10 ∧ (Q 11 = 2 ∨ Q 11 = 4 ∨ Q 11 = 9) ∧
    carry u 12 = 1 ∧ carry T 12 = 0 ∧ carry R 12 = 0 ∧
    ((eta = 0 ∧ T 11 = 0 ∧ phi = 0 ∧ R 11 = 1+theta ∧
        Q 11 = 2+2*theta ∧ (Q 11 = 2 ∨ Q 11 = 4)) ∨
     (eta = 1 ∧ theta = 1 ∧ phi = 1 ∧ T 11 = 1 ∧ R 11 = 4 ∧ Q 11 = 9))
    ) ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      columnSum f F 11 = 4 ∧ columnSum a A 11 = 14 ∧ columnSum e E 11 = 4)
    ) := by
  have hparent := ElevenSixFourteenQSixteenTailAttachment.actual196_q_sixteen_tail_attachment
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  refine ⟨hparent,?_⟩
  dsimp only
  intro h16 hU10
  change Q 5 = 16 at h16
  change u 10 = 5 at hU10
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  change carry u L = 0 at hcU
  change carry T L = 0 at hcT
  change carry R L = 0 at hcR
  change carry Q L = 1 at hcQ
  change carry S (L+1) = 0 at hcS
  change carry Z (L+1) = 0 at hcZ
  have hhigh : Q 5 = 16 ∨ Q 5 = 17 := Or.inl h16
  have hFuture := hparent.1
  have hL21 : 21 ≤ L := (hparent.2.1 hhigh).1
  have hU6 : u 6 = 9 := (hFuture.1.1.1.1.2.2.2.1 h16).1
  have hU7 : u 7 = 9 := (hFuture.1.1.1.2 hhigh).2.1
  have hU8 : u 8 = 9 := (hFuture.1.1.2 hhigh).2.1
  have hU9 : u 9 = 9 := (hFuture.1.2 hhigh).2.1
  have hAttach := hparent.2.2 h16
  obtain ⟨hGeneric,_hPos,_hQ10Cases,_hNineU,_hFour0,_hFour1,hFive⟩ := hAttach
  obtain ⟨hQ10,hT10,_hR10,hUB11,hTB11,hRB11,hRL11⟩ := hFive hU10
  change Q 10 = 9 at hQ10
  change T 10 = 12 at hT10
  change carry u (L-11) = 1 at hUB11
  change carry T (L-11) = 0 at hTB11
  change carry R (L-11) = 0 at hRB11
  change carry R 11 = 0 at hRL11
  obtain ⟨_hW0,hSmall,_hQB6,_hSB7,_hZB7,hQB10,_hSB10,_hZB10,
    _hCases10,_hTwo10,_hFour10,hNine10⟩ := hGeneric
  obtain ⟨hQB11,hSB11,hZB11,_hS10,_hZ10,_hW10,hQL11,hSL11,hZL11⟩ :=
    hNine10 hQ10
  change carry Q (L-10) = 0 at hQB10
  change carry Q (L-11) = 0 at hQB11
  change carry S (L+1-11) = 1 at hSB11
  change carry Z (L+1-11) = 0 at hZB11
  change carry Q 11 = 1 at hQL11
  change carry S 11 = 0 at hSL11
  change carry Z 11 = 1 at hZL11
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have wU : nextWidth u L = L := by simp [nextWidth,hcU]
  have wT : nextWidth T L = L := by simp [nextWidth,hcT]
  have wR : nextWidth R L = L := by simp [nextWidth,hcR]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hQ : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hR
  have huLow10Bound := carry_bounded u L hu.2.2.1 10 (by omega)
  have hTLow10Bound := carry_bounded T L hT.2.2.1 10 (by omega)
  have hUL11 : carry u 11 = 0 := by
    change (u 10+carry u 10)/10 = 0
    rw [hU10]
    omega
  have hTL11 : carry T 11 = 1 := by
    change (T 10+carry T 10)/10 = 1
    rw [hT10]
    omega
  have hSmall11 : W 11 ≤ 9 := hSmall 11 (by omega)
  have hStep := Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step
    Q L 11 hQ (by decide) (by omega) hcQ hcS hcZ
    hQ10 hQL11 hQB10 hQB11 hSL11 hSB11 hZL11 hZB11 hSmall11
  have hActual := physical_five_next u L hu (by omega) hcU hcT hcR
    hUL11 hUB11 hTL11 hTB11 hRL11 hRB11 hStep.1
  refine ⟨hStep,hActual,?_⟩
  intro f a e F A E hf ha he
  have hIncoming := ElevenSixFourteenIncomingFiveExit.actual196_same_predecessors_five_exit
    t f a e d F A E L hf ha he hd hL hp hU6 hU7 hU8 hU9
  have hExit := hIncoming.2 hU10
  obtain ⟨_hF12,_ha9,_hf8,_hf9,_hf10,_ha10,_he10,_hfLow10,_hfLow11,
    _hfBack10,_hfBack11,_haLow10,_haLow11,_haBack10,_haBack11,
    _heLow10,_heLow11,he11,_hf11Bound,ha11,_hu11,_hLower,_hUpper,hCond⟩ := hExit
  have hU11 : columnSum d L 11 = 10 := hActual.1
  obtain ⟨_heSmall,_hfSmall,_heBackZero,huRelation,_heLower⟩ := hCond (by omega)
  have heFour : columnSum e E 11 = 4 := by omega
  have hfFour : columnSum f F 11 = 4 := by omega
  have haFourteen : columnSum a A 11 = 14 := by
    rw [hfFour] at ha11
    omega
  exact ⟨hfFour,haFourteen,heFour⟩

#print axioms actual196_q_sixteen_five_next
end P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveContinuation
