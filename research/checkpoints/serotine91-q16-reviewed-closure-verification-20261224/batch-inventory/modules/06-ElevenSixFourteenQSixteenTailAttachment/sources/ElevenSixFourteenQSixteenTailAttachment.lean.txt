import P196.Direct196Nongrowth.ElevenSixFourteenFutureEleventhExits
import P196.Direct196Nongrowth.Q1127161716NineTailCut

/-! SAME actual Q16 attachment. The complete FutureEleventh conclusion and width
corollary are retained, as is the complete generic tail profile. All new facts
are conclusions about the supplied current row and its deterministic successors.
Source only: original native verification is still pending. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenQSixteenTailAttachment
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem bounded_four_one_cover (q theta phi : Nat)
    (ht : theta ≤ 1) (hp : phi ≤ 1)
    (hc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 9)
    (heq : q = 1+2*theta+phi) : q = 1 ∨ q = 2 ∨ q = 4 := by
  omega

private theorem nine_of_large_cover (q : Nat)
    (hc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 9)
    (hlo : 5 ≤ q) : q = 9 := by
  omega

private theorem positive_cover (q : Nat)
    (hc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 9)
    (hpos : 1 ≤ q) : q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 9 := by
  omega

theorem actual196_q_sixteen_tail_attachment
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
        eta = 1 ∧ theta = 0 ∧ phi = 0 ∧ carry R 11 = 0)) := by
  have hparent := ElevenSixFourteenFutureEleventhExits.actual196_future_eleventh_exits
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  have hwidth := ElevenSixFourteenFutureEleventhExits.actual196_future_eleventh_width
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-11)
  let theta := carry T (L-11)
  let phi := carry R (L-11)
  refine ⟨hparent,hwidth,?_⟩
  intro h16
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  change Q 5 = 16 at h16
  change carry u L = 0 at hcU
  change carry T L = 0 at hcT
  change carry R L = 0 at hcR
  change carry Q L = 1 at hcQ
  change carry S (L+1) = 0 at hcS
  change carry Z (L+1) = 0 at hcZ
  have hhigh : Q 5 = 16 ∨ Q 5 = 17 := Or.inl h16
  have hL21 : 21 ≤ L := (hwidth hhigh).1
  obtain ⟨_hu6,_hUB7,_hT6,_hTB7,hR6,hRB7⟩ :=
    hparent.1.1.1.1.2.2.2.1 h16
  obtain ⟨_hL11,_hu7,_hT7,hR7,_hUB8,_hTB8,hRB8,_hUL8,_hTL8⟩ :=
    hparent.1.1.1.2 hhigh
  obtain ⟨_hL12,_hu8,_hT8,hR8,_hUB9,_hTB9,hRB9,_hUL9,_hTL9⟩ :=
    hparent.1.1.2 hhigh
  obtain ⟨_hL16,_hu9,_hT9,hR9,_hUB10,_hTB10,hRB10,_hUL10,_hTL10⟩ :=
    hparent.1.2 hhigh
  change R 6 = 9 at hR6
  change R 7 = 9 at hR7
  change R 8 = 9 at hR8
  change R 9 = 9 at hR9
  change carry R (L-7) = 0 at hRB7
  change carry R (L-8) = Q 5 - 16 at hRB8
  change carry R (L-9) = Q 5 - 16 at hRB9
  change carry R (L-10) = Q 5 - 16 at hRB10
  have hRB8Zero : carry R (L-8) = 0 := by rw [hRB8,h16]
  have hRB9Zero : carry R (L-9) = 0 := by rw [hRB9,h16]
  have hRB10Zero : carry R (L-10) = 0 := by rw [hRB10,h16]
  have hsix := ElevenSixFourteenSixthCoupling.actual196_six_fourteen_future_sixth
    t d L hd hL hp hcU hcT hcR
  obtain ⟨hhead,_hUB6,_hUB5,_hTL5,_hTL6,_hTB5,_hRL5,hRL6,_hRB5,
    _hT5,_hR5,_hQ5,_hTB6,_hRB6,_hLower,_hUpper⟩ := hsix
  change carry R 6 = 1 at hRL6
  change [Q 0,Q 1,Q 2,Q 3,Q 4] = [11,2,7,16,17] at hhead
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have wU : nextWidth u L = L := by simp [nextWidth,hcU]
  have wT : nextWidth T L = L := by simp [nextWidth,hcT]
  have wR : nextWidth R L = L := by simp [nextWidth,hcR]
  have wQ : nextWidth Q L = L+1 := by simp [nextWidth,hcQ]
  have wS : nextWidth S (L+1) = L+1 := by simp [nextWidth,hcS]
  have wZ : nextWidth Z (L+1) = L+1 := by simp [nextWidth,hcZ]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hQ : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hR
  have hRL7 : carry R 7 = 1 := by
    change (R 6 + carry R 6) / 10 = 1
    rw [hR6,hRL6]
  have hRL8 : carry R 8 = 1 := by
    change (R 7 + carry R 7) / 10 = 1
    rw [hR7,hRL7]
  have hRL9 : carry R 9 = 1 := by
    change (R 8 + carry R 8) / 10 = 1
    rw [hR8,hRL8]
  have hRL10 : carry R 10 = 1 := by
    change (R 9 + carry R 9) / 10 = 1
    rw [hR9,hRL9]
  have hQ6 : Q 6 = 9 := by
    have h := folded_emission_no_overflow R L 6 (by omega) hR.2.2.2.1 hcR
    have hi : L-1-6 = L-7 := by omega
    rw [hi] at h
    change Q 6 = (R 6 + carry R 6) % 10 +
      (R 6 + carry R (L-7)) % 10 at h
    simpa only [hR6,hRL6,hRB7] using h
  have hQ7 : Q 7 = 9 := by
    have h := folded_emission_no_overflow R L 7 (by omega) hR.2.2.2.1 hcR
    have hi : L-1-7 = L-8 := by omega
    rw [hi] at h
    change Q 7 = (R 7 + carry R 7) % 10 +
      (R 7 + carry R (L-8)) % 10 at h
    simpa only [hR7,hRL7,hRB8Zero] using h
  have hQ8 : Q 8 = 9 := by
    have h := folded_emission_no_overflow R L 8 (by omega) hR.2.2.2.1 hcR
    have hi : L-1-8 = L-9 := by omega
    rw [hi] at h
    change Q 8 = (R 8 + carry R 8) % 10 +
      (R 8 + carry R (L-9)) % 10 at h
    simpa only [hR8,hRL8,hRB9Zero] using h
  have hQ9 : Q 9 = 9 := by
    have h := folded_emission_no_overflow R L 9 (by omega) hR.2.2.2.1 hcR
    have hi : L-1-9 = L-10 := by omega
    rw [hi] at h
    change Q 9 = (R 9 + carry R 9) % 10 +
      (R 9 + carry R (L-10)) % 10 at h
    simpa only [hR9,hRL9,hRB10Zero] using h
  have hQ0 := congrArg (fun w : List Nat => w.getD 0 0) hhead
  change Q 0 = 11 at hQ0
  have hQ1 := congrArg (fun w : List Nat => w.getD 1 0) hhead
  change Q 1 = 2 at hQ1
  have hQ2 := congrArg (fun w : List Nat => w.getD 2 0) hhead
  change Q 2 = 7 at hQ2
  have hQ3 := congrArg (fun w : List Nat => w.getD 3 0) hhead
  change Q 3 = 16 at hQ3
  have hQ4 := congrArg (fun w : List Nat => w.getD 4 0) hhead
  change Q 4 = 17 at hQ4
  have hprefix : [Q 0,Q 1,Q 2,Q 3,Q 4,Q 5,Q 6,Q 7,Q 8,Q 9] =
      [11,2,7,16,17,16,9,9,9,9] := by
    rw [hQ0,hQ1,hQ2,hQ3,hQ4,h16,hQ6,hQ7,hQ8,hQ9]
  have hphysical :=
    Q1127161716NineTailCut.growth_two_nongrowths_nine_tail_cut
      Q L hQ (by omega) hcQ hcS hcZ hprefix
  have hstate : iterPairs u L 6 = (L+1,W) := by
    change iterPairs T (nextWidth u L) 5 = (L+1,W)
    rw [wU]
    change iterPairs R (nextWidth T L) 4 = (L+1,W)
    rw [wT]
    change iterPairs Q (nextWidth R L) 3 = (L+1,W)
    rw [wR]
    change iterPairs S (nextWidth Q L) 2 = (L+1,W)
    rw [wQ]
    change iterPairs Z (nextWidth S (L+1)) 1 = (L+1,W)
    rw [wS]
    change (nextWidth Z (L+1),W) = (L+1,W)
    rw [wZ]
  obtain ⟨e,he,hr⟩ := iterPairs_representation (orbit 196 t) d u L 6 hd
    (fun _ _ => rfl)
  rw [hstate] at he hr
  change Canonical (orbit (orbit 196 t) 6) e (L+1) at he
  change (∀ i, i < L+1 → columnSum e (L+1) i = W i) at hr
  have hpal6 : Palindrome (step (orbit (orbit 196 t) 6)) := by
    change Palindrome (orbit (orbit 196 t) 7)
    simpa only [LychrelCertificates.orbit_add] using hpal
  have hpalValue : Palindrome (step (value e (L+1))) := by
    rw [he.2.2.2]
    exact hpal6
  have hcriterion :=
    (step_palindrome_iff e (L+1) he.1 he.2.1 he.2.2.1).mp hpalValue
  have hsmall : ∀ i, i < L+1 → W i ≤ 9 := by
    rcases hcriterion with hordinary | hexceptional
    · intro i hi
      have h := hordinary i hi
      rw [hr i hi] at h
      exact h
    · have houter := hexceptional.1
      rw [hr 0 (by omega)] at houter
      have hW0 : W 0 = 9 := hphysical.1
      omega
  have hTailFull := hphysical.2 hsmall
  have hTailSaved := hTailFull
  obtain ⟨_hQB6,_hSB7,_hZB7,_hQB10,_hSB10,_hZB10,hQCases,
    _hQTwo,_hQFour,_hQNine⟩ := hTailFull
  obtain ⟨_hL18,hGeneric,_hBack10,_hFiveImpliesQ16,_hFourImpliesQ16,_hSeventeen⟩ :=
    hparent.2 hhigh
  obtain ⟨hEta,hTheta,hPhi,hCasesU,hNine,hFour0,hFour1,hFive⟩ := hGeneric
  change eta ≤ 1 at hEta
  change theta ≤ 1 at hTheta
  change phi ≤ 1 at hPhi
  change u 10 = 4 ∨ u 10 = 5 ∨ u 10 = 9 at hCasesU
  have he10 := next_column_no_overflow R L 10 (by omega) hR.2.2.2.1 hcR
  have hi10 : L-1-10 = L-11 := by omega
  rw [hi10] at he10
  change Q 10 + 10*(carry R 11+carry R (L-10)) =
    2*R 10+carry R 10+phi at he10
  rw [hRB10Zero,hRL10] at he10
  have hBalance : Q 10 + 10*carry R 11 = 2*R 10+1+phi := by omega
  have hNineQ : u 10 = 9 → Q 10 = 9 := by
    intro h9
    obtain ⟨_heta0,_hT10,_htheta,hR10,hEq,_hUL11,_hTL11⟩ := hNine h9
    change R 10 = 9 at hR10
    change carry R (L-10) = phi at hEq
    have hphi0 : phi = 0 := by omega
    have hRL11 : carry R 11 = 1 := by
      change (R 10 + carry R 10) / 10 = 1
      rw [hR10,hRL10]
    have h := hBalance
    rw [hR10,hRL11,hphi0] at h
    omega
  have hFourZeroQ : u 10 = 4 → eta = 0 → Q 10 = 9 := by
    intro h4 heta0
    obtain ⟨_hT10,hR10,_htheta,hEq,_hUL11,_hTL11⟩ := hFour0 h4 heta0
    change R 10 = 9 at hR10
    change carry R (L-10) = phi at hEq
    have hphi0 : phi = 0 := by omega
    have hRL11 : carry R 11 = 1 := by
      change (R 10 + carry R 10) / 10 = 1
      rw [hR10,hRL10]
    have h := hBalance
    rw [hR10,hRL11,hphi0] at h
    omega
  have hFourOneQ : u 10 = 4 → eta = 1 →
      Q 10 = 1+2*theta+phi ∧ (Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4) := by
    intro h4 heta1
    obtain ⟨_hT10,hR10,_hBack,_hUL11,_hTL11⟩ := hFour1 h4 heta1
    change R 10 = theta at hR10
    have hR10le : R 10 ≤ 1 := by omega
    have hRL11 : carry R 11 = 0 := by
      change (R 10 + carry R 10) / 10 = 0
      rw [hRL10]
      omega
    have h := hBalance
    rw [hRL11,hR10] at h
    have heq : Q 10 = 1+2*theta+phi := by omega
    exact ⟨heq,bounded_four_one_cover (Q 10) theta phi hTheta hPhi hQCases heq⟩
  have hFiveQ : u 10 = 5 →
      Q 10 = 9 ∧ T 10 = 12 ∧ R 10 = 4 ∧
      eta = 1 ∧ theta = 0 ∧ phi = 0 ∧ carry R 11 = 0 := by
    intro h5
    obtain ⟨hT10,hR10,hR10le,_hBack,_hUL11,_hTL11⟩ := hFive h5
    change T 10 = 11+eta at hT10
    change R 10 = 2+2*eta+theta at hR10
    change R 10 ≤ 5 at hR10le
    have hR10lo : 2 ≤ R 10 := by omega
    have hRL11 : carry R 11 = 0 := by
      change (R 10 + carry R 10) / 10 = 0
      rw [hRL10]
      omega
    have heq := hBalance
    rw [hRL11] at heq
    have hQlo : 5 ≤ Q 10 := by omega
    have hQ9 : Q 10 = 9 := nine_of_large_cover (Q 10) hQCases hQlo
    have hR4 : R 10 = 4 := by omega
    have hphi0 : phi = 0 := by omega
    have heta1 : eta = 1 := by omega
    have htheta0 : theta = 0 := by omega
    have hT12 : T 10 = 12 := by omega
    exact ⟨hQ9,hT12,hR4,heta1,htheta0,hphi0,hRL11⟩
  have hQPositive : 1 ≤ Q 10 := by
    rcases hCasesU with h4 | h5 | h9
    · by_cases heta0 : eta = 0
      · have h := hFourZeroQ h4 heta0
        omega
      · have heta1 : eta = 1 := by omega
        have h := (hFourOneQ h4 heta1).1
        omega
    · have h := (hFiveQ h5).1
      omega
    · have h := hNineQ h9
      omega
  have hQRefined : Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4 ∨ Q 10 = 9 :=
    positive_cover (Q 10) hQCases hQPositive
  exact ⟨⟨hphysical.1,hsmall,hTailSaved⟩,hQPositive,hQRefined,
    hNineQ,hFourZeroQ,hFourOneQ,hFiveQ⟩

#print axioms actual196_q_sixteen_tail_attachment
end P196.Direct196Nongrowth.ElevenSixFourteenQSixteenTailAttachment
