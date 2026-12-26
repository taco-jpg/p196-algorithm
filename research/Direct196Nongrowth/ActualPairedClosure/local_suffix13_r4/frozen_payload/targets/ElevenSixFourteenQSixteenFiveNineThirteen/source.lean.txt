import P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveNineThirteen

/-! Actual future-index13 transport; entire incoming predecessor statement retained. Source-only until original native verification. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineThirteen
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem physical_right_one_nine
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hUL : carry u i = 1) (hUB : carry u (L-i) = 0)
    (hTL : carry (nextColumns u L) i = 0)
    (hTB : carry (nextColumns u L) (L-i) = 1)
    (hRL : carry (nextColumns (nextColumns u L) L) i = 0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i) = 1)
    (hui : u i ≤ 5 ∨ u i = 9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (u i = 4 ∨ u i = 9) ∧
    carry u (L-(i+1)) = 0 ∧ T i = 9 ∧ carry T (L-(i+1)) = 1 ∧
    R i = 9 ∧ carry R (L-(i+1)) = 1 ∧ Q i = 9 ∧
    carry T (i+1) = 0 ∧ carry R (i+1) = 0 ∧
    ((u i = 4 ∧ carry u (i+1) = 0) ∨
     (u i = 9 ∧ carry u (i+1) = 1)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hRight : carry R (L-i) = 1 := hRB
  have hRLow : carry R i = 0 := hRL
  have hRNG : carry R L = 0 := hR0
  have hTNG : carry T L = 0 := hT0
  have htransport :=
    ElevenSixFourteenReflectedExitTransport.physical_reflected_five_nine_transport
      u L i hu hi hU0 hT0 hUL hUB hTL hTB hui
  obtain ⟨hEtaBound,_hThetaBound,_hPhiBound,hCases,hNine,hFourZero,hFourOne,hFive⟩ :=
    htransport
  have hCasesFinal : u i = 4 ∨ u i = 9 := by
    rcases hCases with h4 | h5 | h9
    · exact Or.inl h4
    · have hz : carry R (L-i) = 0 := (hFive h5).2.2.2.1
      omega
    · exact Or.inr h9
  have hmain :
      carry u (L-(i+1)) = 0 ∧ T i = 9 ∧ carry T (L-(i+1)) = 1 ∧
      R i = 9 ∧ carry R (L-(i+1)) = 1 ∧ carry T (i+1) = 0 ∧
      ((u i = 4 ∧ carry u (i+1) = 0) ∨
       (u i = 9 ∧ carry u (i+1) = 1)) := by
    rcases hCasesFinal with h4 | h9
    · have hEtaZero : carry u (L-(i+1)) = 0 := by
        by_cases hz : carry u (L-(i+1)) = 0
        · exact hz
        · have heOne : carry u (L-(i+1)) = 1 := by omega
          have hrZero : carry R (L-i) = 0 := (hFourOne h4 heOne).2.2.1
          omega
      obtain ⟨hT9,hR9,hThetaOne,hBackEq,hULNext,hTLNext⟩ := hFourZero h4 hEtaZero
      change carry R (L-i) = carry R (L-(i+1)) at hBackEq
      have hPhiOne : carry R (L-(i+1)) = 1 := by omega
      exact ⟨hEtaZero,hT9,hThetaOne,hR9,hPhiOne,hTLNext,Or.inl ⟨h4,hULNext⟩⟩
    · obtain ⟨hEtaZero,hT9,hThetaOne,hR9,hBackEq,hULNext,hTLNext⟩ := hNine h9
      change carry R (L-i) = carry R (L-(i+1)) at hBackEq
      have hPhiOne : carry R (L-(i+1)) = 1 := by omega
      exact ⟨hEtaZero,hT9,hThetaOne,hR9,hPhiOne,hTLNext,Or.inr ⟨h9,hULNext⟩⟩
  obtain ⟨hEtaZero,hT9,hThetaOne,hR9,hPhiOne,hTLNext,hUCases⟩ := hmain
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hemit := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  have hind : L-1-i = L-(i+1) := by omega
  rw [hind] at hemit
  change Q i = (R i+carry R i)%10+(R i+carry R (L-(i+1)))%10 at hemit
  rw [hR9,hRLow,hPhiOne] at hemit
  have hQ9 : Q i = 9 := hemit
  have hRLNext : carry R (i+1) = 0 := by
    change (R i+carry R i)/10 = 0
    rw [hR9,hRLow]
  exact ⟨hCasesFinal,hEtaZero,hT9,hThetaOne,hR9,hPhiOne,hQ9,hTLNext,hRLNext,hUCases⟩

theorem actual196_q_sixteen_five_nine_thirteen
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
    (
    (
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
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 9 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    (
    u 12 = 14 ∧ T 12 = 9 ∧ R 12 = 9 ∧ Q 12 = 9 ∧
    carry u (L-13) = 0 ∧ carry T (L-13) = 1 ∧ carry R (L-13) = 1 ∧
    carry u 13 = 1 ∧ carry T 13 = 0 ∧ carry R 13 = 0
    ) ∧ (
(Q 12 = 0 ∨ Q 12 = 1 ∨ Q 12 = 2 ∨ Q 12 = 4 ∨ Q 12 = 9) ∧
    (Q 12 = 2 → carry S (L+1-(12+1)) = 0 ∧ carry Z (L+1-(12+1)) = 0) ∧
    (Q 12 = 4 → carry S (L+1-(12+1)) = 1 ∧ carry Z (L+1-(12+1)) = 0) ∧
    (Q 12 = 9 → carry Q (L-(12+1)) = 0 ∧ carry S (L+1-(12+1)) = 1 ∧
      carry Z (L+1-(12+1)) = 0 ∧ S 12 = 9 ∧ Z 12 = 9 ∧ W 12 = 9 ∧
      carry Q (12+1) = 1 ∧ carry S (12+1) = 0 ∧ carry Z (12+1) = 1)
    ) ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      columnSum e E 12 = 9 ∧ carry (columnSum e E) 12 = 0 ∧
      carry (columnSum e E) 13 = 0 ∧
      carry (columnSum e E) (E-12) = 1 ∧ carry (columnSum e E) (E-13) = 1)
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 9 →
    (u 13 ≤ 4 ∨ u 13 = 9) ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      carry (columnSum f F) 12 = 0 ∧ carry (columnSum a A) 12 = 1 ∧
      9 ≤ (columnSum e E) 13 ∧ (columnSum e E) 13 ≤ 14 ∧ (columnSum d L) 13 = output (columnSum e E) 13 ∧
      (((columnSum a A) 12 = 4 ∧ (columnSum f F) 12 = 0 ∧
          carry (columnSum a A) 13 = 0 ∧ carry (columnSum a A) (A-12) = 0 ∧
          carry (columnSum f F) 13 = 0 ∧ carry (columnSum f F) (F-12) = 0) ∨
       ((columnSum a A) 12 = 13 ∧ carry (columnSum a A) 13 = 1 ∧ carry (columnSum a A) (A-12) = 1 ∧
          (((columnSum f F) 12 = 9 ∧ carry (columnSum f F) 13 = 0 ∧
             carry (columnSum f F) (F-12) = 0 ∧ carry (columnSum f F) (F-13) = 0) ∨
           ((columnSum f F) 12 = 18 ∧ carry (columnSum f F) 13 = 1 ∧ carry (columnSum f F) (F-12) = 1))))
    )
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 9 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    (
    (u 13 = 4 ∨ u 13 = 9) ∧
    carry u (L-14) = 0 ∧ T 13 = 9 ∧ carry T (L-14) = 1 ∧
    R 13 = 9 ∧ carry R (L-14) = 1 ∧ Q 13 = 9 ∧
    carry T 14 = 0 ∧ carry R 14 = 0 ∧
    ((u 13 = 4 ∧ carry u 14 = 0) ∨
     (u 13 = 9 ∧ carry u 14 = 1))
    ) ∧ (
(Q 13 = 0 ∨ Q 13 = 1 ∨ Q 13 = 2 ∨ Q 13 = 4 ∨ Q 13 = 9) ∧
    (Q 13 = 2 → carry S (L+1-(13+1)) = 0 ∧ carry Z (L+1-(13+1)) = 0) ∧
    (Q 13 = 4 → carry S (L+1-(13+1)) = 1 ∧ carry Z (L+1-(13+1)) = 0) ∧
    (Q 13 = 9 → carry Q (L-(13+1)) = 0 ∧ carry S (L+1-(13+1)) = 1 ∧
      carry Z (L+1-(13+1)) = 0 ∧ S 13 = 9 ∧ Z 13 = 9 ∧ W 13 = 9 ∧
      carry Q (13+1) = 1 ∧ carry S (13+1) = 0 ∧ carry Z (13+1) = 1)
    ))
:= by
  have hparent := ElevenSixFourteenIncomingFiveNineThirteen.actual196_five_nine_incoming_thirteen
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  refine ⟨hparent,?_⟩
  dsimp only
  intro h16 hU10 hQ11
  change Q 5 = 16 at h16
  change u 10 = 5 at hU10
  change Q 11 = 9 at hQ11
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  have hNine := hparent.1
  have hNext := hNine.1
  have hAttachment := hNext.1
  have hL21 : 21 ≤ L := (hAttachment.2.1 (Or.inl h16)).1
  have hBound : u 13 ≤ 4 ∨ u 13 = 9 := (hparent.2 h16 hU10 hQ11).1
  have hBoundFive : u 13 ≤ 5 ∨ u 13 = 9 := by
    rcases hBound with h4 | h9
    · exact Or.inl (by omega)
    · exact Or.inr h9
  have hTwelve := hNine.2 h16 hU10 hQ11
  obtain ⟨_hU12,_hT12,_hR12,hQ12,hUB13,hTB13,hRB13,hUL13,hTL13,hRL13⟩ :=
    hTwelve.1
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hActual := physical_right_one_nine u L 13 hu (by omega) hcU hcT hcR
    hUL13 hUB13 hTL13 hTB13 hRL13 hRB13 hBoundFive
  have hStep12 := hTwelve.2.1
  obtain ⟨hQB13,hSB13,hZB13,_hS12,_hZ12,_hW12,hQL13,hSL13,hZL13⟩ :=
    hStep12.2.2.2 hQ12
  have hStep11 := (hNext.2 h16 hU10).1
  have hQB12 : carry Q (L-12) = 0 := (hStep11.2.2.2 hQ11).1
  have hGeneric := (hAttachment.2.2 h16).1
  have hSmall : ∀ i, i < L+1 → W i ≤ 9 := hGeneric.2.1
  have wU : nextWidth u L = L := by
    unfold nextWidth
    exact if_pos (show carry u L = 0 from hcU)
  have wT : nextWidth T L = L := by
    unfold nextWidth
    exact if_pos (show carry T L = 0 from hcT)
  have wR : nextWidth R L = L := by
    unfold nextWidth
    exact if_pos (show carry R L = 0 from hcR)
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hSmall13 : W 13 ≤ 9 := hSmall 13 (by omega)
  have hStep13 := Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step
    Q L 13 hQAdm (by decide) (by omega) hcQ hcS hcZ
    hQ12 hQL13 hQB12 hQB13 hSL13 hSB13 hZL13 hZB13 hSmall13
  exact ⟨hActual,hStep13⟩

end P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineThirteen
