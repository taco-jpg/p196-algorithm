import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveContinuation

/-! SAME incoming rows exclude the Q11=2 branch of the actual Q16 five-exit continuation. Source-only until original verification. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveTwoExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_agrees
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum e W) W i = columnSum d L i := by
  let q := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

private theorem back_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q (N-i) = (q i + carry q (N-(i+1))) / 10 := by
  have h := (folded_carry_transition q N i hi hq.2.2.2.1).2
  have he : N-1-i = N-(i+1) := by omega
  simpa only [he] using h

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem incoming_twelve_interval
    (e : Nat → Nat) (E u12 : Nat) (he : Admissible E e) (hE : 12 < E)
    (hg : carry e E = 1) (he11 : e 11 = 4)
    (heb11 : carry e (E-11) = 0)
    (hu12 : u12 = nextColumns e E 12) :
    4 ≤ u12 ∧ u12 ≤ 14 := by
  have hbalance := growth_identity e E 12 he hg (by decide) hE
  change nextColumns e E 12+10*carry e (E-11) =
    output e 12+e 11+carry e (E-12) at hbalance
  rw [← hu12,heb11,he11] at hbalance
  have hout := output_bounded e 12
  have hbackBound := carry_bounded e E he.2.2.1 (E-12) (Nat.sub_le E 12)
  omega

private theorem zero_reflected_three_row_exclusion
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hi : 12 < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hUL : carry u 12 = 1) (hUB : carry u (L-12) = 0)
    (hTL : carry (nextColumns u L) 12 = 0)
    (hTB : carry (nextColumns u L) (L-12) = 0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-12) = 0)
    (hLower : 4 ≤ u 12) : False := by
  let T := nextColumns u L
  let R := nextColumns T L
  have hTNG : carry T L = 0 := hT0
  have hTLow : carry T 12 = 0 := hTL
  have hTBack : carry T (L-12) = 0 := hTB
  have hRBack : carry R (L-12) = 0 := hRB
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hUBalance := back_equation u L 12 hu hi
  have hTBalance := back_equation T L 12 hTAdm hi
  have hRBalance := back_equation R L 12 hRAdm hi
  rw [hUB] at hUBalance
  rw [hTBack] at hTBalance
  rw [hRBack] at hRBalance
  change 0 = (u 12+carry u (L-13))/10 at hUBalance
  change 0 = (T 12+carry T (L-13))/10 at hTBalance
  change 0 = (R 12+carry R (L-13))/10 at hRBalance
  have huRight : u 12+carry u (L-13) < 10 := by omega
  have hTRight : T 12+carry T (L-13) < 10 := by omega
  have hTBound : T 12 < 10 := by omega
  have hRBound : R 12 ≤ 9 := by omega
  have hRFormula := folded_emission_no_overflow T L 12 hi hTAdm.2.2.2.1 hTNG
  have hind : L-1-12 = L-13 := by omega
  rw [hind] at hRFormula
  change R 12 = (T 12+carry T 12)%10+(T 12+carry T (L-13))%10 at hRFormula
  rw [hTLow,Nat.add_zero,Nat.mod_eq_of_lt hTBound,Nat.mod_eq_of_lt hTRight] at hRFormula
  have hTSmall : T 12 ≤ 4 := by omega
  have hTFormula := folded_emission_no_overflow u L 12 hi hu.2.2.2.1 hU0
  rw [hind] at hTFormula
  change T 12 = (u 12+carry u 12)%10+(u 12+carry u (L-13))%10 at hTFormula
  rw [hUL,Nat.mod_eq_of_lt huRight] at hTFormula
  by_cases hNine : u 12 = 9
  · have hEtaZero : carry u (L-13) = 0 := by omega
    rw [hNine,hEtaZero] at hTFormula
    omega
  · have hULeft : u 12+1 < 10 := by omega
    rw [Nat.mod_eq_of_lt hULeft] at hTFormula
    omega

private theorem canonical_incoming_twelve
    (t : Nat) (f a e d : Nat → Nat) (F A E L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A)
    (he : Canonical (orbit 196 (t-1)) e E)
    (hd : Canonical (orbit 196 t) d L) (hL : 21 ≤ L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hU6 : columnSum d L 6 = 9) (hU7 : columnSum d L 7 = 9)
    (hU8 : columnSum d L 8 = 9) (hU9 : columnSum d L 9 = 9)
    (hU10 : columnSum d L 10 = 5) (hU11 : columnSum d L 11 = 10)
    (hE11 : columnSum e E 11 = 4) :
    4 ≤ columnSum d L 12 ∧ columnSum d L 12 ≤ 14 := by
  have hIncoming := ElevenSixFourteenIncomingFiveExit.actual196_same_predecessors_five_exit
    t f a e d F A E L hf ha he hd (by omega) hp hU6 hU7 hU8 hU9
  have hExit := hIncoming.2 hU10
  obtain ⟨_hF12,_ha9,_hf8,_hf9,_hf10,_ha10,_he10,_hfLow10,_hfLow11,
    _hfBack10,_hfBack11,_haLow10,_haLow11,_haBack10,_haBack11,
    _heLow10,_hEL11,_he11,_hf11Bound,_ha11,_hu11,_hLower,_hUpper,hCond⟩ := hExit
  obtain ⟨_heSmall,_hfSmall,hEB11,_huRelation,_heLower⟩ := hCond (by omega)
  have hcurrent5 := congrArg (fun w : List Nat => w.take 5) hp
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4] = [1,7,15,11,6] at hcurrent5
  have hthree := ActualElevenFifthThirdGrowth.actual196_three_incoming_growths
    t f a e d F A E L 6 hf ha he hd (by omega) (by decide) (by decide) hcurrent5
  obtain ⟨hbase,_hap,_hF,_hf0,_hfg,_hAF,_hLF,_hpairs⟩ := hthree
  unfold ElevenFifthSamePredecessors.FifthHistory at hbase
  obtain ⟨_hA5,_hE6,_hEA,hLE,hHistory,_hep,_hag,_hel5,_heb4,_hacases⟩ := hbase
  have heg : carry (columnSum e E) E = 1 := hHistory.2.2.1
  obtain ⟨z,N,hz,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N := (DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) d z L N hd hz).1
  have ht1 : 1 ≤ t := by omega
  have hstepED : step (orbit 196 (t-1)) = orbit 196 t := by
    change orbit 196 (t-1+1) = orbit 196 t
    have hi : t-1+1 = t := by omega
    rw [hi]
  have hdStep : Canonical (step (orbit 196 (t-1))) d L := by
    rw [hstepED]
    exact hd
  have hed := (next_agrees (orbit 196 (t-1)) e d E L he hdStep).2
  have headm := NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he
  have hE : 12 < E := by omega
  have hu12 : columnSum d L 12 = nextColumns (columnSum e E) E 12 :=
    (hed 12 (by omega)).symm
  exact incoming_twelve_interval (columnSum e E) E (columnSum d L 12)
    headm hE heg hE11 hEB11 hu12

theorem actual196_q_sixteen_five_excludes_two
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
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 ∨ Q 11 = 9)
:= by
  have hparent := ElevenSixFourteenQSixteenFiveContinuation.actual196_q_sixteen_five_next
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry u L = 0 at hcU
  change carry T L = 0 at hcT
  change carry R L = 0 at hcR
  change carry Q L = 1 at hcQ
  refine ⟨hparent,?_⟩
  dsimp only
  intro h16 hU10
  change Q 5 = 16 at h16
  change u 10 = 5 at hU10
  have hNext := hparent.2 h16 hU10
  obtain ⟨hU11,hQCases,hUL12,hTL12,_hRL12,hProfile⟩ := hNext.2.1
  rcases hQCases with hQTwo | hQFour | hQNine
  · exfalso
    change Q 11 = 2 at hQTwo
    have hBacks :
        carry u (L-12) = 0 ∧ carry T (L-12) = 0 ∧ carry R (L-12) = 0 := by
      rcases hProfile with hz | hone
      · have hQEq : Q 11 = 2+2*carry T (L-12) := hz.2.2.2.2.1
        have hThetaZero : carry T (L-12) = 0 := by omega
        exact ⟨hz.1,hThetaZero,hz.2.2.1⟩
      · have hQNine : Q 11 = 9 := hone.2.2.2.2.2
        omega
    have hAttachment := hparent.1
    have hFuture := hAttachment.1
    have hhigh : Q 5 = 16 ∨ Q 5 = 17 := Or.inl h16
    have hL21 : 21 ≤ L := (hAttachment.2.1 hhigh).1
    have hU6 : u 6 = 9 := (hFuture.1.1.1.1.2.2.2.1 h16).1
    have hU7 : u 7 = 9 := (hFuture.1.1.1.2 hhigh).2.1
    have hU8 : u 8 = 9 := (hFuture.1.1.2 hhigh).2.1
    have hU9 : u 9 = 9 := (hFuture.1.2 hhigh).2.1
    obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))
      (orbit_positive 196 (by decide) (t-3))
    obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))
      (orbit_positive 196 (by decide) (t-2))
    obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
      (orbit_positive 196 (by decide) (t-1))
    have hE11 : columnSum e E 11 = 4 :=
      (hNext.2.2 f a e F A E hf ha he).2.2
    have hIncoming := canonical_incoming_twelve t f a e d F A E L
      hf ha he hd hL21 hp hU6 hU7 hU8 hU9 hU10 hU11 hE11
    have hu : Admissible L u :=
      NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
    exact zero_reflected_three_row_exclusion u L hu (by omega) hcU hcT
      hUL12 hBacks.1 hTL12 hBacks.2.1 hBacks.2.2 hIncoming.1
  · exact Or.inl hQFour
  · exact Or.inr hQNine

end P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveTwoExclusion
