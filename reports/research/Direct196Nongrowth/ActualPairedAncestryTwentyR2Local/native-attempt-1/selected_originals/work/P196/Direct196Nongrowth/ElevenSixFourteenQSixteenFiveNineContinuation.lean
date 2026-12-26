import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveContinuation

/-! Actual Q16 coefficient-five/nine continuation at index12. Complete parent and tail profiles retained. Source-only until original native verification. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineContinuation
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

private theorem incoming_twelve_bound
    (e : Nat → Nat) (E u12 : Nat) (he : Admissible E e) (hE : 12 < E)
    (hg : carry e E = 1) (he11 : e 11 = 4)
    (hel11 : carry e 11 = 1) (heb11 : carry e (E-11) = 0)
    (hu12 : u12 = nextColumns e E 12) :
    u12 ≤ 14 ∧
    (u12 = 14 →
      e 12 = 9 ∧ carry e 12 = 0 ∧ carry e 13 = 0 ∧
      carry e (E-12) = 1 ∧ carry e (E-13) = 1) := by
  have hel12 : carry e 12 = 0 := by
    change (e 11+carry e 11)/10 = 0
    rw [he11,hel11]
  have hbalance := growth_identity e E 12 he hg (by decide) hE
  change nextColumns e E 12+10*carry e (E-11) =
    output e 12+e 11+carry e (E-12) at hbalance
  rw [← hu12,heb11,he11] at hbalance
  have hout := output_bounded e 12
  have hbackBound := carry_bounded e E he.2.2.1 (E-12) (Nat.sub_le E 12)
  have hupper : u12 ≤ 14 := by omega
  refine ⟨hupper,?_⟩
  intro huFourteen
  have houtNine : output e 12 = 9 := by omega
  have heb12 : carry e (E-12) = 1 := by omega
  have hbound : e 12 ≤ 18 := he.2.2.1 12 hE
  have hcolumn := column_equation e 12
  rw [houtNine,hel12] at hcolumn
  have he12 : e 12 = 9 := by omega
  have hel13 : carry e 13 = 0 := by
    change (e 12+carry e 12)/10 = 0
    rw [he12,hel12]
  have hback := back_equation e E 12 he hE
  change carry e (E-12) = (e 12+carry e (E-13))/10 at hback
  rw [heb12,he12] at hback
  have hback13Bound := carry_bounded e E he.2.2.1 (E-13) (Nat.sub_le E 13)
  have heb13 : carry e (E-13) = 1 := by omega
  exact ⟨he12,hel12,hel13,heb12,heb13⟩

private theorem nine_branch_twelve_scalar
    (x eta theta phi a b q : Nat)
    (hx : x ≤ 14) (he : eta ≤ 1) (ht : theta ≤ 1) (hp : phi ≤ 1)
    (hUB : 1 = (x+eta)/10)
    (hT : a = (x+1)%10+(x+eta)%10)
    (hTB : 1 = (a+theta)/10)
    (hR : b = a%10+(a+theta)%10)
    (hRB : 1 = (b+phi)/10)
    (hQ : q = b%10+(b+phi)%10) :
    x=14 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ a=9 ∧ b=9 ∧ q=9 := by
  have haLower : 9 ≤ a := by omega
  have hbLower : 9 ≤ b := by omega
  have hxNotNine : x ≠ 9 := by
    intro hNine
    have heOne : eta = 1 := by omega
    have haZero : a = 0 := by omega
    omega
  have hxLower : 10 ≤ x := by omega
  have haLinear : a+20 = 2*x+1+eta := by omega
  have hxFourteen : x = 14 := by omega
  have haEq : a = 9+eta := by omega
  have heZero : eta = 0 := by
    by_cases hz : eta = 0
    · exact hz
    · have heOne : eta = 1 := by omega
      have haTen : a = 10 := by omega
      have hbSmall : b ≤ 1 := by omega
      omega
  have haNine : a = 9 := by omega
  have htOne : theta = 1 := by omega
  have hbNine : b = 9 := by omega
  have hpOne : phi = 1 := by omega
  have hqNine : q = 9 := by omega
  exact ⟨hxFourteen,heZero,htOne,hpOne,haNine,hbNine,hqNine⟩

private theorem physical_nine_branch_twelve
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 12 < L)
    (hcU : carry u L = 0)
    (hcT : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hUL12 : carry u 12 = 1) (hUB12 : carry u (L-12) = 1)
    (hTL12 : carry (nextColumns u L) 12 = 0)
    (hTB12 : carry (nextColumns u L) (L-12) = 1)
    (hRL12 : carry (nextColumns (nextColumns u L) L) 12 = 0)
    (hRB12 : carry (nextColumns (nextColumns u L) L) (L-12) = 1)
    (hUpper : u 12 ≤ 14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u 12 = 14 ∧ T 12 = 9 ∧ R 12 = 9 ∧ Q 12 = 9 ∧
    carry u (L-13) = 0 ∧ carry T (L-13) = 1 ∧ carry R (L-13) = 1 ∧
    carry u 13 = 1 ∧ carry T 13 = 0 ∧ carry R 13 = 0 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have htNG : carry T L = 0 := hcT
  have hrNG : carry R L = 0 := hcR
  have hTL : carry T 12 = 0 := hTL12
  have hTB : carry T (L-12) = 1 := hTB12
  have hRL : carry R 12 = 0 := hRL12
  have hRB : carry R (L-12) = 1 := hRB12
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hcU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,htNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-13) (Nat.sub_le L 13)
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-13) (Nat.sub_le L 13)
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-13) (Nat.sub_le L 13)
  have hi : L-1-12 = L-13 := by omega
  have hUBack := (folded_carry_transition u L 12 hL hu.2.2.2.1).2
  rw [hi] at hUBack
  change carry u (L-12) = (u 12+carry u (L-13))/10 at hUBack
  rw [hUB12] at hUBack
  have hTBack := (folded_carry_transition T L 12 hL hTAdm.2.2.2.1).2
  rw [hi] at hTBack
  change carry T (L-12) = (T 12+carry T (L-13))/10 at hTBack
  rw [hTB] at hTBack
  have hRBack := (folded_carry_transition R L 12 hL hRAdm.2.2.2.1).2
  rw [hi] at hRBack
  change carry R (L-12) = (R 12+carry R (L-13))/10 at hRBack
  rw [hRB] at hRBack
  have hT := folded_emission_no_overflow u L 12 hL hu.2.2.2.1 hcU
  rw [hi] at hT
  change T 12 = (u 12+carry u 12)%10+(u 12+carry u (L-13))%10 at hT
  rw [hUL12] at hT
  have hR := folded_emission_no_overflow T L 12 hL hTAdm.2.2.2.1 htNG
  rw [hi] at hR
  change R 12 = (T 12+carry T 12)%10+(T 12+carry T (L-13))%10 at hR
  rw [hTL,Nat.add_zero] at hR
  have hQ := folded_emission_no_overflow R L 12 hL hRAdm.2.2.2.1 hrNG
  rw [hi] at hQ
  change Q 12 = (R 12+carry R 12)%10+(R 12+carry R (L-13))%10 at hQ
  rw [hRL,Nat.add_zero] at hQ
  obtain ⟨hU12,hEtaZero,hThetaOne,hPhiOne,hT12,hR12,hQ12⟩ :=
    nine_branch_twelve_scalar (u 12) (carry u (L-13))
      (carry T (L-13)) (carry R (L-13)) (T 12) (R 12) (Q 12)
      hUpper hEta hTheta hPhi hUBack hT hTBack hR hRBack hQ
  have hUL13 : carry u 13 = 1 := by
    change (u 12+carry u 12)/10 = 1
    rw [hU12,hUL12]
  have hTL13 : carry T 13 = 0 := by
    change (T 12+carry T 12)/10 = 0
    rw [hT12,hTL]
  have hRL13 : carry R 13 = 0 := by
    change (R 12+carry R 12)/10 = 0
    rw [hR12,hRL]
  exact ⟨hU12,hT12,hR12,hQ12,hEtaZero,hThetaOne,hPhiOne,hUL13,hTL13,hRL13⟩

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
    columnSum d L 12 ≤ 14 ∧
    (columnSum d L 12 = 14 →
      columnSum e E 12 = 9 ∧ carry (columnSum e E) 12 = 0 ∧
      carry (columnSum e E) 13 = 0 ∧
      carry (columnSum e E) (E-12) = 1 ∧ carry (columnSum e E) (E-13) = 1) := by
  have hIncoming := ElevenSixFourteenIncomingFiveExit.actual196_same_predecessors_five_exit
    t f a e d F A E L hf ha he hd (by omega) hp hU6 hU7 hU8 hU9
  have hExit := hIncoming.2 hU10
  obtain ⟨_hF12,_ha9,_hf8,_hf9,_hf10,_ha10,_he10,_hfLow10,_hfLow11,
    _hfBack10,_hfBack11,_haLow10,_haLow11,_haBack10,_haBack11,
    _heLow10,hEL11,_he11,_hf11Bound,_ha11,_hu11,_hLower,_hUpper,hCond⟩ := hExit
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
  exact incoming_twelve_bound (columnSum e E) E (columnSum d L 12)
    headm hE heg hE11 hEL11 hEB11 hu12

theorem actual196_q_sixteen_five_nine_next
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
    ) := by
  have hparent := ElevenSixFourteenQSixteenFiveContinuation.actual196_q_sixteen_five_next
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
  have hhigh : Q 5 = 16 ∨ Q 5 = 17 := Or.inl h16
  have hAttachment := hparent.1
  have hFuture := hAttachment.1
  have hL21 : 21 ≤ L := (hAttachment.2.1 hhigh).1
  have hU6 : u 6 = 9 := (hFuture.1.1.1.1.2.2.2.1 h16).1
  have hU7 : u 7 = 9 := (hFuture.1.1.1.2 hhigh).2.1
  have hU8 : u 8 = 9 := (hFuture.1.1.2 hhigh).2.1
  have hU9 : u 9 = 9 := (hFuture.1.2 hhigh).2.1
  have hNext := hparent.2 h16 hU10
  obtain ⟨hU11,_hQCases,hUL12,hTL12,hRL12,hProfile⟩ := hNext.2.1
  have hBacks :
      carry u (L-12) = 1 ∧ carry T (L-12) = 1 ∧ carry R (L-12) = 1 := by
    rcases hProfile with hz | hone
    · have hSmallCases : Q 11 = 2 ∨ Q 11 = 4 := hz.2.2.2.2.2
      omega
    · exact ⟨hone.1,hone.2.1,hone.2.2.1⟩
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  have hE11 : columnSum e E 11 = 4 := (hNext.2.2 f a e F A E hf ha he).2.2
  have hIncoming := canonical_incoming_twelve t f a e d F A E L hf ha he hd hL21
    hp hU6 hU7 hU8 hU9 hU10 hU11 hE11
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hActual := physical_nine_branch_twelve u L hu (by omega) hcU hcT hcR
    hUL12 hBacks.1 hTL12 hBacks.2.1 hRL12 hBacks.2.2 hIncoming.1
  have hStep11 := hNext.1
  obtain ⟨hQB12,hSB12,hZB12,_hS11,_hZ11,_hW11,hQL12,hSL12,hZL12⟩ :=
    hStep11.2.2.2 hQ11
  obtain ⟨hGeneric,_hPos,_hQ10Cases,_hNineU,_hFour0,_hFour1,hFive⟩ :=
    hAttachment.2.2 h16
  have hQ10 : Q 10 = 9 := (hFive hU10).1
  obtain ⟨_hW0,hSmall,_hQB6,_hSB7,_hZB7,_hQB10,_hSB10,_hZB10,
    _hCases10,_hTwo10,_hFour10,hNine10⟩ := hGeneric
  have hQB11 : carry Q (L-11) = 0 := (hNine10 hQ10).1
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
  have hSmall12 : W 12 ≤ 9 := hSmall 12 (by omega)
  have hStep12 := Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step
    Q L 12 hQAdm (by decide) (by omega) hcQ hcS hcZ
    hQ11 hQL12 hQB11 hQB12 hSL12 hSB12 hZL12 hZB12 hSmall12
  refine ⟨hActual,hStep12,?_⟩
  intro f' a' e' F' A' E' hf' ha' he'
  have hE11' : columnSum e' E' 11 = 4 :=
    (hNext.2.2 f' a' e' F' A' E' hf' ha' he').2.2
  have hIncoming' := canonical_incoming_twelve t f' a' e' d F' A' E' L
    hf' ha' he' hd hL21 hp hU6 hU7 hU8 hU9 hU10 hU11 hE11'
  exact hIncoming'.2 hActual.1

#print axioms actual196_q_sixteen_five_nine_next
end P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineContinuation
