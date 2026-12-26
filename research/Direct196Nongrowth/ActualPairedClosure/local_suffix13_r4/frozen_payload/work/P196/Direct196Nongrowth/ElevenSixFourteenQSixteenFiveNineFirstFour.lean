import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineThirteen
import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveWidth
import P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRunCenter

/-! SAME actual predecessor rows and their first U-four strictly before the E center.
The entire FiveNineThirteen conclusion is retained. Source-only pending original native verification. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFour
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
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

private theorem canonical_growth_context
    (t : Nat) (f a e d : Nat → Nat) (F A E L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A)
    (he : Canonical (orbit 196 (t-1)) e E)
    (hd : Canonical (orbit 196 t) d L) (hL : 26≤L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]=[1,7,15,11,6,14]) :
    E=A+1 ∧ L=E+1 ∧
    carry (columnSum a A) A=1 ∧ carry (columnSum e E) E=1 ∧
    (∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j) ∧
    (∀ j, j<L → nextColumns (columnSum e E) E j=columnSum d L j) := by
  have hcurrent5 := congrArg (fun w : List Nat => w.take 5) hp
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4]=[1,7,15,11,6] at hcurrent5
  have hthree := ActualElevenFifthThirdGrowth.actual196_three_incoming_growths
    t f a e d F A E L 6 hf ha he hd (by omega) (by decide) (by decide) hcurrent5
  obtain ⟨hbase,_hap,_hF,_hf0,_hfg,_hAF,_hLF,_hpairs⟩ := hthree
  unfold ElevenFifthSamePredecessors.FifthHistory at hbase
  obtain ⟨_hA5,_hE6,hEA,hLE,hHistory,_hep,hag,_hel5,_heb4,_hacases⟩ := hbase
  have heg : carry (columnSum e E) E=1 := hHistory.2.2.1
  obtain ⟨z,N,hz,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L=N := (DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) d z L N hd hz).1
  have ht2 : 2≤t := by omega
  have hstepAE : step (orbit 196 (t-2))=orbit 196 (t-1) := by
    change orbit 196 (t-2+1)=orbit 196 (t-1)
    have hi : t-2+1=t-1 := by omega
    rw [hi]
  have hstepED : step (orbit 196 (t-1))=orbit 196 t := by
    change orbit 196 (t-1+1)=orbit 196 t
    have hi : t-1+1=t := by omega
    rw [hi]
  have heStep : Canonical (step (orbit 196 (t-2))) e E := by rw [hstepAE]; exact he
  have hdStep : Canonical (step (orbit 196 (t-1))) d L := by rw [hstepED]; exact hd
  have hae := (next_agrees (orbit 196 (t-2)) a e A E ha heStep).2
  have heu := (next_agrees (orbit 196 (t-1)) e d E L he hdStep).2
  exact ⟨hEA,hLE,hag,heg,hae,heu⟩

theorem actual196_q_sixteen_five_nine_first_four_before_e_center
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
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      30≤L ∧
      ∃ x r, x=13+r ∧ 13≤x ∧ x<(E-1)/2 ∧ r<(E-1)/2-12 ∧
        NineRunState (columnSum a A) (columnSum e E) u A E L
          (12+r) (alternatingPhase 4 r) ∧
        u x=4 ∧
        (∀ j, 13≤j → j<x → u j=9) ∧
        (∀ j, 13≤j → j≤x → OutgoingNineProfile u L j)
    ) := by
  have hparent := ElevenSixFourteenQSixteenFiveNineThirteen.actual196_q_sixteen_five_nine_thirteen
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  have hWidth := ElevenSixFourteenQSixteenFiveWidth.actual196_q_sixteen_five_width
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  refine ⟨hparent,?_⟩
  dsimp only
  intro h16 hU10 hQ11 f a e F A E hf ha he
  change Q 5=16 at h16
  change u 10=5 at hU10
  change Q 11=9 at hQ11
  have hL26 : 26≤L := hWidth.2 h16 hU10
  obtain ⟨hEA,hLE,hag,heg,hae,heu⟩ :=
    canonical_growth_context t f a e d F A E L hf ha he hd hL26 hp
  have haAdm : Admissible A (columnSum a A) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha
  have heAdm : Admissible E (columnSum e E) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hIncoming := (hparent.1.2 h16 hU10 hQ11).2 f a e F A E hf ha he
  obtain ⟨_hfLow12,_haLow12,_he13lo,_he13hi,_hu13,hCases⟩ := hIncoming
  have hPhase :
      columnSum a A 12=4+9*carry (columnSum a A) (A-12) ∧
      carry (columnSum a A) 13=carry (columnSum a A) (A-12) := by
    rcases hCases with hFour | hThirteen
    · obtain ⟨ha12,_hf12,ha13,haBack12,_hf13,_hfBack12⟩ := hFour
      exact ⟨by omega,by omega⟩
    · obtain ⟨ha12,ha13,haBack12,_hFCases⟩ := hThirteen
      exact ⟨by omega,by omega⟩
  have hTwelve := hparent.1.1.2 h16 hU10 hQ11
  obtain ⟨_hU12,_hT12,_hR12,_hQ12,hUB13,hTB13,hRB13,hUL13,hTL13,hRL13⟩ :=
    hTwelve.1
  obtain ⟨he12,_heLow12,heLow13,heBack12,heBack13⟩ :=
    hTwelve.2.2 f a e F A E hf ha he
  have hState : NineRunState (columnSum a A) (columnSum e E) u A E L 12 4 := by
    unfold NineRunState
    exact ⟨Or.inl rfl,hPhase.1,hPhase.2,he12,heLow13,heBack12,heBack13,
      hUL13,hUB13,hTL13,hTB13,hRL13,hRB13⟩
  have hFirst := ElevenSixFourteenUniformNineRunCenter.same_rows_first_four_before_e_center
    (columnSum a A) (columnSum e E) u A E L 12 4
    haAdm heAdm hu hEA hLE hag heg hae heu hcU hcT hcR hState (by omega)
  obtain ⟨r,hr,hStateR,hFour,hBefore,hProfiles,hStrict⟩ := hFirst
  have hL30 : 30≤L := by omega
  have hx : 12+r+1=13+r := by omega
  refine ⟨hL30,13+r,r,rfl,by omega,by omega,hr,hStateR,?_,?_,?_⟩
  · simpa only [hx] using hFour
  · intro j hjlo hjhi
    have h := hBefore (j-13) (by omega)
    have hIndex : 12+(j-13)+1=j := by omega
    simpa only [hIndex] using h
  · intro j hjlo hjhi
    have h := hProfiles (j-13) (by omega)
    have hIndex : 12+(j-13)+1=j := by omega
    simpa only [hIndex] using h

#print axioms actual196_q_sixteen_five_nine_first_four_before_e_center

end P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFour
