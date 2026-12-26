import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineThirteen

/-! SAME incoming index13 coefficients and carries under the complete Q11four/Q12nine parent.
The F13=11 modulo alternative is retained. Source-only until original verification. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourNineThirteen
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

private theorem last_thirteen_nine
    (e o el eb ebNext : Nat)
    (he : e ≤ 15) (heb : eb ≤ 1) (hebNext : ebNext ≤ 1)
    (hreflection : eb = (e+ebNext)/10)
    (hcolumn : o+10*el = e+1)
    (hbalance : o+eb = 9) :
    e = 8 ∧ eb = 0 ∧ el = 0 := by
  have hCases : eb = 0 ∨ eb = 1 := by omega
  rcases hCases with hZero | hOne
  · have heSmall : e ≤ 9 := by omega
    have ho : o = 9 := by omega
    have hel : el = 0 := by omega
    exact ⟨by omega,hZero,hel⟩
  · have heLarge : 9 ≤ e := by omega
    have ho : o = 8 := by omega
    omega

private theorem middle_thirteen_three
    (a o alPrevious al ab abNext : Nat)
    (ha : a ≤ 11) (hab : ab ≤ 1) (habNext : abNext ≤ 1)
    (hreflection : ab = (a+abNext)/10)
    (hcolumn : o+10*al = a+alPrevious)
    (hbalance : o+ab = 3+alPrevious) :
    a = 3 ∧ ab = 0 ∧ al = 0 := by
  have heq : a+ab = 3+10*al := by omega
  have hCases : ab = 0 ∨ ab = 1 := by omega
  rcases hCases with hZero | hOne
  · have haSmall : a ≤ 9 := by omega
    have hal : al = 0 := by omega
    exact ⟨by omega,hZero,hal⟩
  · have haLarge : 9 ≤ a := by omega
    omega

private theorem first_thirteen_two_or_eleven
    (f o flPrevious fl fb fbNext : Nat)
    (hfb : fb ≤ 1) (hfbNext : fbNext ≤ 1)
    (hreflection : fb = (f+fbNext)/10)
    (hcolumn : o+10*fl = f+flPrevious)
    (hbalance : o+fb = 2+flPrevious) :
    (f = 2 ∧ fb = 0 ∧ fl = 0) ∨
    (f = 11 ∧ fb = 1 ∧ fl = 1) := by
  have heq : f+fb = 2+10*fl := by omega
  have hCases : fb = 0 ∨ fb = 1 := by omega
  rcases hCases with hZero | hOne
  · have hfSmall : f ≤ 9 := by omega
    have hfl : fl = 0 := by omega
    exact Or.inl ⟨by omega,hZero,hfl⟩
  · have hfLower : 9 ≤ f := by omega
    have hfUpper : f ≤ 19 := by omega
    have hfl : fl = 1 := by omega
    exact Or.inr ⟨by omega,hOne,hfl⟩

private theorem physical_four_nine_incoming_thirteen
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hF : 13 < F) (hA : 13 < A) (hE : 13 < E)
    (hfg : carry f F = 1) (hag : carry a A = 1) (heg : carry e E = 1)
    (hfa : nextColumns f F 13 = a 13)
    (hae : nextColumns a A 13 = e 13)
    (heu : nextColumns e E 13 = u 13)
    (hu13 : u 13 = 9)
    (he12 : e 12 = 10) (heb12 : carry e (E-12) = 1)
    (hel13 : carry e 13 = 1)
    (hprevious :
      (a 12 = 5 ∧ carry a (A-12) = 0 ∧ carry a 13 = 0 ∧
        ((f 12 = 1 ∧ carry f (F-12) = 0 ∧ carry f 13 = 0) ∨
         (f 12 = 10 ∧ carry f (F-12) = 1 ∧ carry f 13 = 1))) ∨
      (a 12 = 14 ∧ carry a (A-12) = 1 ∧ carry a 13 = 1 ∧
        f 12 = 9 ∧ carry f (F-12) = 1 ∧ carry f (F-13) = 1 ∧
        carry f 13 = 0)) :
    e 13 = 8 ∧ carry e (E-13) = 0 ∧ carry e 14 = 0 ∧
    a 13 = 3 ∧ carry a (A-13) = 0 ∧ carry a 14 = 0 ∧
    ((f 13 = 2 ∧ carry f (F-13) = 0 ∧ carry f 14 = 0) ∨
     (f 13 = 11 ∧ carry f (F-13) = 1 ∧ carry f 14 = 1) ∨
     (f 13 = 13 ∧ carry f (F-13) = 1 ∧ carry f 14 = 1)) := by
  have hfOut := output_bounded f 13
  have haOut := output_bounded a 13
  have hfBack13 := carry_bounded f F hf.2.2.1 (F-13) (Nat.sub_le F 13)
  have hfBack14 := carry_bounded f F hf.2.2.1 (F-14) (Nat.sub_le F 14)
  have haBack13 := carry_bounded a A ha.2.2.1 (A-13) (Nat.sub_le A 13)
  have haBack14 := carry_bounded a A ha.2.2.1 (A-14) (Nat.sub_le A 14)
  have heBack13 := carry_bounded e E he.2.2.1 (E-13) (Nat.sub_le E 13)
  have heBack14 := carry_bounded e E he.2.2.1 (E-14) (Nat.sub_le E 14)
  have hfGrowth := growth_identity f F 13 hf hfg (by decide) hF
  change nextColumns f F 13+10*carry f (F-12) =
    output f 13+f 12+carry f (F-13) at hfGrowth
  rw [hfa] at hfGrowth
  have haGrowth := growth_identity a A 13 ha hag (by decide) hA
  change nextColumns a A 13+10*carry a (A-12) =
    output a 13+a 12+carry a (A-13) at haGrowth
  rw [hae] at haGrowth
  have heGrowth := growth_identity e E 13 he heg (by decide) hE
  change nextColumns e E 13+10*carry e (E-12) =
    output e 13+e 12+carry e (E-13) at heGrowth
  rw [heu,hu13,he12,heb12] at heGrowth
  have heBalance : output e 13+carry e (E-13) = 9 := by omega
  have heUpper : e 13 ≤ 15 := by
    rcases hprevious with hFive | hFourteen
    · obtain ⟨hA12,hAB12,_hAL13,_hFCase⟩ := hFive
      rw [hA12,hAB12] at haGrowth
      omega
    · obtain ⟨hA12,hAB12,_hAL13,_hF12,_hFB12,_hFB13,_hFL13⟩ := hFourteen
      rw [hA12,hAB12] at haGrowth
      omega
  have heReflection := back_equation e E 13 he hE
  change carry e (E-13) = (e 13+carry e (E-14))/10 at heReflection
  have heColumn := column_equation e 13
  change output e 13+10*carry e 14 = e 13+carry e 13 at heColumn
  rw [hel13] at heColumn
  have hLast := last_thirteen_nine (e 13) (output e 13) (carry e 14)
    (carry e (E-13)) (carry e (E-14))
    heUpper heBack13 heBack14 heReflection heColumn heBalance
  have haUpper : a 13 ≤ 11 := by
    rcases hprevious with hFive | hFourteen
    · rcases hFive.2.2.2 with hOne | hTen
      · obtain ⟨hF12,hFB12,_hFL13⟩ := hOne
        rw [hF12,hFB12] at hfGrowth
        omega
      · obtain ⟨hF12,hFB12,_hFL13⟩ := hTen
        rw [hF12,hFB12] at hfGrowth
        omega
    · obtain ⟨_hA12,_hAB12,_hAL13,hF12,hFB12,_hFB13,_hFL13⟩ := hFourteen
      rw [hF12,hFB12] at hfGrowth
      omega
  rw [hLast.1] at haGrowth
  have haBalance : output a 13+carry a (A-13) = 3+carry a 13 := by
    rcases hprevious with hFive | hFourteen
    · obtain ⟨hA12,hAB12,hAL13,_hFCase⟩ := hFive
      rw [hA12,hAB12] at haGrowth
      rw [hAL13]
      omega
    · obtain ⟨hA12,hAB12,hAL13,_hF12,_hFB12,_hFB13,_hFL13⟩ := hFourteen
      rw [hA12,hAB12] at haGrowth
      rw [hAL13]
      omega
  have haReflection := back_equation a A 13 ha hA
  change carry a (A-13) = (a 13+carry a (A-14))/10 at haReflection
  have haColumn := column_equation a 13
  change output a 13+10*carry a 14 = a 13+carry a 13 at haColumn
  have hMiddle := middle_thirteen_three (a 13) (output a 13) (carry a 13)
    (carry a 14) (carry a (A-13)) (carry a (A-14))
    haUpper haBack13 haBack14 haReflection haColumn haBalance
  rw [hMiddle.1] at hfGrowth
  have hfReflection := back_equation f F 13 hf hF
  change carry f (F-13) = (f 13+carry f (F-14))/10 at hfReflection
  have hfColumn := column_equation f 13
  change output f 13+10*carry f 14 = f 13+carry f 13 at hfColumn
  have hFirst :
      (f 13 = 2 ∧ carry f (F-13) = 0 ∧ carry f 14 = 0) ∨
      (f 13 = 11 ∧ carry f (F-13) = 1 ∧ carry f 14 = 1) ∨
      (f 13 = 13 ∧ carry f (F-13) = 1 ∧ carry f 14 = 1) := by
    rcases hprevious with hFive | hFourteen
    · have hBalance : output f 13+carry f (F-13) = 2+carry f 13 := by
        rcases hFive.2.2.2 with hOne | hTen
        · obtain ⟨hF12,hFB12,hFL13⟩ := hOne
          rw [hF12,hFB12] at hfGrowth
          rw [hFL13]
          omega
        · obtain ⟨hF12,hFB12,hFL13⟩ := hTen
          rw [hF12,hFB12] at hfGrowth
          rw [hFL13]
          omega
      have hCases := first_thirteen_two_or_eleven (f 13) (output f 13)
        (carry f 13) (carry f 14) (carry f (F-13)) (carry f (F-14))
        hfBack13 hfBack14 hfReflection hfColumn hBalance
      rcases hCases with hTwo | hEleven
      · exact Or.inl hTwo
      · exact Or.inr (Or.inl hEleven)
    · obtain ⟨_hA12,_hAB12,_hAL13,hF12,hFB12,hFB13,hFL13⟩ := hFourteen
      rw [hF12,hFB12,hFB13] at hfGrowth
      rw [hFL13,Nat.add_zero] at hfColumn
      rw [hFB13] at hfReflection
      have hfLower : 9 ≤ f 13 := by omega
      have hfUpper : f 13 ≤ 19 := by omega
      have hFL14 : carry f 14 = 1 := by omega
      exact Or.inr (Or.inr ⟨by omega,hFB13,hFL14⟩)
  exact ⟨hLast.1,hLast.2.1,hLast.2.2,hMiddle.1,hMiddle.2.1,hMiddle.2.2,hFirst⟩


private theorem canonical_four_nine_incoming_thirteen
    (t : Nat) (f a e d : Nat → Nat) (F A E L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A)
    (he : Canonical (orbit 196 (t-1)) e E)
    (hd : Canonical (orbit 196 t) d L) (hL : 21 ≤ L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hU13 : columnSum d L 13 = 9)
    (hE12 : columnSum e E 12 = 10)
    (hEB12 : carry (columnSum e E) (E-12) = 1)
    (hEL13 : carry (columnSum e E) 13 = 1)
    (hPrevious :
      ((columnSum a A) 12 = 5 ∧ carry (columnSum a A) (A-12) = 0 ∧ carry (columnSum a A) 13 = 0 ∧
        (((columnSum f F) 12 = 1 ∧ carry (columnSum f F) (F-12) = 0 ∧ carry (columnSum f F) 13 = 0) ∨
         ((columnSum f F) 12 = 10 ∧ carry (columnSum f F) (F-12) = 1 ∧ carry (columnSum f F) 13 = 1))) ∨
      ((columnSum a A) 12 = 14 ∧ carry (columnSum a A) (A-12) = 1 ∧ carry (columnSum a A) 13 = 1 ∧
        (columnSum f F) 12 = 9 ∧ carry (columnSum f F) (F-12) = 1 ∧ carry (columnSum f F) (F-13) = 1 ∧
        carry (columnSum f F) 13 = 0)) :
    (columnSum e E) 13 = 8 ∧ carry (columnSum e E) (E-13) = 0 ∧ carry (columnSum e E) 14 = 0 ∧
    (columnSum a A) 13 = 3 ∧ carry (columnSum a A) (A-13) = 0 ∧ carry (columnSum a A) 14 = 0 ∧
    (((columnSum f F) 13 = 2 ∧ carry (columnSum f F) (F-13) = 0 ∧ carry (columnSum f F) 14 = 0) ∨
     ((columnSum f F) 13 = 11 ∧ carry (columnSum f F) (F-13) = 1 ∧ carry (columnSum f F) 14 = 1) ∨
     ((columnSum f F) 13 = 13 ∧ carry (columnSum f F) (F-13) = 1 ∧ carry (columnSum f F) 14 = 1)) := by
  have hcurrent5 := congrArg (fun w : List Nat => w.take 5) hp
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4] = [1,7,15,11,6] at hcurrent5
  have hthree := ActualElevenFifthThirdGrowth.actual196_three_incoming_growths
    t f a e d F A E L 6 hf ha he hd (by omega) (by decide) (by decide) hcurrent5
  obtain ⟨hbase,_hap,_hF,_hf0,hfg,hAF,hLF,_hpairs⟩ := hthree
  unfold ElevenFifthSamePredecessors.FifthHistory at hbase
  obtain ⟨_hA5,_hE6,hEA,hLE,hHistory,_hep,hag,_hel5,_heb4,_hacases⟩ := hbase
  have heg : carry (columnSum e E) E = 1 := hHistory.2.2.1
  obtain ⟨z,N,hz,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N := (DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) d z L N hd hz).1
  have ht3 : 3 ≤ t := by omega
  have hstepFA : step (orbit 196 (t-3)) = orbit 196 (t-2) := by
    change orbit 196 (t-3+1) = orbit 196 (t-2)
    have hi : t-3+1 = t-2 := by omega
    rw [hi]
  have hstepAE : step (orbit 196 (t-2)) = orbit 196 (t-1) := by
    change orbit 196 (t-2+1) = orbit 196 (t-1)
    have hi : t-2+1 = t-1 := by omega
    rw [hi]
  have hstepED : step (orbit 196 (t-1)) = orbit 196 t := by
    change orbit 196 (t-1+1) = orbit 196 t
    have hi : t-1+1 = t := by omega
    rw [hi]
  have haStep : Canonical (step (orbit 196 (t-3))) a A := by
    rw [hstepFA]
    exact ha
  have heStep : Canonical (step (orbit 196 (t-2))) e E := by
    rw [hstepAE]
    exact he
  have hdStep : Canonical (step (orbit 196 (t-1))) d L := by
    rw [hstepED]
    exact hd
  have hfa := (next_agrees (orbit 196 (t-3)) f a F A hf haStep).2
  have hae := (next_agrees (orbit 196 (t-2)) a e A E ha heStep).2
  have heu := (next_agrees (orbit 196 (t-1)) e d E L he hdStep).2
  have hfAdm := NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f F hf
  have haAdm := NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha
  have heAdm := NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he
  have hFroom : 13 < F := by omega
  have hAroom : 13 < A := by omega
  have hEroom : 13 < E := by omega
  exact physical_four_nine_incoming_thirteen (columnSum f F)
    (columnSum a A) (columnSum e E) (columnSum d L) F A E
    hfAdm haAdm heAdm hFroom hAroom hEroom hfg hag heg
    (hfa 13 (by omega)) (hae 13 (by omega)) (heu 13 (by omega))
    hU13 hE12 hEB12 hEL13 hPrevious

theorem actual196_five_four_nine_incoming_thirteen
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
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    let eta := carry u (L-13)
    let theta := carry T (L-13)
    let phi := carry R (L-13)
    (
    (u 12=5 ∨ u 12=6) ∧
    (u 12=5 →
      T 12=11+eta ∧ R 12=2+2*eta+theta ∧ Q 12=4+4*eta+2*theta+phi ∧
      ((eta=0 ∧ ((theta=0 ∧ phi=1 ∧ Q 12=5) ∨
                  (theta=1 ∧ Q 12=6+phi ∧ (Q 12=6 ∨ Q 12=7)))) ∨
       (eta=1 ∧ theta=0 ∧ phi=1 ∧ T 12=12 ∧ R 12=4 ∧ Q 12=9))) ∧
    (u 12=6 →
      T 12=13+eta ∧ R 12=6+2*eta+theta ∧ Q 12=12+4*eta+2*theta+phi ∧
      ((eta=0 ∧ theta=1 ∧ Q 12=14+phi ∧ (Q 12=14 ∨ Q 12=15)) ∨
       (eta=1 ∧ theta=0 ∧ phi=0 ∧ T 12=14 ∧ R 12=8 ∧ Q 12=16)))
    ) ∧ (
    (Q 12=5 ∨ Q 12=6 ∨ Q 12=7 ∨ Q 12=9 ∨ Q 12=14 ∨ Q 12=15 ∨ Q 12=16) ∧
    (S 12=9 ∨ S 12=10 ∨ S 12=11 ∨ S 12=14) ∧ carry S (12+1)=1 ∧
    (Q 12=5 ∨ Q 12=14 → S 12=9 ∧ carry S (L+1-(12+1))=1 ∧
      Z 12=0 ∧ W 12=1+carry Z (L+1-(12+1)) ∧ carry Z (12+1)=0) ∧
    (Q 12=6 ∨ Q 12=15 → S 12=10 ∧ Z 12=1+carry S (L+1-(12+1)) ∧
      W 12=3+2*carry S (L+1-(12+1))+carry Z (L+1-(12+1)) ∧
      carry Z (12+1)=0) ∧
    (Q 12=7 ∨ Q 12=16 → S 12=11 ∧ Z 12=3+carry S (L+1-(12+1)) ∧
      W 12=7+2*carry S (L+1-(12+1))+carry Z (L+1-(12+1)) ∧
      carry S (L+1-(12+1))+carry Z (L+1-(12+1))≤1 ∧ carry Z (12+1)=0) ∧
    (Q 12=9 → carry Q (L-(12+1))=1 ∧ carry Q (L-12)=1 ∧
      carry Q (12+1)=0 ∧ S 12=14 ∧ carry S (L+1-(12+1))=0 ∧
      carry Z (L+1-(12+1))=0 ∧ Z 12=9 ∧ W 12=9 ∧ carry Z (12+1)=1)
    )
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 →
    u 13 ≤ u 12+5 ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
    (columnSum e E) 12 = (columnSum d L) 12+5 ∧
    carry (columnSum e E) (E-12) = 1 ∧ carry (columnSum e E) 13 = 1 ∧
    (columnSum d L) 13 ≤ (columnSum d L) 12+5 ∧
    ((columnSum d L) 12 = 5 →
      (((columnSum a A) 12 = 5 ∧ carry (columnSum a A) (A-12) = 0 ∧ carry (columnSum a A) 13 = 0 ∧
        (((columnSum f F) 12 = 1 ∧ carry (columnSum f F) (F-12) = 0 ∧ carry (columnSum f F) 13 = 0) ∨
         ((columnSum f F) 12 = 10 ∧ carry (columnSum f F) (F-12) = 1 ∧ carry (columnSum f F) 13 = 1))) ∨
       ((columnSum a A) 12 = 14 ∧ carry (columnSum a A) (A-12) = 1 ∧ carry (columnSum a A) 13 = 1 ∧
        (columnSum f F) 12 = 9 ∧ carry (columnSum f F) (F-12) = 1 ∧
        carry (columnSum f F) (F-13) = 1 ∧ carry (columnSum f F) 13 = 0))) ∧
    ((columnSum d L) 12 = 6 →
      (columnSum a A) 12 = 6 ∧ carry (columnSum a A) (A-12) = 0 ∧ carry (columnSum a A) 13 = 0 ∧
      (((columnSum f F) 12 = 2 ∧ carry (columnSum f F) (F-12) = 0 ∧ carry (columnSum f F) 13 = 0) ∨
       ((columnSum f F) 12 = 11 ∧ carry (columnSum f F) (F-12) = 1 ∧ carry (columnSum f F) 13 = 1))))
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 → Q 12 = 9 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    u 12=5 ∧ (
    u 13=9 ∧ T 13=9 ∧ R 13=9 ∧ Q 13=9 ∧
    carry u (L-(13+1))=1 ∧ carry T (L-(13+1))=0 ∧ carry R (L-(13+1))=1 ∧
    carry u (13+1)=0 ∧ carry T (13+1)=1 ∧ carry R (13+1)=0
    ) ∧ (
    carry Q (L-13)=1 ∧
    (Q 13=9 ∨ Q 13=10 ∨ Q 13=11 ∨ Q 13=14) ∧
    (S 13=0 ∨ S 13=1 ∨ S 13=4 ∨ S 13=9) ∧
    (Q 13=9 → carry Q (L-(13+1))=1 ∧ carry Q (13+1)=0 ∧
      S 13=9 ∧ carry S (L+1-(13+1))=0 ∧ Z 13=9 ∧
      carry Z (L+1-(13+1))=0 ∧ W 13=9 ∧ carry S (13+1)=1 ∧ carry Z (13+1)=1) ∧
    (Q 13=10 → carry Q (13+1)=1 ∧ S 13=0 ∧ carry S (13+1)=0 ∧
      Z 13=1+carry S (L+1-(13+1)) ∧
      W 13=3+2*carry S (L+1-(13+1))+carry Z (L+1-(13+1)) ∧ carry Z (13+1)=0) ∧
    (Q 13=11 → carry Q (13+1)=1 ∧ S 13=1 ∧ carry S (13+1)=0 ∧
      Z 13=3+carry S (L+1-(13+1)) ∧
      W 13=7+2*carry S (L+1-(13+1))+carry Z (L+1-(13+1)) ∧
      carry S (L+1-(13+1))+carry Z (L+1-(13+1))≤1 ∧ carry Z (13+1)=0) ∧
    (Q 13=14 → carry Q (13+1)=1 ∧ S 13=4 ∧ carry S (13+1)=0 ∧
      carry S (L+1-(13+1))=0 ∧ Z 13=9 ∧ carry Z (L+1-(13+1))=0 ∧
      W 13=9 ∧ carry Z (13+1)=1)
    ) ∧ (
    ∃ j, 14≤j ∧ j<L ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14) ∧
      Q (j-1)=9 ∧ carry Q j=0 ∧ carry Q (L-(j-1))=1 ∧
      carry S j=1 ∧ carry S (L+1-j)=0 ∧
      carry Z j=1 ∧ carry Z (L+1-j)=0 ∧
      (∀ k, 13≤k → k<j → Q k=9)
    )
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 → Q 12 = 9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
    (columnSum e E) 13 = 8 ∧ carry (columnSum e E) (E-13) = 0 ∧ carry (columnSum e E) 14 = 0 ∧
    (columnSum a A) 13 = 3 ∧ carry (columnSum a A) (A-13) = 0 ∧ carry (columnSum a A) 14 = 0 ∧
    (((columnSum f F) 13 = 2 ∧ carry (columnSum f F) (F-13) = 0 ∧ carry (columnSum f F) 14 = 0) ∨
     ((columnSum f F) 13 = 11 ∧ carry (columnSum f F) (F-13) = 1 ∧ carry (columnSum f F) 14 = 1) ∨
     ((columnSum f F) 13 = 13 ∧ carry (columnSum f F) (F-13) = 1 ∧ carry (columnSum f F) 14 = 1))
    ) := by
  have hparent := ElevenSixFourteenQSixteenFiveFourNineThirteen.actual196_q_sixteen_five_four_nine_thirteen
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
  intro h16 hU10 hQ11 hQ12 f a e F A E hf ha he
  change Q 5 = 16 at h16
  change u 10 = 5 at hU10
  change Q 11 = 4 at hQ11
  change Q 12 = 9 at hQ12
  have hIncoming := hparent.1
  have hFour := hIncoming.1
  have hAttachment := hFour.1.1.1
  have hL21 : 21 ≤ L := (hAttachment.2.1 (Or.inl h16)).1
  have hTail := hparent.2 h16 hU10 hQ11 hQ12
  have hU12 : columnSum d L 12 = 5 := hTail.1
  have hU13 : columnSum d L 13 = 9 := hTail.2.1.1
  have hPrevious := (hIncoming.2 h16 hU10 hQ11).2 f a e F A E hf ha he
  have hE12 : columnSum e E 12 = 10 := by
    have h := hPrevious.1
    rw [hU12] at h
    exact h
  exact canonical_four_nine_incoming_thirteen t f a e d F A E L hf ha he hd
    hL21 hp hU13 hE12 hPrevious.2.1 hPrevious.2.2.1
    (hPrevious.2.2.2.2.1 hU12)

#print axioms actual196_five_four_nine_incoming_thirteen

end P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourNineThirteen
