import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourTwelve

/-! SAME incoming12/13 correlations under the complete Q11=4 parent.
The modulo alternatives F12=10 and F12=11 are explicitly retained.
Source-only until original strict compilation, replay, and audit. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourThirteen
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

private theorem last_twelve_five_six
    (u e o el eb ebNext : Nat)
    (hu : u = 5 ∨ u = 6) (heLower : 4 ≤ e) (heUpper : e ≤ 18)
    (heb : eb ≤ 1) (hebNext : ebNext ≤ 1)
    (hreflection : eb = (e+ebNext)/10)
    (hcolumn : o+10*el = e)
    (hbalance : u = o+4+eb) :
    e = u+5 ∧ eb = 1 ∧ el = 1 := by
  have huUpper : u ≤ 6 := by
    rcases hu with h5 | h6 <;> omega
  have hebOne : eb = 1 := by
    by_cases hz : eb = 0
    · rw [hz] at hreflection hbalance
      have heSmall : e ≤ 9 := by omega
      have helZero : el = 0 := by omega
      omega
    · omega
  have heNine : 9 ≤ e := by omega
  have hoSmall : o ≤ 1 := by omega
  have helOne : el = 1 := by omega
  exact ⟨by omega,hebOne,helOne⟩

private theorem middle_twelve_five_six
    (u a o al ab abNext : Nat)
    (ha : a ≤ 14) (hab : ab ≤ 1) (habNext : abNext ≤ 1)
    (hreflection : ab = (a+abNext)/10)
    (hcolumn : o+10*al = a+1)
    (hbalance : o+ab = u+1) :
    (u = 5 →
      (a = 5 ∧ ab = 0 ∧ al = 0) ∨
      (a = 14 ∧ ab = 1 ∧ al = 1)) ∧
    (u = 6 → a = 6 ∧ ab = 0 ∧ al = 0) := by
  have hbCases : ab = 0 ∨ ab = 1 := by omega
  constructor
  · intro hFive
    rcases hbCases with hz | hone
    · have haSmall : a ≤ 9 := by omega
      have ho : o = 6 := by omega
      have hal : al = 0 := by omega
      exact Or.inl ⟨by omega,hz,hal⟩
    · have haLarge : 9 ≤ a := by omega
      have ho : o = 5 := by omega
      have hal : al = 1 := by omega
      exact Or.inr ⟨by omega,hone,hal⟩
  · intro hSix
    rcases hbCases with hz | hone
    · have haSmall : a ≤ 9 := by omega
      have ho : o = 7 := by omega
      have hal : al = 0 := by omega
      exact ⟨by omega,hz,hal⟩
    · have haLarge : 9 ≤ a := by omega
      have ho : o = 6 := by omega
      omega

private theorem first_twelve_five_six
    (a f o fl fb fbNext : Nat)
    (hf : f ≤ 18) (hfb : fb ≤ 1) (hfbNext : fbNext ≤ 1)
    (hreflection : fb = (f+fbNext)/10)
    (hcolumn : o+10*fl = f)
    (hbalance : a = o+4+fb) :
    (a = 5 →
      (f = 1 ∧ fb = 0 ∧ fl = 0) ∨
      (f = 10 ∧ fb = 1 ∧ fl = 1)) ∧
    (a = 14 → f = 9 ∧ fb = 1 ∧ fbNext = 1 ∧ fl = 0) ∧
    (a = 6 →
      (f = 2 ∧ fb = 0 ∧ fl = 0) ∨
      (f = 11 ∧ fb = 1 ∧ fl = 1)) := by
  have hbCases : fb = 0 ∨ fb = 1 := by omega
  refine ⟨?_,?_,?_⟩
  · intro hFive
    rcases hbCases with hz | hone
    · have hfSmall : f ≤ 9 := by omega
      have ho : o = 1 := by omega
      have hfl : fl = 0 := by omega
      exact Or.inl ⟨by omega,hz,hfl⟩
    · have hfLarge : 9 ≤ f := by omega
      have ho : o = 0 := by omega
      have hfl : fl = 1 := by omega
      exact Or.inr ⟨by omega,hone,hfl⟩
  · intro hFourteen
    rcases hbCases with hz | hone
    · have hfSmall : f ≤ 9 := by omega
      have ho : o = 10 := by omega
      omega
    · have ho : o = 9 := by omega
      have hfl : fl = 0 := by omega
      have hfNine : f = 9 := by omega
      have hfbNextOne : fbNext = 1 := by omega
      exact ⟨hfNine,hone,hfbNextOne,hfl⟩
  · intro hSix
    rcases hbCases with hz | hone
    · have hfSmall : f ≤ 9 := by omega
      have ho : o = 2 := by omega
      have hfl : fl = 0 := by omega
      exact Or.inl ⟨by omega,hz,hfl⟩
    · have hfLarge : 9 ≤ f := by omega
      have ho : o = 1 := by omega
      have hfl : fl = 1 := by omega
      exact Or.inr ⟨by omega,hone,hfl⟩

private theorem physical_incoming_four_twelve_thirteen
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hF : 12 < F) (hA : 12 < A) (hE : 13 < E)
    (hfg : carry f F = 1) (hag : carry a A = 1) (heg : carry e E = 1)
    (hfa12 : nextColumns f F 12 = a 12)
    (hae12 : nextColumns a A 12 = e 12)
    (heu12 : nextColumns e E 12 = u 12)
    (heu13 : nextColumns e E 13 = u 13)
    (hf11 : f 11 = 4) (hfl12 : carry f 12 = 0)
    (hfb11 : carry f (F-11) = 0)
    (ha11 : a 11 = 14) (hal12 : carry a 12 = 1)
    (hab11 : carry a (A-11) = 1)
    (he11 : e 11 = 4) (hel12 : carry e 12 = 0)
    (heb11 : carry e (E-11) = 0)
    (huCases : u 12 = 5 ∨ u 12 = 6) :
    (e) 12 = (u) 12+5 ∧
    carry (e) (E-12) = 1 ∧ carry (e) 13 = 1 ∧
    (u) 13 ≤ (u) 12+5 ∧
    ((u) 12 = 5 →
      (((a) 12 = 5 ∧ carry (a) (A-12) = 0 ∧ carry (a) 13 = 0 ∧
        (((f) 12 = 1 ∧ carry (f) (F-12) = 0 ∧ carry (f) 13 = 0) ∨
         ((f) 12 = 10 ∧ carry (f) (F-12) = 1 ∧ carry (f) 13 = 1))) ∨
       ((a) 12 = 14 ∧ carry (a) (A-12) = 1 ∧ carry (a) 13 = 1 ∧
        (f) 12 = 9 ∧ carry (f) (F-12) = 1 ∧
        carry (f) (F-13) = 1 ∧ carry (f) 13 = 0))) ∧
    ((u) 12 = 6 →
      (a) 12 = 6 ∧ carry (a) (A-12) = 0 ∧ carry (a) 13 = 0 ∧
      (((f) 12 = 2 ∧ carry (f) (F-12) = 0 ∧ carry (f) 13 = 0) ∨
       ((f) 12 = 11 ∧ carry (f) (F-12) = 1 ∧ carry (f) 13 = 1))) := by
  have hfOut := output_bounded f 12
  have hfBound : f 12 ≤ 18 := hf.2.2.1 12 hF
  have hfBack12 := carry_bounded f F hf.2.2.1 (F-12) (Nat.sub_le F 12)
  have hfBack13 := carry_bounded f F hf.2.2.1 (F-13) (Nat.sub_le F 13)
  have hfReflection := back_equation f F 12 hf hF
  change carry f (F-12) = (f 12+carry f (F-13))/10 at hfReflection
  have hfColumn := column_equation f 12
  change output f 12+10*carry f 13 = f 12+carry f 12 at hfColumn
  rw [hfl12,Nat.add_zero] at hfColumn
  have hfBalance := growth_identity f F 12 hf hfg (by decide) hF
  change nextColumns f F 12+10*carry f (F-11) =
    output f 12+f 11+carry f (F-12) at hfBalance
  rw [hfa12,hfb11,hf11] at hfBalance
  have hfBalance' : a 12 = output f 12+4+carry f (F-12) := by omega
  have haUpper : a 12 ≤ 14 := by omega
  have haBack12 := carry_bounded a A ha.2.2.1 (A-12) (Nat.sub_le A 12)
  have haBack13 := carry_bounded a A ha.2.2.1 (A-13) (Nat.sub_le A 13)
  have haReflection := back_equation a A 12 ha hA
  change carry a (A-12) = (a 12+carry a (A-13))/10 at haReflection
  have haColumn := column_equation a 12
  change output a 12+10*carry a 13 = a 12+carry a 12 at haColumn
  rw [hal12] at haColumn
  have haBalance := growth_identity a A 12 ha hag (by decide) hA
  change nextColumns a A 12+10*carry a (A-11) =
    output a 12+a 11+carry a (A-12) at haBalance
  rw [hae12,hab11,ha11] at haBalance
  have heLower : 4 ≤ e 12 := by omega
  have heBound : e 12 ≤ 18 := he.2.2.1 12 (by omega)
  have heBack12 := carry_bounded e E he.2.2.1 (E-12) (Nat.sub_le E 12)
  have heBack13 := carry_bounded e E he.2.2.1 (E-13) (Nat.sub_le E 13)
  have heReflection := back_equation e E 12 he (by omega)
  change carry e (E-12) = (e 12+carry e (E-13))/10 at heReflection
  have heColumn := column_equation e 12
  change output e 12+10*carry e 13 = e 12+carry e 12 at heColumn
  rw [hel12,Nat.add_zero] at heColumn
  have heBalance := growth_identity e E 12 he heg (by decide) (by omega)
  change nextColumns e E 12+10*carry e (E-11) =
    output e 12+e 11+carry e (E-12) at heBalance
  rw [heu12,heb11,he11] at heBalance
  have heBalance' : u 12 = output e 12+4+carry e (E-12) := by omega
  have hLast := last_twelve_five_six (u 12) (e 12) (output e 12)
    (carry e 13) (carry e (E-12)) (carry e (E-13))
    huCases heLower heBound heBack12 heBack13 heReflection heColumn heBalance'
  have heTwelve : e 12 = u 12+5 := hLast.1
  have hMiddleBalance :
      output a 12+carry a (A-12) = u 12+1 := by omega
  have hMiddle := middle_twelve_five_six (u 12) (a 12) (output a 12)
    (carry a 13) (carry a (A-12)) (carry a (A-13))
    haUpper haBack12 haBack13 haReflection haColumn hMiddleBalance
  have hFirst := first_twelve_five_six (a 12) (f 12) (output f 12)
    (carry f 13) (carry f (F-12)) (carry f (F-13))
    hfBound hfBack12 hfBack13 hfReflection hfColumn hfBalance'
  have heGrowth13 := growth_identity e E 13 he heg (by decide) hE
  change nextColumns e E 13+10*carry e (E-12) =
    output e 13+e 12+carry e (E-13) at heGrowth13
  rw [heu13,hLast.2.1] at heGrowth13
  have heOut13 := output_bounded e 13
  have hUpper : u 13 ≤ u 12+5 := by omega
  refine ⟨hLast.1,hLast.2.1,hLast.2.2,hUpper,?_,?_⟩
  · intro hFive
    rcases hMiddle.1 hFive with haFive | haFourteen
    · exact Or.inl ⟨haFive.1,haFive.2.1,haFive.2.2,hFirst.1 haFive.1⟩
    · obtain ⟨hfNine,hfbOne,hfbNextOne,hflZero⟩ := hFirst.2.1 haFourteen.1
      exact Or.inr ⟨haFourteen.1,haFourteen.2.1,haFourteen.2.2,
        hfNine,hfbOne,hfbNextOne,hflZero⟩
  · intro hSix
    obtain ⟨haSix,habZero,halZero⟩ := hMiddle.2 hSix
    exact ⟨haSix,habZero,halZero,hFirst.2.2 haSix⟩

private theorem canonical_incoming_four_twelve_thirteen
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
    (hF11 : columnSum f F 11 = 4) (hA11 : columnSum a A 11 = 14)
    (hE11 : columnSum e E 11 = 4)
    (hCases : columnSum d L 12 = 5 ∨ columnSum d L 12 = 6) :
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
       ((columnSum f F) 12 = 11 ∧ carry (columnSum f F) (F-12) = 1 ∧ carry (columnSum f F) 13 = 1))) := by
  have hIncoming := ElevenSixFourteenIncomingFiveExit.actual196_same_predecessors_five_exit
    t f a e d F A E L hf ha he hd (by omega) hp hU6 hU7 hU8 hU9
  have hExit := hIncoming.2 hU10
  obtain ⟨_hF12,_ha9,_hf8,_hf9,_hf10,_ha10,_he10,_hfLow10,hFL11,
    _hfBack10,hFB11,_haLow10,hAL11,_haBack10,hAB11,
    _heLow10,hEL11,_he11,_hf11Bound,_ha11,_hu11,_hLower,_hUpper,hCond⟩ := hExit
  obtain ⟨_heSmall,_hfSmall,hEB11,_huRelation,_heLower⟩ := hCond (by omega)
  have hFL12 : carry (columnSum f F) 12 = 0 := by
    change (columnSum f F 11+carry (columnSum f F) 11)/10 = 0
    rw [hF11,hFL11]
  have hAL12 : carry (columnSum a A) 12 = 1 := by
    change (columnSum a A 11+carry (columnSum a A) 11)/10 = 1
    rw [hA11,hAL11]
  have hEL12 : carry (columnSum e E) 12 = 0 := by
    change (columnSum e E 11+carry (columnSum e E) 11)/10 = 0
    rw [hE11,hEL11]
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
  have hFroom : 12 < F := by omega
  have hAroom : 12 < A := by omega
  have hEroom : 13 < E := by omega
  exact physical_incoming_four_twelve_thirteen (columnSum f F)
    (columnSum a A) (columnSum e E) (columnSum d L) F A E
    hfAdm haAdm heAdm hFroom hAroom hEroom hfg hag heg
    (hfa 12 (by omega)) (hae 12 (by omega))
    (heu 12 (by omega)) (heu 13 (by omega))
    hF11 hFL12 hFB11 hA11 hAL12 hAB11 hE11 hEL12 hEB11 hCases

theorem actual196_five_four_incoming_thirteen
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
    ) := by
  have hparent := ElevenSixFourteenQSixteenFiveFourTwelve.actual196_q_sixteen_five_four_twelve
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
  intro h16 hU10 hQ11
  change Q 5 = 16 at h16
  change u 10 = 5 at hU10
  change Q 11 = 4 at hQ11
  have hCases : u 12 = 5 ∨ u 12 = 6 := (hparent.2 h16 hU10 hQ11).1.1
  have hFiveTwo := hparent.1
  have hNext := hFiveTwo.1.2 h16 hU10
  have hAttachment := hFiveTwo.1.1
  have hFuture := hAttachment.1
  have hhigh : Q 5 = 16 ∨ Q 5 = 17 := Or.inl h16
  have hL21 : 21 ≤ L := (hAttachment.2.1 hhigh).1
  have hU6 : u 6 = 9 := (hFuture.1.1.1.1.2.2.2.1 h16).1
  have hU7 : u 7 = 9 := (hFuture.1.1.1.2 hhigh).2.1
  have hU8 : u 8 = 9 := (hFuture.1.1.2 hhigh).2.1
  have hU9 : u 9 = 9 := (hFuture.1.2 hhigh).2.1
  have hU11 : u 11 = 10 := hNext.2.1.1
  have hUniversal :
      ∀ (f a e : Nat → Nat) (F A E : Nat),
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
       ((columnSum f F) 12 = 11 ∧ carry (columnSum f F) (F-12) = 1 ∧ carry (columnSum f F) 13 = 1))) := by
    intro f a e F A E hf ha he
    have hColumns := hNext.2.2 f a e F A E hf ha he
    exact canonical_incoming_four_twelve_thirteen t f a e d F A E L
      hf ha he hd hL21 hp hU6 hU7 hU8 hU9 hU10 hU11
      hColumns.1 hColumns.2.1 hColumns.2.2 hCases
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  have hForBound := hUniversal f a e F A E hf ha he
  exact ⟨hForBound.2.2.2.1,hUniversal⟩

end P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourThirteen

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourThirteen.actual196_five_four_incoming_thirteen
