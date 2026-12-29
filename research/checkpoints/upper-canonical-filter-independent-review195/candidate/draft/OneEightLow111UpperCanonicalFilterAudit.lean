import OneEightLow111UpperCanonicalFilter

namespace P196.Research.OneEightLow111UpperCanonicalFilterLiteral
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.EightSeventeenExitPorts
open P196.Research.EightSeventeenFourteenMatchedReturn
open P196.Research.OneEightLow111Corridor
open P196.Research.OneEightLow111LowerReturn
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111ZeroNineFutureEntry
open P196.Research.OneEightLow111ZeroPositiveMatchedReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_matched_large_zero_low_two_high_zero_impossible
    (P U : Nat → Nat) (W L k base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hcU : carry U L=0) (room : k+1<W)
    (baseLower : 6≤base) (baseUpper : base≤9)
    (matched : (P k = base + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)))
    (low : carry U (k+1)=0)
    (uBack : carry U (L-(k+1))=0)
    (tBack : carry (nextColumns U L) (L-(k+1))=0) : False := by
  exact P196.Research.OneEightLow111UpperCanonicalFilter.same_matched_large_zero_low_two_high_zero_impossible P U W L k base hP hU hT hLW hGrowP hPU hcU room baseLower baseUpper matched low uBack tBack

theorem literal_same_resolved_rows_canonical_filter
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hcU : carry U L=0) (room : k+1<W)
    (rows : (((∃ base, (base=8 ∨ base=9) ∧ (P k = base + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ P k=base+9 ∧
      carry P (k+1)=1 ∧ carry P (W-k)=1 ∧ U k+1=base) ∧
    (U k=7 ∨ U k=8) ∧
    carry U k=1 ∧ carry (nextColumns U L) k=0 ∧
    carry (nextColumns (nextColumns U L) L) k=0 ∧
    carry U (L-k)=0 ∧ carry (nextColumns U L) (L-k)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  (U k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U k=6 ∧ T k=14 ∧ R k=9 ∧ Q k=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U k=7 ∧ T k=15+a ∧ R k=10+2*a+b ∧ Q k=4*a+2*b+c) ∨
  (U k=8 ∧ T k=17+a ∧ R k=14+2*a+b ∧ Q k=8+4*a+2*b+c) ∨
  (U k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ a=0 ∧ b=1 ∧ c=1))) ∨
  ((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P k = base + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ U k=5+base) ∧
    carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
    carry (nextColumns (nextColumns U L) L) k=0 ∧
    carry U (L-k)=0 ∧ carry (nextColumns U L) (L-k)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  (U k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U k=7 ∧ T k=14+a ∧ R k=8+2*a+b ∧ Q k=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U k=8 ∧ T k=16+a ∧ R k=12+2*a+b ∧ Q k=4+4*a+2*b+c) ∨
  (U k=9 ∧ T k=18 ∧ R k=16+b ∧ Q k=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P k = base + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ P k=base ∧
      carry P (k+1)=0 ∧ carry P (W-k)=0 ∧ U k=base+10) ∧
    (U k=17 ∨ U k=18) ∧ (
  (U k=9 ∨ U k=14 ∨ U k=17 ∨ U k=18) ∧
  carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) k=0 ∧
  carry U (L-k)=1 ∧ carry (nextColumns U L) (L-k)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
  nextColumns U L k=U k%10+(U k+carry U (L-(k+1)))%10 ∧
  nextColumns (nextColumns U L) L k=
    nextColumns U L k%10+
      (nextColumns U L k+carry (nextColumns U L) (L-(k+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=
    nextColumns (nextColumns U L) L k%10+
      (nextColumns (nextColumns U L) L k+
        carry (nextColumns (nextColumns U L) L) (L-(k+1)))%10 ∧
  ((U k=9 ∨ U k=14) →
    nextColumns U L k=9 ∧ nextColumns (nextColumns U L) L k=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
    carry U (L-(k+1))=1 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(k+1))=1))))) :
    (((∃ base, (base=8 ∨ base=9) ∧ (P k = base + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ P k=base+9 ∧
      carry P (k+1)=1 ∧ carry P (W-k)=1 ∧ U k+1=base) ∧
    (U k=7 ∨ U k=8) ∧
    carry U k=1 ∧ carry (nextColumns U L) k=0 ∧
    carry (nextColumns (nextColumns U L) L) k=0 ∧
    carry U (L-k)=0 ∧ carry (nextColumns U L) (L-k)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  (U k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U k=6 ∧ T k=14 ∧ R k=9 ∧ Q k=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U k=7 ∧ T k=15+a ∧ R k=10+2*a+b ∧ Q k=4*a+2*b+c) ∨
  (U k=8 ∧ T k=17+a ∧ R k=14+2*a+b ∧ Q k=8+4*a+2*b+c) ∨
  (U k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ a=0 ∧ b=1 ∧ c=1))) ∨
  ((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P k = base + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ U k=5+base) ∧
    carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
    carry (nextColumns (nextColumns U L) L) k=0 ∧
    carry U (L-k)=0 ∧ carry (nextColumns U L) (L-k)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  (U k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U k=7 ∧ T k=14+a ∧ R k=8+2*a+b ∧ Q k=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U k=8 ∧ T k=16+a ∧ R k=12+2*a+b ∧ Q k=4+4*a+2*b+c) ∨
  (U k=9 ∧ T k=18 ∧ R k=16+b ∧ Q k=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P k = base + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ P k=base ∧
      carry P (k+1)=0 ∧ carry P (W-k)=0 ∧ U k=base+10) ∧
    (U k=17 ∨ U k=18) ∧ (
  (U k=9 ∨ U k=14 ∨ U k=17 ∨ U k=18) ∧
  carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) k=0 ∧
  carry U (L-k)=1 ∧ carry (nextColumns U L) (L-k)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
  nextColumns U L k=U k%10+(U k+carry U (L-(k+1)))%10 ∧
  nextColumns (nextColumns U L) L k=
    nextColumns U L k%10+
      (nextColumns U L k+carry (nextColumns U L) (L-(k+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=
    nextColumns (nextColumns U L) L k%10+
      (nextColumns (nextColumns U L) L k+
        carry (nextColumns (nextColumns U L) L) (L-(k+1)))%10 ∧
  ((U k=9 ∨ U k=14) →
    nextColumns U L k=9 ∧ nextColumns (nextColumns U L) L k=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
    carry U (L-(k+1))=1 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(k+1))=1)))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L k=9 →
        (((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P k = base + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ U k=5+base) ∧
    carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
    carry (nextColumns (nextColumns U L) L) k=0 ∧
    carry U (L-k)=0 ∧ carry (nextColumns U L) (L-k)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  (U k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U k=7 ∧ T k=14+a ∧ R k=8+2*a+b ∧ Q k=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U k=8 ∧ T k=16+a ∧ R k=12+2*a+b ∧ Q k=4+4*a+2*b+c) ∨
  (U k=9 ∧ T k=18 ∧ R k=16+b ∧ Q k=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P k = base + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ P k=base ∧
      carry P (k+1)=0 ∧ carry P (W-k)=0 ∧ U k=base+10) ∧
    (U k=17 ∨ U k=18) ∧ (
  (U k=9 ∨ U k=14 ∨ U k=17 ∨ U k=18) ∧
  carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) k=0 ∧
  carry U (L-k)=1 ∧ carry (nextColumns U L) (L-k)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
  nextColumns U L k=U k%10+(U k+carry U (L-(k+1)))%10 ∧
  nextColumns (nextColumns U L) L k=
    nextColumns U L k%10+
      (nextColumns U L k+carry (nextColumns U L) (L-(k+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=
    nextColumns (nextColumns U L) L k%10+
      (nextColumns (nextColumns U L) L k+
        carry (nextColumns (nextColumns U L) L) (L-(k+1)))%10 ∧
  ((U k=9 ∨ U k=14) →
    nextColumns U L k=9 ∧ nextColumns (nextColumns U L) L k=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
    carry U (L-(k+1))=1 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(k+1))=1))))) := by
  exact P196.Research.OneEightLow111UpperCanonicalFilter.same_resolved_rows_canonical_filter P U W L k hP hU hT hR hLW hGrowP hPU hcU room rows

theorem literal_same_lower_resolved_return_canonical_filter
    (A P U : Nat → Nat) (V W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hcU : carry U L=0)
    (retained : (∃ lowerFinish lowerBase, ((i+2<lowerFinish ∧ lowerFinish+1<W ∧ lowerFinish<V ∧
    (lowerBase=4 ∨ lowerBase=7 ∨ lowerBase=8) ∧
    (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ P lowerFinish=lowerBase ∧
    carry P (lowerFinish+1)=0 ∧ carry P (W-lowerFinish)=0 ∧
    U lowerFinish=lowerBase+10 ∧
    (U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
    (
  (U lowerFinish=9 ∨ U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
  carry U lowerFinish=0 ∧ carry (nextColumns U L) lowerFinish=0 ∧
  carry (nextColumns (nextColumns U L) L) lowerFinish=0 ∧
  carry U (L-lowerFinish)=1 ∧ carry (nextColumns U L) (L-lowerFinish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-lowerFinish)=1 ∧
  nextColumns U L lowerFinish=U lowerFinish%10+(U lowerFinish+carry U (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns U L) L lowerFinish=
    nextColumns U L lowerFinish%10+
      (nextColumns U L lowerFinish+carry (nextColumns U L) (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=
    nextColumns (nextColumns U L) L lowerFinish%10+
      (nextColumns (nextColumns U L) L lowerFinish+
        carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1)))%10 ∧
  ((U lowerFinish=9 ∨ U lowerFinish=14) →
    nextColumns U L lowerFinish=9 ∧ nextColumns (nextColumns U L) L lowerFinish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=9 ∧
    carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A lowerFinish = base + 9 * carry A (V - lowerFinish) ∧
  carry A (lowerFinish + 1) = carry A (V - lowerFinish))) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 1 ∧ carry A (V - lowerFinish) = 0) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 0 ∧ carry A (V - lowerFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((lowerFinish=(i+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1) ∨
   ((i+2)+1<lowerFinish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1)))) ∧
    (i+1<lowerFinish ∧ lowerFinish<W ∧ lowerBase≤8 ∧
      (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ U lowerFinish=lowerBase+10 ∧
      (∀ s, i+1≤s → s<lowerFinish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (i+1<s → U s=9))) ∧
    (∀ s, i+2≤s → s<lowerFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (i+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠17) ∧
  (
  (U lowerFinish=17 →
    ¬(carry U (L-(lowerFinish+1))=0 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1) ∧
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧
  (U lowerFinish=18 →
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=0))))) ∧
    (U lowerFinish=14 →
      (∃ noSixFinish noSixBase, (((lowerFinish+1)<noSixFinish ∧ noSixFinish+1<W ∧ noSixFinish<V ∧
    (noSixBase=5 ∨ noSixBase=7 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (P noSixFinish = noSixBase + 9 * carry P (W - noSixFinish) ∧
  carry P (noSixFinish + 1) = carry P (W - noSixFinish)) ∧ P noSixFinish=noSixBase+9 ∧
    carry P (noSixFinish+1)=1 ∧ carry P (W-noSixFinish)=1 ∧ U noSixFinish+1=noSixBase ∧
    (U noSixFinish=4 ∨ U noSixFinish=6 ∨ U noSixFinish=7 ∨ U noSixFinish=8) ∧
    carry U noSixFinish=1 ∧ carry (nextColumns U L) noSixFinish=0 ∧
    carry (nextColumns (nextColumns U L) L) noSixFinish=0 ∧
    carry U (L-noSixFinish)=0 ∧ carry (nextColumns U L) (L-noSixFinish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-noSixFinish)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(noSixFinish+1))
  let b := carry T (L-(noSixFinish+1))
  let c := carry R (L-(noSixFinish+1))
  (U noSixFinish=4 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=6 ∧ T noSixFinish=14 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=7 ∧ T noSixFinish=15+a ∧ R noSixFinish=10+2*a+b ∧ Q noSixFinish=4*a+2*b+c) ∨
  (U noSixFinish=8 ∧ T noSixFinish=17+a ∧ R noSixFinish=14+2*a+b ∧ Q noSixFinish=8+4*a+2*b+c) ∨
  (U noSixFinish=9 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1)) ∧ ((∃ base, base ≤ 9 ∧ (A noSixFinish = base + 9 * carry A (V - noSixFinish) ∧
  carry A (noSixFinish + 1) = carry A (V - noSixFinish))) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 1 ∧ carry A (V - noSixFinish) = 0) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 0 ∧ carry A (V - noSixFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1)))) ∧
    (∀ s, (lowerFinish+1)≤s → s<noSixFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (
  (U s=9 ∨ U s=14) ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=1 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=0 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))) ∧
    (∀ s, (lowerFinish+1)<s → s<noSixFinish → U s=9)) ∧
    U noSixFinish≠6 ∧
    (noSixBase=5 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (U noSixFinish=4 ∨ U noSixFinish=7 ∨ U noSixFinish=8)) ∧
    (∃ resolved, noSixFinish≤resolved ∧ resolved+1<W ∧ resolved<V ∧
    ((∃ base, base ≤ 9 ∧ (A resolved = base + 9 * carry A (V - resolved) ∧
  carry A (resolved + 1) = carry A (V - resolved))) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 1 ∧ carry A (V - resolved) = 0) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 0 ∧ carry A (V - resolved) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=((nextColumns (nextColumns (nextColumns U L) L) L) resolved+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1)))) ∧ (((∃ base, (base=8 ∨ base=9) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base+9 ∧
      carry P (resolved+1)=1 ∧ carry P (W-resolved)=1 ∧ U resolved+1=base) ∧
    (U resolved=7 ∨ U resolved=8) ∧
    carry U resolved=1 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U resolved=6 ∧ T resolved=14 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=15+a ∧ R resolved=10+2*a+b ∧ Q resolved=4*a+2*b+c) ∨
  (U resolved=8 ∧ T resolved=17+a ∧ R resolved=14+2*a+b ∧ Q resolved=8+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1))) ∨
  ((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ U resolved=5+base) ∧
    carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=14+a ∧ R resolved=8+2*a+b ∧ Q resolved=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U resolved=8 ∧ T resolved=16+a ∧ R resolved=12+2*a+b ∧ Q resolved=4+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=18 ∧ R resolved=16+b ∧ Q resolved=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base ∧
      carry P (resolved+1)=0 ∧ carry P (W-resolved)=0 ∧ U resolved=base+10) ∧
    (U resolved=17 ∨ U resolved=18) ∧ (
  (U resolved=9 ∨ U resolved=14 ∨ U resolved=17 ∨ U resolved=18) ∧
  carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
  carry (nextColumns (nextColumns U L) L) resolved=0 ∧
  carry U (L-resolved)=1 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
  nextColumns U L resolved=U resolved%10+(U resolved+carry U (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns U L) L resolved=
    nextColumns U L resolved%10+
      (nextColumns U L resolved+carry (nextColumns U L) (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L resolved=
    nextColumns (nextColumns U L) L resolved%10+
      (nextColumns (nextColumns U L) L resolved+
        carry (nextColumns (nextColumns U L) L) (L-(resolved+1)))%10 ∧
  ((U resolved=9 ∨ U resolved=14) →
    nextColumns U L resolved=9 ∧ nextColumns (nextColumns U L) L resolved=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L resolved=9 ∧
    carry U (L-(resolved+1))=1 ∧ carry (nextColumns U L) (L-(resolved+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(resolved+1))=1))))))))) :
    (∃ lowerFinish lowerBase, ((i+2<lowerFinish ∧ lowerFinish+1<W ∧ lowerFinish<V ∧
    (lowerBase=4 ∨ lowerBase=7 ∨ lowerBase=8) ∧
    (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ P lowerFinish=lowerBase ∧
    carry P (lowerFinish+1)=0 ∧ carry P (W-lowerFinish)=0 ∧
    U lowerFinish=lowerBase+10 ∧
    (U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
    (
  (U lowerFinish=9 ∨ U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
  carry U lowerFinish=0 ∧ carry (nextColumns U L) lowerFinish=0 ∧
  carry (nextColumns (nextColumns U L) L) lowerFinish=0 ∧
  carry U (L-lowerFinish)=1 ∧ carry (nextColumns U L) (L-lowerFinish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-lowerFinish)=1 ∧
  nextColumns U L lowerFinish=U lowerFinish%10+(U lowerFinish+carry U (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns U L) L lowerFinish=
    nextColumns U L lowerFinish%10+
      (nextColumns U L lowerFinish+carry (nextColumns U L) (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=
    nextColumns (nextColumns U L) L lowerFinish%10+
      (nextColumns (nextColumns U L) L lowerFinish+
        carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1)))%10 ∧
  ((U lowerFinish=9 ∨ U lowerFinish=14) →
    nextColumns U L lowerFinish=9 ∧ nextColumns (nextColumns U L) L lowerFinish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=9 ∧
    carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A lowerFinish = base + 9 * carry A (V - lowerFinish) ∧
  carry A (lowerFinish + 1) = carry A (V - lowerFinish))) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 1 ∧ carry A (V - lowerFinish) = 0) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 0 ∧ carry A (V - lowerFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((lowerFinish=(i+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1) ∨
   ((i+2)+1<lowerFinish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1)))) ∧
    (i+1<lowerFinish ∧ lowerFinish<W ∧ lowerBase≤8 ∧
      (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ U lowerFinish=lowerBase+10 ∧
      (∀ s, i+1≤s → s<lowerFinish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (i+1<s → U s=9))) ∧
    (∀ s, i+2≤s → s<lowerFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (i+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠17) ∧
  (
  (U lowerFinish=17 →
    ¬(carry U (L-(lowerFinish+1))=0 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1) ∧
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧
  (U lowerFinish=18 →
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=0))))) ∧
    (U lowerFinish=14 →
      (∃ noSixFinish noSixBase, (((lowerFinish+1)<noSixFinish ∧ noSixFinish+1<W ∧ noSixFinish<V ∧
    (noSixBase=5 ∨ noSixBase=7 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (P noSixFinish = noSixBase + 9 * carry P (W - noSixFinish) ∧
  carry P (noSixFinish + 1) = carry P (W - noSixFinish)) ∧ P noSixFinish=noSixBase+9 ∧
    carry P (noSixFinish+1)=1 ∧ carry P (W-noSixFinish)=1 ∧ U noSixFinish+1=noSixBase ∧
    (U noSixFinish=4 ∨ U noSixFinish=6 ∨ U noSixFinish=7 ∨ U noSixFinish=8) ∧
    carry U noSixFinish=1 ∧ carry (nextColumns U L) noSixFinish=0 ∧
    carry (nextColumns (nextColumns U L) L) noSixFinish=0 ∧
    carry U (L-noSixFinish)=0 ∧ carry (nextColumns U L) (L-noSixFinish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-noSixFinish)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(noSixFinish+1))
  let b := carry T (L-(noSixFinish+1))
  let c := carry R (L-(noSixFinish+1))
  (U noSixFinish=4 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=6 ∧ T noSixFinish=14 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=7 ∧ T noSixFinish=15+a ∧ R noSixFinish=10+2*a+b ∧ Q noSixFinish=4*a+2*b+c) ∨
  (U noSixFinish=8 ∧ T noSixFinish=17+a ∧ R noSixFinish=14+2*a+b ∧ Q noSixFinish=8+4*a+2*b+c) ∨
  (U noSixFinish=9 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1)) ∧ ((∃ base, base ≤ 9 ∧ (A noSixFinish = base + 9 * carry A (V - noSixFinish) ∧
  carry A (noSixFinish + 1) = carry A (V - noSixFinish))) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 1 ∧ carry A (V - noSixFinish) = 0) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 0 ∧ carry A (V - noSixFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1)))) ∧
    (∀ s, (lowerFinish+1)≤s → s<noSixFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (
  (U s=9 ∨ U s=14) ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=1 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=0 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))) ∧
    (∀ s, (lowerFinish+1)<s → s<noSixFinish → U s=9)) ∧
    U noSixFinish≠6 ∧
    (noSixBase=5 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (U noSixFinish=4 ∨ U noSixFinish=7 ∨ U noSixFinish=8)) ∧
    (∃ resolved, (noSixFinish≤resolved ∧ resolved+1<W ∧ resolved<V ∧
    ((∃ base, base ≤ 9 ∧ (A resolved = base + 9 * carry A (V - resolved) ∧
  carry A (resolved + 1) = carry A (V - resolved))) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 1 ∧ carry A (V - resolved) = 0) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 0 ∧ carry A (V - resolved) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=((nextColumns (nextColumns (nextColumns U L) L) L) resolved+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1)))) ∧ (((∃ base, (base=8 ∨ base=9) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base+9 ∧
      carry P (resolved+1)=1 ∧ carry P (W-resolved)=1 ∧ U resolved+1=base) ∧
    (U resolved=7 ∨ U resolved=8) ∧
    carry U resolved=1 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U resolved=6 ∧ T resolved=14 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=15+a ∧ R resolved=10+2*a+b ∧ Q resolved=4*a+2*b+c) ∨
  (U resolved=8 ∧ T resolved=17+a ∧ R resolved=14+2*a+b ∧ Q resolved=8+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1))) ∨
  ((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ U resolved=5+base) ∧
    carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=14+a ∧ R resolved=8+2*a+b ∧ Q resolved=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U resolved=8 ∧ T resolved=16+a ∧ R resolved=12+2*a+b ∧ Q resolved=4+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=18 ∧ R resolved=16+b ∧ Q resolved=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base ∧
      carry P (resolved+1)=0 ∧ carry P (W-resolved)=0 ∧ U resolved=base+10) ∧
    (U resolved=17 ∨ U resolved=18) ∧ (
  (U resolved=9 ∨ U resolved=14 ∨ U resolved=17 ∨ U resolved=18) ∧
  carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
  carry (nextColumns (nextColumns U L) L) resolved=0 ∧
  carry U (L-resolved)=1 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
  nextColumns U L resolved=U resolved%10+(U resolved+carry U (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns U L) L resolved=
    nextColumns U L resolved%10+
      (nextColumns U L resolved+carry (nextColumns U L) (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L resolved=
    nextColumns (nextColumns U L) L resolved%10+
      (nextColumns (nextColumns U L) L resolved+
        carry (nextColumns (nextColumns U L) L) (L-(resolved+1)))%10 ∧
  ((U resolved=9 ∨ U resolved=14) →
    nextColumns U L resolved=9 ∧ nextColumns (nextColumns U L) L resolved=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L resolved=9 ∧
    carry U (L-(resolved+1))=1 ∧ carry (nextColumns U L) (L-(resolved+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(resolved+1))=1))))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L resolved=9 →
      (((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ U resolved=5+base) ∧
    carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=14+a ∧ R resolved=8+2*a+b ∧ Q resolved=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U resolved=8 ∧ T resolved=16+a ∧ R resolved=12+2*a+b ∧ Q resolved=4+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=18 ∧ R resolved=16+b ∧ Q resolved=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base ∧
      carry P (resolved+1)=0 ∧ carry P (W-resolved)=0 ∧ U resolved=base+10) ∧
    (U resolved=17 ∨ U resolved=18) ∧ (
  (U resolved=9 ∨ U resolved=14 ∨ U resolved=17 ∨ U resolved=18) ∧
  carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
  carry (nextColumns (nextColumns U L) L) resolved=0 ∧
  carry U (L-resolved)=1 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
  nextColumns U L resolved=U resolved%10+(U resolved+carry U (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns U L) L resolved=
    nextColumns U L resolved%10+
      (nextColumns U L resolved+carry (nextColumns U L) (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L resolved=
    nextColumns (nextColumns U L) L resolved%10+
      (nextColumns (nextColumns U L) L resolved+
        carry (nextColumns (nextColumns U L) L) (L-(resolved+1)))%10 ∧
  ((U resolved=9 ∨ U resolved=14) →
    nextColumns U L resolved=9 ∧ nextColumns (nextColumns U L) L resolved=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L resolved=9 ∧
    carry U (L-(resolved+1))=1 ∧ carry (nextColumns U L) (L-(resolved+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(resolved+1))=1))))))))) := by
  exact P196.Research.OneEightLow111UpperCanonicalFilter.same_lower_resolved_return_canonical_filter A P U V W L i hP hU hT hR hLW hGrowP hPU hcU retained

theorem literal_same_complete_phase_b_zero_fourteen_canonical_filtered_return
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hPhase : ((∃ base, base≤9 ∧ (A i=base+9*carry A (V-i) ∧ carry A (i+1)=carry A (V-i))) ∨
  (A i=9 ∧ carry A (i+1)=1 ∧ carry A (V-i)=0) ∨
  (A i=9 ∧ carry A (i+1)=0 ∧ carry A (V-i)=1)))
    (hBoundary : (i+1<W ∧
  ((P i=1 ∨ P i=10) ∨ (P i=8 ∨ P i=17)) ∧
  carry P (i+1)=P i/10 ∧ carry P (W-i)=P i/10 ∧
  carry U (i+1)=0 ∧
  carry (nextColumns U L) (i+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
  carry U (L-(i+1))=1 ∧
  carry (nextColumns U L) (L-(i+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(i+1))=0))
    (hFuture : ((nextColumns (nextColumns (nextColumns U L) L) L) i=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) i=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (i+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (i+1)=0)) :
    ((((((((∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11)) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)))) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10))))) ∧
    (∃ j, (i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2)))))))))) ∧
    (∃ j, ((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W))) ∧
    (∃ j, (((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))))) ∧
    (∃ j, ((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))))) ∧
    (∃ j, (((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → (∃ finishIndex, (exit+1)≤finishIndex ∧ finishIndex+1<W ∧ (∃ base, 1≤base ∧ base≤9 ∧ (P (finishIndex+1) = base + 9 * carry P (W - (finishIndex+1)) ∧
  carry P ((finishIndex+1) + 1) = carry P (W - (finishIndex+1))) ∧
    (((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 1 ∧ carry P (W - finishIndex) = 0) ∧ base≤8 ∧ U (finishIndex+1)=base+10) ∨
     ((P finishIndex = 0 + 9 * carry P (W - finishIndex) ∧
  carry P (finishIndex + 1) = carry P (W - finishIndex)) ∧ U (finishIndex+1)=base) ∨
     ((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 0 ∧ carry P (W - finishIndex) = 1) ∧ U (finishIndex+1)+1=base))) ∧
    (∀ s, (exit+1)≤s → s≤finishIndex → ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∨ (P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∨ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1))) ∧
    (∀ s, (exit+1)≤s → s<finishIndex → (((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 1 ∧ carry P (W - (s+1)) = 0) ∧ U (s+1)=9) ∨
  ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=10) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=0) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=10) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=9)))))))) ∧
    (∃ j, ((((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9)))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → (∃ finishIndex, (exit+1)≤finishIndex ∧ finishIndex+1<W ∧ (∃ base, 1≤base ∧ base≤9 ∧ (P (finishIndex+1) = base + 9 * carry P (W - (finishIndex+1)) ∧
  carry P ((finishIndex+1) + 1) = carry P (W - (finishIndex+1))) ∧
    (((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 1 ∧ carry P (W - finishIndex) = 0) ∧ base≤8 ∧ U (finishIndex+1)=base+10) ∨
     ((P finishIndex = 0 + 9 * carry P (W - finishIndex) ∧
  carry P (finishIndex + 1) = carry P (W - finishIndex)) ∧ U (finishIndex+1)=base) ∨
     ((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 0 ∧ carry P (W - finishIndex) = 1) ∧ U (finishIndex+1)+1=base))) ∧
    (∀ s, (exit+1)≤s → s≤finishIndex → ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∨ (P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∨ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1))) ∧
    (∀ s, (exit+1)≤s → s<finishIndex → (((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 1 ∧ carry P (W - (s+1)) = 0) ∧ U (s+1)=9) ∨
  ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=10) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=0) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=10) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=9))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      ((P exit = 1 + 9 * carry P (W - exit) ∧
  carry P (exit + 1) = carry P (W - exit)) ∧ U (exit+1)≠9 ∧
  (exit+2<W ∧
    (((U (exit+1))=0 ∧ (nextColumns U L (exit+1))=1+(carry U (L-(exit+2))) ∧ (nextColumns (nextColumns U L) L (exit+1))=3+2*(carry U (L-(exit+2)))+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=7+4*(carry U (L-(exit+2)))+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=3 ∧ (nextColumns (nextColumns U L) L (exit+1))=7+(carry (nextColumns U L) (L-(exit+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=15+2*(carry (nextColumns U L) (L-(exit+2)))+(carry (nextColumns (nextColumns U L) L) (L-(exit+2)))) ∨
  ((U (exit+1))=1 ∧ (carry U (L-(exit+2)))=1 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=4 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=4 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9) ∨
  ((U (exit+1))=9 ∧ (carry U (L-(exit+2)))=0 ∧ (carry (nextColumns U L) (L-(exit+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(exit+2)))=0 ∧ (nextColumns U L (exit+1))=9 ∧ (nextColumns (nextColumns U L) L (exit+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (exit+1))=9)) ∧
    (((U (exit+1))=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0)) ∨
  ((U (exit+1))=1 ∧ (P (exit+1) = 0 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=4 ∧ (P (exit+1) = 3 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1)))) ∨
  ((U (exit+1))=9 ∧ (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))))) ∧
    carry U (L-(exit+2))≤1 ∧ carry (nextColumns U L) (L-(exit+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))≤1 ∧
    carry U (exit+2)=(U (exit+1)+1)/10 ∧
    carry (nextColumns U L) (exit+2)=(nextColumns U L (exit+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (exit+2)=(nextColumns (nextColumns U L) L (exit+1)+1)/10 ∧
    (U (exit+1)=9 → (P (exit+1) = 8 + 9 * carry P (W - (exit+1)) ∧
  carry P ((exit+1) + 1) = carry P (W - (exit+1))) ∧ (U (exit+1)=9 ∧ nextColumns U L (exit+1)=9 ∧
  nextColumns (nextColumns U L) L (exit+1)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=9) ∧
      carry U (exit+2)=1 ∧ carry (nextColumns U L) (exit+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (exit+2)=1 ∧
      carry U (L-(exit+2))=0 ∧ carry (nextColumns U L) (L-(exit+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(exit+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (exit+1)≠17 ∧
  (U (exit+1)=0 ∨ U (exit+1)=1 ∨ U (exit+1)=4)) ∧ ((∃ base, base ≤ 9 ∧ (A (exit+1) = base + 9 * carry A (V - (exit+1)) ∧
  carry A ((exit+1) + 1) = carry A (V - (exit+1)))) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 1 ∧ carry A (V - (exit+1)) = 0) ∨ (A (exit+1) = 9 ∧ carry A ((exit+1) + 1) = 0 ∧ carry A (V - (exit+1)) = 1)) ∧
      (∀ k, j+3≤k → k≤exit →
        ((k<W ∧ ((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∨ (P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k))) ∧ (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9) ∧
  carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base ≤ 9 ∧ (A k = base + 9 * carry A (V - k) ∧
  carry A (k + 1) = carry A (V - k))) ∨ (A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0) ∨ (A k = 9 ∧ carry A (k + 1) = 0 ∧ carry A (V - k) = 1)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → ((((P k = 1 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 8 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1)))) ∨
  ((P k = 8 + 9 * carry P (W - k) ∧
  carry P (k + 1) = carry P (W - k)) ∧ (P (k+1) = 1 + 9 * carry P (W - (k+1)) ∧
  carry P ((k+1) + 1) = carry P (W - (k+1))))) ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))))) ∧
          (U (exit+1)=0 → (∃ finish base, (exit+1)<finish ∧ finish<W ∧ base≤8 ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
    (∀ s, (exit+1)≤s → s<finish →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((exit+1)<s → U s=9))))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → (∃ finishIndex, (exit+1)≤finishIndex ∧ finishIndex+1<W ∧ (∃ base, 1≤base ∧ base≤9 ∧ (P (finishIndex+1) = base + 9 * carry P (W - (finishIndex+1)) ∧
  carry P ((finishIndex+1) + 1) = carry P (W - (finishIndex+1))) ∧
    (((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 1 ∧ carry P (W - finishIndex) = 0) ∧ base≤8 ∧ U (finishIndex+1)=base+10) ∨
     ((P finishIndex = 0 + 9 * carry P (W - finishIndex) ∧
  carry P (finishIndex + 1) = carry P (W - finishIndex)) ∧ U (finishIndex+1)=base) ∨
     ((P finishIndex = 9 ∧ carry P (finishIndex + 1) = 0 ∧ carry P (W - finishIndex) = 1) ∧ U (finishIndex+1)+1=base))) ∧
    (∀ s, (exit+1)≤s → s≤finishIndex → ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∨ (P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∨ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1))) ∧
    (∀ s, (exit+1)≤s → s<finishIndex → (((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 1 ∧ carry P (W - (s+1)) = 0) ∧ U (s+1)=9) ∨
  ((P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=10) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 0 + 9 * carry P (W - (s+1)) ∧
  carry P ((s+1) + 1) = carry P (W - (s+1))) ∧ U (s+1)=0) ∨
  ((P s = 0 + 9 * carry P (W - s) ∧
  carry P (s + 1) = carry P (W - s)) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=10) ∨
  ((P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (P (s+1) = 9 ∧ carry P ((s+1) + 1) = 0 ∧ carry P (W - (s+1)) = 1) ∧ U (s+1)=9)))))) ∧
          ((((((((U (exit+1)=0 → (U (exit+1)=0 ∧ (P (exit+1) = 9 ∧ carry P ((exit+1) + 1) = 1 ∧ carry P (W - (exit+1)) = 0) ∧ carry U (L-((exit+1)+1))=1 ∧
  nextColumns U L (exit+1)=2 ∧
  ((nextColumns (nextColumns U L) L (exit+1)=5 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=11 ∧
    carry (nextColumns U L) (L-((exit+1)+1))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((exit+1)+1))=0) ∨
   (nextColumns (nextColumns U L) L (exit+1)=6 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=13 ∧
    carry (nextColumns U L) (L-((exit+1)+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-((exit+1)+1))=0) ∨
   (nextColumns (nextColumns U L) L (exit+1)=6 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=14 ∧
    carry (nextColumns U L) (L-((exit+1)+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-((exit+1)+1))=1)) ∧
  carry U ((exit+1)+1)=0 ∧ carry (nextColumns U L) ((exit+1)+1)=0 ∧
  carry (nextColumns (nextColumns U L) L) ((exit+1)+1)=0)) ∧
          (∀ k, exit+1≤k → k<W → (((P k = 9 ∧ carry P (k + 1) = 1 ∧ carry P (W - k) = 0) → carry U (L-(k+1))=1) ∧
  ((P k = 9 ∧ carry P (k + 1) = 0 ∧ carry P (W - k) = 1) → carry U (L-(k+1))=0)))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → ((nextColumns (nextColumns (nextColumns U L) L) L (exit+1)=14 ∧
    ((exit+2)+1<W ∧ (P (exit+2) = 9 ∧ carry P ((exit+2) + 1) = 1 ∧ carry P (W - (exit+2)) = 0) ∧
  U (exit+2)=9 ∧ nextColumns U L (exit+2)=9 ∧
  nextColumns (nextColumns U L) L (exit+2)=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (exit+2)=9 ∧
  carry U (exit+2)=0 ∧ carry (nextColumns U L) (exit+2)=0 ∧
  carry (nextColumns (nextColumns U L) L) (exit+2)=0 ∧
  carry U (L-((exit+2)+1))=1 ∧ carry (nextColumns U L) (L-((exit+2)+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-((exit+2)+1))=1 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (exit+2)=1 ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (exit+2)=
    4+carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)) ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (exit+2)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (exit+2)=1) ∧ (carry (nextColumns (nextColumns (nextColumns U L) L) L) ((exit+2)+1)=1 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-((exit+2)+1))=
    carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)) ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((exit+2)+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((exit+2)+1)=1 ∧
  (nextColumns (nextColumns (nextColumns U L) L) L ((exit+2)+1)=9 →
    nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L ((exit+2)+1)=
      (9+carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))%10))) ∧
  ((∃ base, base ≤ 9 ∧ (A (exit+2) = base + 9 * carry A (V - (exit+2)) ∧
  carry A ((exit+2) + 1) = carry A (V - (exit+2)))) ∨ (A (exit+2) = 9 ∧ carry A ((exit+2) + 1) = 1 ∧ carry A (V - (exit+2)) = 0) ∨ (A (exit+2) = 9 ∧ carry A ((exit+2) + 1) = 0 ∧ carry A (V - (exit+2)) = 1))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (∃ finish base, exit+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    ((U finish=9 ∨ U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
  carry U finish=0 ∧ carry (nextColumns U L) finish=0 ∧
  carry (nextColumns (nextColumns U L) L) finish=0 ∧
  carry U (L-finish)=1 ∧ carry (nextColumns U L) (L-finish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-finish)=1 ∧
  nextColumns U L finish=U finish%10+(U finish+carry U (L-(finish+1)))%10 ∧
  nextColumns (nextColumns U L) L finish=
    nextColumns U L finish%10+
      (nextColumns U L finish+carry (nextColumns U L) (L-(finish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L finish=
    nextColumns (nextColumns U L) L finish%10+
      (nextColumns (nextColumns U L) L finish+
        carry (nextColumns (nextColumns U L) L) (L-(finish+1)))%10 ∧
  ((U finish=9 ∨ U finish=14) →
    nextColumns U L finish=9 ∧ nextColumns (nextColumns U L) L finish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish=9 ∧
    carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A finish = base + 9 * carry A (V - finish) ∧
  carry A (finish + 1) = carry A (V - finish))) ∨ (A finish = 9 ∧ carry A (finish + 1) = 1 ∧ carry A (V - finish) = 0) ∨ (A finish = 9 ∧ carry A (finish + 1) = 0 ∧ carry A (V - finish) = 1)) ∧
    (carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=((nextColumns (nextColumns (nextColumns U L) L) L) finish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((finish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1) ∨
   ((exit+2)+1<finish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) finish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 → ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1)))) ∧
    (exit+1<finish ∧ finish<W ∧ base≤8 ∧
      (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
      (∀ s, exit+1≤s → s<finish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<finish →
      (s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        ((nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (
  ∃ finish base, (exit+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    (
  (U finish=9 ∨ U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
  carry U finish=0 ∧ carry (nextColumns U L) finish=0 ∧
  carry (nextColumns (nextColumns U L) L) finish=0 ∧
  carry U (L-finish)=1 ∧ carry (nextColumns U L) (L-finish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-finish)=1 ∧
  nextColumns U L finish=U finish%10+(U finish+carry U (L-(finish+1)))%10 ∧
  nextColumns (nextColumns U L) L finish=
    nextColumns U L finish%10+
      (nextColumns U L finish+carry (nextColumns U L) (L-(finish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L finish=
    nextColumns (nextColumns U L) L finish%10+
      (nextColumns (nextColumns U L) L finish+
        carry (nextColumns (nextColumns U L) L) (L-(finish+1)))%10 ∧
  ((U finish=9 ∨ U finish=14) →
    nextColumns U L finish=9 ∧ nextColumns (nextColumns U L) L finish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish=9 ∧
    carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A finish = base + 9 * carry A (V - finish) ∧
  carry A (finish + 1) = carry A (V - finish))) ∨ (A finish = 9 ∧ carry A (finish + 1) = 1 ∧ carry A (V - finish) = 0) ∨ (A finish = 9 ∧ carry A (finish + 1) = 0 ∧ carry A (V - finish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=((nextColumns (nextColumns (nextColumns U L) L) L) finish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((finish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1) ∨
   ((exit+2)+1<finish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) finish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) finish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1)))) ∧
    (exit+1<finish ∧ finish<W ∧ base≤8 ∧
      (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
      (∀ s, exit+1≤s → s<finish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<finish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L finish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠17) ∧
  (
  (U finish=17 →
    ¬(carry U (L-(finish+1))=0 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1) ∧
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧
  (U finish=18 →
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=0))))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (
  ∃ finish base, ((exit+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    (
  (U finish=9 ∨ U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
  carry U finish=0 ∧ carry (nextColumns U L) finish=0 ∧
  carry (nextColumns (nextColumns U L) L) finish=0 ∧
  carry U (L-finish)=1 ∧ carry (nextColumns U L) (L-finish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-finish)=1 ∧
  nextColumns U L finish=U finish%10+(U finish+carry U (L-(finish+1)))%10 ∧
  nextColumns (nextColumns U L) L finish=
    nextColumns U L finish%10+
      (nextColumns U L finish+carry (nextColumns U L) (L-(finish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L finish=
    nextColumns (nextColumns U L) L finish%10+
      (nextColumns (nextColumns U L) L finish+
        carry (nextColumns (nextColumns U L) L) (L-(finish+1)))%10 ∧
  ((U finish=9 ∨ U finish=14) →
    nextColumns U L finish=9 ∧ nextColumns (nextColumns U L) L finish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish=9 ∧
    carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A finish = base + 9 * carry A (V - finish) ∧
  carry A (finish + 1) = carry A (V - finish))) ∨ (A finish = 9 ∧ carry A (finish + 1) = 1 ∧ carry A (V - finish) = 0) ∨ (A finish = 9 ∧ carry A (finish + 1) = 0 ∧ carry A (V - finish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=((nextColumns (nextColumns (nextColumns U L) L) L) finish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((finish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1) ∨
   ((exit+2)+1<finish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) finish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) finish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) finish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) finish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) finish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-finish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L finish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) finish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) finish=1)))) ∧
    (exit+1<finish ∧ finish<W ∧ base≤8 ∧
      (P finish = base + 9 * carry P (W - finish) ∧
  carry P (finish + 1) = carry P (W - finish)) ∧ U finish=base+10 ∧
      (∀ s, exit+1≤s → s<finish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<finish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L finish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L finish≠17) ∧
  (
  (U finish=17 →
    ¬(carry U (L-(finish+1))=0 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1) ∧
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=1)) ∧
  (U finish=18 →
    ¬(carry U (L-(finish+1))=1 ∧ carry (nextColumns U L) (L-(finish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(finish+1))=0))))) ∧
    (U finish=14 →
      (
  ∃ upperFinish upperBase, (finish+1)<upperFinish ∧ upperFinish+1<W ∧ upperFinish<V ∧
    (upperBase=5 ∨ upperBase=7 ∨ upperBase=8 ∨ upperBase=9) ∧
    (P upperFinish = upperBase + 9 * carry P (W - upperFinish) ∧
  carry P (upperFinish + 1) = carry P (W - upperFinish)) ∧ P upperFinish=upperBase+9 ∧
    carry P (upperFinish+1)=1 ∧ carry P (W-upperFinish)=1 ∧ U upperFinish+1=upperBase ∧
    (U upperFinish=4 ∨ U upperFinish=6 ∨ U upperFinish=7 ∨ U upperFinish=8) ∧
    carry U upperFinish=1 ∧ carry (nextColumns U L) upperFinish=0 ∧
    carry (nextColumns (nextColumns U L) L) upperFinish=0 ∧
    carry U (L-upperFinish)=0 ∧ carry (nextColumns U L) (L-upperFinish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-upperFinish)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(upperFinish+1))
  let b := carry T (L-(upperFinish+1))
  let c := carry R (L-(upperFinish+1))
  (U upperFinish=4 ∧ T upperFinish=9 ∧ R upperFinish=9 ∧ Q upperFinish=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U upperFinish=6 ∧ T upperFinish=14 ∧ R upperFinish=9 ∧ Q upperFinish=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U upperFinish=7 ∧ T upperFinish=15+a ∧ R upperFinish=10+2*a+b ∧ Q upperFinish=4*a+2*b+c) ∨
  (U upperFinish=8 ∧ T upperFinish=17+a ∧ R upperFinish=14+2*a+b ∧ Q upperFinish=8+4*a+2*b+c) ∨
  (U upperFinish=9 ∧ T upperFinish=9 ∧ R upperFinish=9 ∧ Q upperFinish=9 ∧ a=0 ∧ b=1 ∧ c=1)) ∧ ((∃ base, base ≤ 9 ∧ (A upperFinish = base + 9 * carry A (V - upperFinish) ∧
  carry A (upperFinish + 1) = carry A (V - upperFinish))) ∨ (A upperFinish = 9 ∧ carry A (upperFinish + 1) = 1 ∧ carry A (V - upperFinish) = 0) ∨ (A upperFinish = 9 ∧ carry A (upperFinish + 1) = 0 ∧ carry A (V - upperFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-upperFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L upperFinish=((nextColumns (nextColumns (nextColumns U L) L) L) upperFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) upperFinish=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) upperFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) upperFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) upperFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-upperFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L upperFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) upperFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) upperFinish=1)))) ∧
    (∀ s, (finish+1)≤s → s<upperFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (
  (U s=9 ∨ U s=14) ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=1 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=0 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))) ∧
    (∀ s, (finish+1)<s → s<upperFinish → U s=9))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (
∃ lowerFinish lowerBase, ((exit+2<lowerFinish ∧ lowerFinish+1<W ∧ lowerFinish<V ∧
    (lowerBase=4 ∨ lowerBase=7 ∨ lowerBase=8) ∧
    (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ P lowerFinish=lowerBase ∧
    carry P (lowerFinish+1)=0 ∧ carry P (W-lowerFinish)=0 ∧
    U lowerFinish=lowerBase+10 ∧
    (U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
    (
  (U lowerFinish=9 ∨ U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
  carry U lowerFinish=0 ∧ carry (nextColumns U L) lowerFinish=0 ∧
  carry (nextColumns (nextColumns U L) L) lowerFinish=0 ∧
  carry U (L-lowerFinish)=1 ∧ carry (nextColumns U L) (L-lowerFinish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-lowerFinish)=1 ∧
  nextColumns U L lowerFinish=U lowerFinish%10+(U lowerFinish+carry U (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns U L) L lowerFinish=
    nextColumns U L lowerFinish%10+
      (nextColumns U L lowerFinish+carry (nextColumns U L) (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=
    nextColumns (nextColumns U L) L lowerFinish%10+
      (nextColumns (nextColumns U L) L lowerFinish+
        carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1)))%10 ∧
  ((U lowerFinish=9 ∨ U lowerFinish=14) →
    nextColumns U L lowerFinish=9 ∧ nextColumns (nextColumns U L) L lowerFinish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=9 ∧
    carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A lowerFinish = base + 9 * carry A (V - lowerFinish) ∧
  carry A (lowerFinish + 1) = carry A (V - lowerFinish))) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 1 ∧ carry A (V - lowerFinish) = 0) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 0 ∧ carry A (V - lowerFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((lowerFinish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1) ∨
   ((exit+2)+1<lowerFinish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1)))) ∧
    (exit+1<lowerFinish ∧ lowerFinish<W ∧ lowerBase≤8 ∧
      (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ U lowerFinish=lowerBase+10 ∧
      (∀ s, exit+1≤s → s<lowerFinish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<lowerFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠17) ∧
  (
  (U lowerFinish=17 →
    ¬(carry U (L-(lowerFinish+1))=0 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1) ∧
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧
  (U lowerFinish=18 →
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=0))))) ∧
    (U lowerFinish=14 →
      (
  ∃ noSixFinish noSixBase, ((lowerFinish+1)<noSixFinish ∧ noSixFinish+1<W ∧ noSixFinish<V ∧
    (noSixBase=5 ∨ noSixBase=7 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (P noSixFinish = noSixBase + 9 * carry P (W - noSixFinish) ∧
  carry P (noSixFinish + 1) = carry P (W - noSixFinish)) ∧ P noSixFinish=noSixBase+9 ∧
    carry P (noSixFinish+1)=1 ∧ carry P (W-noSixFinish)=1 ∧ U noSixFinish+1=noSixBase ∧
    (U noSixFinish=4 ∨ U noSixFinish=6 ∨ U noSixFinish=7 ∨ U noSixFinish=8) ∧
    carry U noSixFinish=1 ∧ carry (nextColumns U L) noSixFinish=0 ∧
    carry (nextColumns (nextColumns U L) L) noSixFinish=0 ∧
    carry U (L-noSixFinish)=0 ∧ carry (nextColumns U L) (L-noSixFinish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-noSixFinish)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(noSixFinish+1))
  let b := carry T (L-(noSixFinish+1))
  let c := carry R (L-(noSixFinish+1))
  (U noSixFinish=4 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=6 ∧ T noSixFinish=14 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=7 ∧ T noSixFinish=15+a ∧ R noSixFinish=10+2*a+b ∧ Q noSixFinish=4*a+2*b+c) ∨
  (U noSixFinish=8 ∧ T noSixFinish=17+a ∧ R noSixFinish=14+2*a+b ∧ Q noSixFinish=8+4*a+2*b+c) ∨
  (U noSixFinish=9 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1)) ∧ ((∃ base, base ≤ 9 ∧ (A noSixFinish = base + 9 * carry A (V - noSixFinish) ∧
  carry A (noSixFinish + 1) = carry A (V - noSixFinish))) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 1 ∧ carry A (V - noSixFinish) = 0) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 0 ∧ carry A (V - noSixFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1)))) ∧
    (∀ s, (lowerFinish+1)≤s → s<noSixFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (
  (U s=9 ∨ U s=14) ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=1 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=0 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))) ∧
    (∀ s, (lowerFinish+1)<s → s<noSixFinish → U s=9)) ∧
    U noSixFinish≠6 ∧
    (noSixBase=5 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (U noSixFinish=4 ∨ U noSixFinish=7 ∨ U noSixFinish=8)))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (∃ lowerFinish lowerBase, ((exit+2<lowerFinish ∧ lowerFinish+1<W ∧ lowerFinish<V ∧
    (lowerBase=4 ∨ lowerBase=7 ∨ lowerBase=8) ∧
    (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ P lowerFinish=lowerBase ∧
    carry P (lowerFinish+1)=0 ∧ carry P (W-lowerFinish)=0 ∧
    U lowerFinish=lowerBase+10 ∧
    (U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
    (
  (U lowerFinish=9 ∨ U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
  carry U lowerFinish=0 ∧ carry (nextColumns U L) lowerFinish=0 ∧
  carry (nextColumns (nextColumns U L) L) lowerFinish=0 ∧
  carry U (L-lowerFinish)=1 ∧ carry (nextColumns U L) (L-lowerFinish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-lowerFinish)=1 ∧
  nextColumns U L lowerFinish=U lowerFinish%10+(U lowerFinish+carry U (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns U L) L lowerFinish=
    nextColumns U L lowerFinish%10+
      (nextColumns U L lowerFinish+carry (nextColumns U L) (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=
    nextColumns (nextColumns U L) L lowerFinish%10+
      (nextColumns (nextColumns U L) L lowerFinish+
        carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1)))%10 ∧
  ((U lowerFinish=9 ∨ U lowerFinish=14) →
    nextColumns U L lowerFinish=9 ∧ nextColumns (nextColumns U L) L lowerFinish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=9 ∧
    carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A lowerFinish = base + 9 * carry A (V - lowerFinish) ∧
  carry A (lowerFinish + 1) = carry A (V - lowerFinish))) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 1 ∧ carry A (V - lowerFinish) = 0) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 0 ∧ carry A (V - lowerFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((lowerFinish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1) ∨
   ((exit+2)+1<lowerFinish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1)))) ∧
    (exit+1<lowerFinish ∧ lowerFinish<W ∧ lowerBase≤8 ∧
      (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ U lowerFinish=lowerBase+10 ∧
      (∀ s, exit+1≤s → s<lowerFinish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<lowerFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠17) ∧
  (
  (U lowerFinish=17 →
    ¬(carry U (L-(lowerFinish+1))=0 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1) ∧
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧
  (U lowerFinish=18 →
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=0))))) ∧
    (U lowerFinish=14 →
      (∃ noSixFinish noSixBase, (((lowerFinish+1)<noSixFinish ∧ noSixFinish+1<W ∧ noSixFinish<V ∧
    (noSixBase=5 ∨ noSixBase=7 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (P noSixFinish = noSixBase + 9 * carry P (W - noSixFinish) ∧
  carry P (noSixFinish + 1) = carry P (W - noSixFinish)) ∧ P noSixFinish=noSixBase+9 ∧
    carry P (noSixFinish+1)=1 ∧ carry P (W-noSixFinish)=1 ∧ U noSixFinish+1=noSixBase ∧
    (U noSixFinish=4 ∨ U noSixFinish=6 ∨ U noSixFinish=7 ∨ U noSixFinish=8) ∧
    carry U noSixFinish=1 ∧ carry (nextColumns U L) noSixFinish=0 ∧
    carry (nextColumns (nextColumns U L) L) noSixFinish=0 ∧
    carry U (L-noSixFinish)=0 ∧ carry (nextColumns U L) (L-noSixFinish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-noSixFinish)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(noSixFinish+1))
  let b := carry T (L-(noSixFinish+1))
  let c := carry R (L-(noSixFinish+1))
  (U noSixFinish=4 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=6 ∧ T noSixFinish=14 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=7 ∧ T noSixFinish=15+a ∧ R noSixFinish=10+2*a+b ∧ Q noSixFinish=4*a+2*b+c) ∨
  (U noSixFinish=8 ∧ T noSixFinish=17+a ∧ R noSixFinish=14+2*a+b ∧ Q noSixFinish=8+4*a+2*b+c) ∨
  (U noSixFinish=9 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1)) ∧ ((∃ base, base ≤ 9 ∧ (A noSixFinish = base + 9 * carry A (V - noSixFinish) ∧
  carry A (noSixFinish + 1) = carry A (V - noSixFinish))) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 1 ∧ carry A (V - noSixFinish) = 0) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 0 ∧ carry A (V - noSixFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1)))) ∧
    (∀ s, (lowerFinish+1)≤s → s<noSixFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (
  (U s=9 ∨ U s=14) ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=1 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=0 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))) ∧
    (∀ s, (lowerFinish+1)<s → s<noSixFinish → U s=9)) ∧
    U noSixFinish≠6 ∧
    (noSixBase=5 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (U noSixFinish=4 ∨ U noSixFinish=7 ∨ U noSixFinish=8)) ∧
    (∃ resolved, noSixFinish≤resolved ∧ resolved+1<W ∧ resolved<V ∧
    ((∃ base, base ≤ 9 ∧ (A resolved = base + 9 * carry A (V - resolved) ∧
  carry A (resolved + 1) = carry A (V - resolved))) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 1 ∧ carry A (V - resolved) = 0) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 0 ∧ carry A (V - resolved) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=((nextColumns (nextColumns (nextColumns U L) L) L) resolved+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1)))) ∧ (((∃ base, (base=8 ∨ base=9) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base+9 ∧
      carry P (resolved+1)=1 ∧ carry P (W-resolved)=1 ∧ U resolved+1=base) ∧
    (U resolved=7 ∨ U resolved=8) ∧
    carry U resolved=1 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U resolved=6 ∧ T resolved=14 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=15+a ∧ R resolved=10+2*a+b ∧ Q resolved=4*a+2*b+c) ∨
  (U resolved=8 ∧ T resolved=17+a ∧ R resolved=14+2*a+b ∧ Q resolved=8+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1))) ∨
  ((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ U resolved=5+base) ∧
    carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=14+a ∧ R resolved=8+2*a+b ∧ Q resolved=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U resolved=8 ∧ T resolved=16+a ∧ R resolved=12+2*a+b ∧ Q resolved=4+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=18 ∧ R resolved=16+b ∧ Q resolved=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base ∧
      carry P (resolved+1)=0 ∧ carry P (W-resolved)=0 ∧ U resolved=base+10) ∧
    (U resolved=17 ∨ U resolved=18) ∧ (
  (U resolved=9 ∨ U resolved=14 ∨ U resolved=17 ∨ U resolved=18) ∧
  carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
  carry (nextColumns (nextColumns U L) L) resolved=0 ∧
  carry U (L-resolved)=1 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
  nextColumns U L resolved=U resolved%10+(U resolved+carry U (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns U L) L resolved=
    nextColumns U L resolved%10+
      (nextColumns U L resolved+carry (nextColumns U L) (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L resolved=
    nextColumns (nextColumns U L) L resolved%10+
      (nextColumns (nextColumns U L) L resolved+
        carry (nextColumns (nextColumns U L) L) (L-(resolved+1)))%10 ∧
  ((U resolved=9 ∨ U resolved=14) →
    nextColumns U L resolved=9 ∧ nextColumns (nextColumns U L) L resolved=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L resolved=9 ∧
    carry U (L-(resolved+1))=1 ∧ carry (nextColumns U L) (L-(resolved+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(resolved+1))=1)))))))))))) ∧
          (U (exit+1)=0 → U (exit+2)=9 → (∃ lowerFinish lowerBase, ((exit+2<lowerFinish ∧ lowerFinish+1<W ∧ lowerFinish<V ∧
    (lowerBase=4 ∨ lowerBase=7 ∨ lowerBase=8) ∧
    (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ P lowerFinish=lowerBase ∧
    carry P (lowerFinish+1)=0 ∧ carry P (W-lowerFinish)=0 ∧
    U lowerFinish=lowerBase+10 ∧
    (U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
    (
  (U lowerFinish=9 ∨ U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
  carry U lowerFinish=0 ∧ carry (nextColumns U L) lowerFinish=0 ∧
  carry (nextColumns (nextColumns U L) L) lowerFinish=0 ∧
  carry U (L-lowerFinish)=1 ∧ carry (nextColumns U L) (L-lowerFinish)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-lowerFinish)=1 ∧
  nextColumns U L lowerFinish=U lowerFinish%10+(U lowerFinish+carry U (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns U L) L lowerFinish=
    nextColumns U L lowerFinish%10+
      (nextColumns U L lowerFinish+carry (nextColumns U L) (L-(lowerFinish+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=
    nextColumns (nextColumns U L) L lowerFinish%10+
      (nextColumns (nextColumns U L) L lowerFinish+
        carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1)))%10 ∧
  ((U lowerFinish=9 ∨ U lowerFinish=14) →
    nextColumns U L lowerFinish=9 ∧ nextColumns (nextColumns U L) L lowerFinish=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish=9 ∧
    carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A lowerFinish = base + 9 * carry A (V - lowerFinish) ∧
  carry A (lowerFinish + 1) = carry A (V - lowerFinish))) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 1 ∧ carry A (V - lowerFinish) = 0) ∨ (A lowerFinish = 9 ∧ carry A (lowerFinish + 1) = 0 ∧ carry A (V - lowerFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((lowerFinish=(exit+2)+1 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1) ∨
   ((exit+2)+1<lowerFinish ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish≠17)) ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) lowerFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-lowerFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L lowerFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) lowerFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) lowerFinish=1)))) ∧
    (exit+1<lowerFinish ∧ lowerFinish<W ∧ lowerBase≤8 ∧
      (P lowerFinish = lowerBase + 9 * carry P (W - lowerFinish) ∧
  carry P (lowerFinish + 1) = carry P (W - lowerFinish)) ∧ U lowerFinish=lowerBase+10 ∧
      (∀ s, exit+1≤s → s<lowerFinish →
        (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (exit+1<s → U s=9))) ∧
    (∀ s, exit+2≤s → s<lowerFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ (
  U s=9 ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=0 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=1 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (exit+2<s →
        (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))))) ∧
    (
  (nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠3 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠8 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠12 ∧
    nextColumns (nextColumns (nextColumns U L) L) L lowerFinish≠17) ∧
  (
  (U lowerFinish=17 →
    ¬(carry U (L-(lowerFinish+1))=0 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1) ∧
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=1)) ∧
  (U lowerFinish=18 →
    ¬(carry U (L-(lowerFinish+1))=1 ∧ carry (nextColumns U L) (L-(lowerFinish+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(lowerFinish+1))=0))))) ∧
    (U lowerFinish=14 →
      (∃ noSixFinish noSixBase, (((lowerFinish+1)<noSixFinish ∧ noSixFinish+1<W ∧ noSixFinish<V ∧
    (noSixBase=5 ∨ noSixBase=7 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (P noSixFinish = noSixBase + 9 * carry P (W - noSixFinish) ∧
  carry P (noSixFinish + 1) = carry P (W - noSixFinish)) ∧ P noSixFinish=noSixBase+9 ∧
    carry P (noSixFinish+1)=1 ∧ carry P (W-noSixFinish)=1 ∧ U noSixFinish+1=noSixBase ∧
    (U noSixFinish=4 ∨ U noSixFinish=6 ∨ U noSixFinish=7 ∨ U noSixFinish=8) ∧
    carry U noSixFinish=1 ∧ carry (nextColumns U L) noSixFinish=0 ∧
    carry (nextColumns (nextColumns U L) L) noSixFinish=0 ∧
    carry U (L-noSixFinish)=0 ∧ carry (nextColumns U L) (L-noSixFinish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-noSixFinish)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(noSixFinish+1))
  let b := carry T (L-(noSixFinish+1))
  let c := carry R (L-(noSixFinish+1))
  (U noSixFinish=4 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=6 ∧ T noSixFinish=14 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U noSixFinish=7 ∧ T noSixFinish=15+a ∧ R noSixFinish=10+2*a+b ∧ Q noSixFinish=4*a+2*b+c) ∨
  (U noSixFinish=8 ∧ T noSixFinish=17+a ∧ R noSixFinish=14+2*a+b ∧ Q noSixFinish=8+4*a+2*b+c) ∨
  (U noSixFinish=9 ∧ T noSixFinish=9 ∧ R noSixFinish=9 ∧ Q noSixFinish=9 ∧ a=0 ∧ b=1 ∧ c=1)) ∧ ((∃ base, base ≤ 9 ∧ (A noSixFinish = base + 9 * carry A (V - noSixFinish) ∧
  carry A (noSixFinish + 1) = carry A (V - noSixFinish))) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 1 ∧ carry A (V - noSixFinish) = 0) ∨ (A noSixFinish = 9 ∧ carry A (noSixFinish + 1) = 0 ∧ carry A (V - noSixFinish) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) noSixFinish=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-noSixFinish)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) noSixFinish=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) noSixFinish=1)))) ∧
    (∀ s, (lowerFinish+1)≤s → s<noSixFinish →
      (
  s+1<W ∧ (P s = 9 ∧ carry P (s + 1) = 0 ∧ carry P (W - s) = 1) ∧ (
  (U s=9 ∨ U s=14) ∧ nextColumns U L s=9 ∧
  nextColumns (nextColumns U L) L s=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L s=9 ∧
  carry U s=1 ∧ carry (nextColumns U L) s=0 ∧
  carry (nextColumns (nextColumns U L) L) s=0 ∧
  carry U (L-(s+1))=0 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1)) ∧ ((∃ base, base ≤ 9 ∧ (A s = base + 9 * carry A (V - s) ∧
  carry A (s + 1) = carry A (V - s))) ∨ (A s = 9 ∧ carry A (s + 1) = 1 ∧ carry A (V - s) = 0) ∨ (A s = 9 ∧ carry A (s + 1) = 0 ∧ carry A (V - s) = 1)) ∧
      (
  (nextColumns (nextColumns (nextColumns U L) L) L) s=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) s=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-s)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L s=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) s=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) s=1))) ∧
    (∀ s, (lowerFinish+1)<s → s<noSixFinish → U s=9)) ∧
    U noSixFinish≠6 ∧
    (noSixBase=5 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (U noSixFinish=4 ∨ U noSixFinish=7 ∨ U noSixFinish=8)) ∧
    (∃ resolved, (noSixFinish≤resolved ∧ resolved+1<W ∧ resolved<V ∧
    ((∃ base, base ≤ 9 ∧ (A resolved = base + 9 * carry A (V - resolved) ∧
  carry A (resolved + 1) = carry A (V - resolved))) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 1 ∧ carry A (V - resolved) = 0) ∨ (A resolved = 9 ∧ carry A (resolved + 1) = 0 ∧ carry A (V - resolved) = 1)) ∧
    (
  carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=((nextColumns (nextColumns (nextColumns U L) L) L) resolved+1)%10+(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1-(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) resolved≠17 ∧
  ((nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 → (
  (nextColumns (nextColumns (nextColumns U L) L) L) resolved=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) resolved=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-resolved)=(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))) ∧
  nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L resolved=(9+(carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2))))%10 ∧ carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) resolved=0 ∧
  ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(exit+2)))=0 → carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) resolved=1)))) ∧ (((∃ base, (base=8 ∨ base=9) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base+9 ∧
      carry P (resolved+1)=1 ∧ carry P (W-resolved)=1 ∧ U resolved+1=base) ∧
    (U resolved=7 ∨ U resolved=8) ∧
    carry U resolved=1 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U resolved=6 ∧ T resolved=14 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=15+a ∧ R resolved=10+2*a+b ∧ Q resolved=4*a+2*b+c) ∨
  (U resolved=8 ∧ T resolved=17+a ∧ R resolved=14+2*a+b ∧ Q resolved=8+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=0 ∧ b=1 ∧ c=1))) ∨
  ((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ U resolved=5+base) ∧
    carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=14+a ∧ R resolved=8+2*a+b ∧ Q resolved=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U resolved=8 ∧ T resolved=16+a ∧ R resolved=12+2*a+b ∧ Q resolved=4+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=18 ∧ R resolved=16+b ∧ Q resolved=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base ∧
      carry P (resolved+1)=0 ∧ carry P (W-resolved)=0 ∧ U resolved=base+10) ∧
    (U resolved=17 ∨ U resolved=18) ∧ (
  (U resolved=9 ∨ U resolved=14 ∨ U resolved=17 ∨ U resolved=18) ∧
  carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
  carry (nextColumns (nextColumns U L) L) resolved=0 ∧
  carry U (L-resolved)=1 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
  nextColumns U L resolved=U resolved%10+(U resolved+carry U (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns U L) L resolved=
    nextColumns U L resolved%10+
      (nextColumns U L resolved+carry (nextColumns U L) (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L resolved=
    nextColumns (nextColumns U L) L resolved%10+
      (nextColumns (nextColumns U L) L resolved+
        carry (nextColumns (nextColumns U L) L) (L-(resolved+1)))%10 ∧
  ((U resolved=9 ∨ U resolved=14) →
    nextColumns U L resolved=9 ∧ nextColumns (nextColumns U L) L resolved=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L resolved=9 ∧
    carry U (L-(resolved+1))=1 ∧ carry (nextColumns U L) (L-(resolved+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(resolved+1))=1))))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L resolved=9 →
      (((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ U resolved=5+base) ∧
    carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
    carry (nextColumns (nextColumns U L) L) resolved=0 ∧
    carry U (L-resolved)=0 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
    (let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(resolved+1))
  let b := carry T (L-(resolved+1))
  let c := carry R (L-(resolved+1))
  (U resolved=4 ∧ T resolved=9 ∧ R resolved=9 ∧ Q resolved=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U resolved=7 ∧ T resolved=14+a ∧ R resolved=8+2*a+b ∧ Q resolved=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U resolved=8 ∧ T resolved=16+a ∧ R resolved=12+2*a+b ∧ Q resolved=4+4*a+2*b+c) ∨
  (U resolved=9 ∧ T resolved=18 ∧ R resolved=16+b ∧ Q resolved=12+2*b+c ∧ a=0))) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ (P resolved = base + 9 * carry P (W - resolved) ∧
  carry P (resolved + 1) = carry P (W - resolved)) ∧ P resolved=base ∧
      carry P (resolved+1)=0 ∧ carry P (W-resolved)=0 ∧ U resolved=base+10) ∧
    (U resolved=17 ∨ U resolved=18) ∧ (
  (U resolved=9 ∨ U resolved=14 ∨ U resolved=17 ∨ U resolved=18) ∧
  carry U resolved=0 ∧ carry (nextColumns U L) resolved=0 ∧
  carry (nextColumns (nextColumns U L) L) resolved=0 ∧
  carry U (L-resolved)=1 ∧ carry (nextColumns U L) (L-resolved)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-resolved)=1 ∧
  nextColumns U L resolved=U resolved%10+(U resolved+carry U (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns U L) L resolved=
    nextColumns U L resolved%10+
      (nextColumns U L resolved+carry (nextColumns U L) (L-(resolved+1)))%10 ∧
  nextColumns (nextColumns (nextColumns U L) L) L resolved=
    nextColumns (nextColumns U L) L resolved%10+
      (nextColumns (nextColumns U L) L resolved+
        carry (nextColumns (nextColumns U L) L) (L-(resolved+1)))%10 ∧
  ((U resolved=9 ∨ U resolved=14) →
    nextColumns U L resolved=9 ∧ nextColumns (nextColumns U L) L resolved=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L resolved=9 ∧
    carry U (L-(resolved+1))=1 ∧ carry (nextColumns U L) (L-(resolved+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(resolved+1))=1)))))))))))) := by
  exact P196.Research.OneEightLow111UpperCanonicalFilter.same_complete_phase_b_zero_fourteen_canonical_filtered_return A P U V W L i hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hPhase hBoundary hFuture

#check literal_same_matched_large_zero_low_two_high_zero_impossible
#print axioms literal_same_matched_large_zero_low_two_high_zero_impossible
#check literal_same_resolved_rows_canonical_filter
#print axioms literal_same_resolved_rows_canonical_filter
#check literal_same_lower_resolved_return_canonical_filter
#print axioms literal_same_lower_resolved_return_canonical_filter
#check literal_same_complete_phase_b_zero_fourteen_canonical_filtered_return
#print axioms literal_same_complete_phase_b_zero_fourteen_canonical_filtered_return

end P196.Research.OneEightLow111UpperCanonicalFilterLiteral
