import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit

/- The existing all-nine pair and its selected index remain unchanged.
   This ancestor-only interface repairs the opposite A9 cut at E8. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredOppositeNinePairAncestor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def OppositeNinePairAncestorProfile
    (a e : Nat → Nat) (A E v : Nat) : Prop :=
  let p := v+1
  let q := p+1
  e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1 ∧
  a p=0 ∧ carry a (A-p)=0 ∧ carry a (p+1)=0 ∧
  e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧
  a q=8+9*carry a (A-q) ∧
  carry a (q+1)=carry a (A-q) ∧ carry a (A-q)≤1 ∧
  a p+carry a p+a v+carry a (A-p)=
    e p+10*carry a (A-v)+10*carry a (p+1) ∧
  a q+carry a q+a p+carry a (A-q)=
    e q+10*carry a (A-p)+10*carry a (q+1)

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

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

private theorem incoming_a_base (a alpha delta back lowNext c : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hC0 : 1≤c) (hC8 : c≤8)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back := by
  by_cases hSmall : a≤8
  · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hBDiv] at hBack
    rw [hLDiv] at hLow
    omega
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowBound : lowNext≤1 := by omega
      omega
    · have hBDiv : (a+delta)/10=1 := by
        clear hBalance
        omega
      have hLDiv : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hBDiv] at hBack
      rw [hLDiv] at hLow
      omega

private theorem shifted_balance
    (a previous backPrevious back lowPrevious lowNext e base : Nat)
    (hPrevious : previous=base+9*backPrevious)
    (hLowPrevious : lowPrevious=backPrevious)
    (hBalance : a+lowPrevious+previous+back=e+10*backPrevious+10*lowNext) :
    a+back+base=e+10*lowNext := by
  omega

private theorem incoming_column_balance (a e : Nat → Nat) (A E j : Nat)
    (ha : Admissible A a) (hEA : E=A+1)
    (hag : carry a A=1) (hae : ∀ k, k<E → nextColumns a A k=e k)
    (hRoom : j+1<A) :
    a (j+1)+carry a (j+1)+a j+carry a (A-(j+1))=
      e (j+1)+10*carry a (A-j)+10*carry a ((j+1)+1) := by
  have hj0 : 0<j+1 := Nat.zero_lt_succ j
  have hjE : j+1<E := by omega
  have hPrevious : j+1-1=j := Nat.add_sub_cancel j 1
  have hGrowth := growth_identity a A (j+1) ha hag hj0 hRoom
  rw [hPrevious,hae (j+1) hjE] at hGrowth
  have hColumn := column_equation a (j+1)
  omega

private theorem pair_room_a (A E k : Nat)
    (hEA : E=A+1) (hRoom : k+2<A) :
    k+1<A ∧ (k+1)+1<A ∧ k+2<E := by
  omega

private theorem select_ten (e back low : Nat) (hTen : e=10)
    (hCases : (e=1 ∧ back=0 ∧ low=0) ∨ (e=10 ∧ back=1 ∧ low=1)) :
    back=1 ∧ low=1 := by
  rcases hCases with hOne | hCase
  · omega
  · exact hCase.2

private theorem select_eight (e back low : Nat) (hEight : e=8)
    (hCases : (e=8 ∧ back=0 ∧ low=0) ∨ (e=17 ∧ back=1 ∧ low=1)) :
    back=0 ∧ low=0 := by
  rcases hCases with hCase | hSeventeen
  · exact hCase.2
  · omega

private theorem pair_supplies_next_frame
    (e u : Nat → Nat) (E L k : Nat)
    (hPair : MirroredPairProfile e u E L k) :
    MirroredNinePoint u L (k+1) ∧ MirroredNinePoint u L (k+2) ∧
    MirroredPairFrame e u E L (k+2) := by
  have hFirst : MirroredNinePoint u L (k+1) := hPair.1
  obtain ⟨hSecond,_hPreviousBound,_hBackBound,_hInnerBound,_hLowBound,
    _hGrowth,_hBalance,hValue,hLow,_hCases⟩ := hPair.2.2
  have hSecondPoint : MirroredNinePoint u L (k+2) := hSecond
  obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := hSecond
  exact ⟨hFirst,hSecondPoint,hValue,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩

private theorem zero_previous_bound (e digit back : Nat)
    (hDigit : digit≤9) (hBack : back≤1)
    (hGrowth : e+10*0=digit+0+back) : e≤10 := by
  omega

private theorem next_e_small (e : Nat)
    (hSmall : e≤10) (hCover : e=8 ∨ e=17) : e=8 := by
  omega

private theorem nine_shift_selects_ten (e digit : Nat)
    (hGrowth : e+10*0=digit+9+0) (hCover : e=1 ∨ e=10) :
    e=10 ∧ digit=1 := by
  rcases hCover with hOne | hTen <;> omega

private theorem one_output_back_zero (a inner : Nat)
    (hBack : 0=(a+inner)/10) (hOutput : (a+1)%10=1) :
    a=0 := by
  have hSmall : a≤9 := by omega
  have hDivision := Nat.mod_add_div (a+1) 10
  rw [hOutput] at hDivision
  omega

theorem paired_opposite_nine_ancestor_return
    (a e u : Nat → Nat) (A E L selected v : Nat)
    (ha : Admissible A a) (hEA : E=A+1) (hag : carry a A=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (hRoom : v+2<A)
    (hEPrevious : e v=8) (hAPrevious : a v=9)
    (hABackPrevious : carry a (A-v)=0)
    (hAInnerPrevious : carry a (A-(v+1))=0)
    (hALow : carry a (v+1)=1)
    (hPair : MirroredPairRecord e u E L selected v) :
    MirroredPairRecord e u E L selected v ∧
    (e v=8 ∧ a v=9 ∧ carry a (A-v)=0 ∧
      carry a (A-(v+1))=0 ∧ carry a (v+1)=1) ∧
    MirroredPairFrame e u E L (v+2) ∧
    OppositeNinePairAncestorProfile a e A E v := by
  let p := v+1
  let q := p+1
  obtain ⟨hpA,hqA,_hRoomE⟩ := pair_room_a A E v hEA hRoom
  have hpE : p<E := Nat.lt_trans hpA (by omega : A<E)
  have hqE : q<E := Nat.lt_trans hqA (by omega : A<E)
  have hpPrevious : p-1=v := Nat.add_sub_cancel v 1
  have hqPrevious : q-1=p := Nat.add_sub_cancel p 1
  have hBackP : carry a (A-p)=0 := hAInnerPrevious
  have hLowP : carry a p=1 := hALow
  have hProfile : MirroredPairProfile e u E L v := hPair.2.2.2
  have hFirstE := hProfile.2.1
  obtain ⟨_hOldEBound,_hFirstEBound,_hFirstEInner,_hFirstELow,
    _hFirstEBalance,_hFirstEValue,_hFirstELowMatch,hFirstECases⟩ := hFirstE
  have hFirstCover : e p=1 ∨ e p=10 := by
    rcases hFirstECases with hOne | hTen
    · exact Or.inl hOne.1
    · exact Or.inr hTen.1
  have hGrowthP := growth_identity a A p ha hag (Nat.zero_lt_succ v) hpA
  rw [hpPrevious,hae p hpE,hAPrevious,hABackPrevious,hBackP] at hGrowthP
  obtain ⟨hEFirst,hOutputFirst⟩ :=
    nine_shift_selects_ten (e p) (output a p) hGrowthP hFirstCover
  obtain ⟨hEBackP,hELowQ⟩ := select_ten (e p) (carry e (E-p))
    (carry e (p+1)) hEFirst hFirstECases
  have hReflectedP := back_equation a A p ha hpA
  rw [hBackP] at hReflectedP
  have hOutputAtP : (a p+1)%10=1 := by
    change (a p+carry a p)%10=1 at hOutputFirst
    simpa only [hLowP] using hOutputFirst
  have hAFirst : a p=0 :=
    one_output_back_zero (a p) (carry a (A-(p+1))) hReflectedP hOutputAtP
  have hALowQ : carry a (p+1)=0 := by
    change (a p+carry a p)/10=0
    rw [hAFirst,hLowP]
  have hLowQ : carry a q=0 := hALowQ
  have hSecondE := hProfile.2.2
  obtain ⟨_hSecondPoint,_hSecondPreviousBound,_hSecondBackBound,
    _hSecondInnerBound,_hSecondLowBound,_hSecondGrowth,_hSecondBalance,
    _hSecondValue,_hSecondLowMatch,hSecondECases⟩ := hSecondE
  have hSecondCover : e q=8 ∨ e q=17 := by
    rcases hSecondECases with hEight | hSeventeen
    · exact Or.inl hEight.1
    · exact Or.inr hSeventeen.1
  have hBackQBound : carry a (A-q)≤1 :=
    carry_bounded a A ha.2.2.1 (A-q) (Nat.sub_le _ _)
  have hGrowthQ := growth_identity a A q ha hag (Nat.zero_lt_succ p) hqA
  rw [hqPrevious,hae q hqE,hAFirst,hBackP] at hGrowthQ
  have hESecondBound : e q≤10 := zero_previous_bound (e q)
    (output a q) (carry a (A-q)) (output_bounded a q) hBackQBound hGrowthQ
  have hESecond : e q=8 := next_e_small (e q) hESecondBound hSecondCover
  obtain ⟨hEBackQ,hELowNext⟩ := select_eight (e q) (carry e (E-q))
    (carry e (q+1)) hESecond hSecondECases
  have hOriginalP := incoming_column_balance a e A E v ha hEA hag hae hpA
  have hOriginalQ := incoming_column_balance a e A E p ha hEA hag hae hqA
  have hPreviousZero : a p=0+9*carry a (A-p) := by
    rw [hAFirst,hBackP]
  have hLowMatch : carry a q=carry a (A-p) := hLowQ.trans hBackP.symm
  have hShifted := shifted_balance (a q) (a p) (carry a (A-p))
    (carry a (A-q)) (carry a q) (carry a (q+1)) (e q) 0
    hPreviousZero hLowMatch hOriginalQ
  have hBalanceEight : a q+carry a (A-q)=8+10*carry a (q+1) := by
    simpa only [hESecond,Nat.add_zero] using hShifted
  have hReflectedQ := back_equation a A q ha hqA
  have hInnerQBound : carry a (A-(q+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(q+1)) (Nat.sub_le _ _)
  have hLowNext : carry a (q+1)=(a q+0)/10 := by
    change (a q+carry a q)/10=(a q+0)/10
    rw [hLowQ]
  have hASecond := incoming_a_base (a q) 0 (carry a (A-(q+1)))
    (carry a (A-q)) (carry a (q+1)) 8
    (ha.2.2.1 q hqA) (by decide) hInnerQBound (by decide) (by decide)
    hReflectedQ hLowNext hBalanceEight
  have hFrame := (pair_supplies_next_frame e u E L v hProfile).2.2
  exact ⟨hPair,⟨hEPrevious,hAPrevious,hABackPrevious,hAInnerPrevious,hALow⟩,
    hFrame,hEFirst,hEBackP,hELowQ,hAFirst,hBackP,hALowQ,
    hESecond,hEBackQ,hELowNext,hASecond.1,hASecond.2,hBackQBound,
    hOriginalP,hOriginalQ⟩

end P196.Direct196Nongrowth.ElevenFiveFourMirroredOppositeNinePairAncestor
