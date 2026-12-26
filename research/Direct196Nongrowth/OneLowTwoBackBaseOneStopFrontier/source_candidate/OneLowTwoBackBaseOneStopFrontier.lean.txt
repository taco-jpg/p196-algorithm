import P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopReturn
import P196.Direct196Nongrowth.OneLowTwoBackNineEndpointFrame

/- Existing U4 successor profiles extended through the ancestor endpoint.
   Only actual reflected low-index carries replace the former room assumption. -/

namespace P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopFrontier
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
open P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenCorridor
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopReturn
open P196.Direct196Nongrowth.OneLowTwoBackNineEndpointFrame
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def BaseOneAdvancedComplete
    (e u : Nat → Nat) (E L currentStop selected : Nat) : Prop :=
  ((let j := currentStop+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (currentStop<selected ∧ selected<L ∧
      (∀ k, currentStop≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    FourFollowing e u E L currentStop ∧
    ((j<selected ∧ Q j=9 ∧
        FourNextStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
     (j=selected ∧
        FourNextExitRows (u j) (T j) (R j) (Q j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))) ∧
  (u (currentStop+1)=4 → OddFourFourNineProgress e u E L currentStop selected)) ∧
  (u (currentStop+1)=7 → OddSevenFollowing e u E L currentStop selected) ∧
  (currentStop+1<selected → u (currentStop+1)=8 → OddEightFollowing e u E L currentStop selected)

def BaseOneSurvivingDeparture
    (e u : Nat → Nat) (E L currentStop selected : Nat) : Prop :=
  let nextStop := currentStop+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (nextStop<selected ∧ u nextStop=4 ∧
    OddFourFourNineProgress e u E L currentStop selected) ∨
  (nextStop<selected ∧ u nextStop=7 ∧
    OddSevenFollowing e u E L currentStop selected) ∨
  (nextStop<selected ∧ u nextStop=8 ∧
    OddEightFollowing e u E L currentStop selected) ∨
  (nextStop=selected ∧
    FourNextExitRows (u nextStop) (T nextStop) (R nextStop) (Q nextStop)
      (carry u (L-(nextStop+1))) (carry T (L-(nextStop+1)))
      (carry R (L-(nextStop+1))))

def BaseOneEndpointDeparture
    (e u : Nat → Nat) (E L currentStop selected : Nat) : Prop :=
  let nextStop := currentStop+1
  let followingStop := nextStop+1
  (nextStop<selected ∧ u nextStop=4 ∧
    OddFourFourNineProgress e u E L currentStop selected) ∨
  (nextStop<selected ∧ u nextStop=7 ∧
    OddSevenFollowing e u E L currentStop selected ∧
    followingStop<selected ∧
    (u followingStop=7 ∨ u followingStop=8)) ∨
  (nextStop<selected ∧ u nextStop=8 ∧
    OddEightFollowing e u E L currentStop selected ∧
    followingStop<selected ∧ u followingStop=13 ∧
    MirroredThirdRow u L followingStop=9)

def BaseOneStopFrontier
    (e u : Nat → Nat) (E L origin currentStop selected : Nat) : Prop :=
  BaseOneStopProfile e u E L origin currentStop selected ∧
  (u 0=1 → u currentStop=4 →
    BaseOneAdvancedComplete e u E L currentStop selected ∧
    BaseOneSurvivingDeparture e u E L currentStop selected ∧
    (selected=E → BaseOneEndpointDeparture e u E L currentStop selected))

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

private theorem matched_balance
    (a value oldBack back lowNext digit base c : Nat)
    (hColumn : digit+10*lowNext=a+oldBack)
    (hGrowth : value+10*oldBack=digit+(base+9*oldBack)+back)
    (hValue : value=base+c) :
    a+back=c+10*lowNext := by omega

private theorem matched_incoming
    (e u : Nat → Nat) (E L i base c : Nat)
    (he : Admissible E e) (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hPrevious : e (i-1)=base+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hValue : u i=base+c) (hC1 : 1≤c) (hC8 : c≤8) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  have hiL : i<L := Nat.lt_trans hi (by omega)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [heu i hiL,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance := matched_balance (e i) (u i) (carry e (E-(i-1)))
    (carry e (E-i)) (carry e (i+1)) (output e i) base c
    hColumn hGrowth hValue
  have hBack := back_equation e E i he hi
  have hForward : carry e (i+1)=(e i+carry e i)/10 := rfl
  rw [hLow] at hForward
  have hAlpha := carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta := carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  exact incoming_a_base (e i) (carry e (E-(i-1))) (carry e (E-(i+1)))
    (carry e (E-i)) (carry e (i+1)) c (he.2.2.1 i hi)
    hAlpha hDelta hC1 hC8 hBack hForward hBalance


private theorem four_seven_fields (x t r q eta theta phi : Nat)
    (hRows : FourNextRows x t r q eta theta phi) (hX : x=7) :
    t=14 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 := by
  rcases hRows with h | h | h | h | h | h <;> omega

private theorem four_eight_strict_fields (x t r q eta theta phi : Nat)
    (hRows : FourNextRows x t r q eta theta phi) (hX : x=8) (hQ : q=9) :
    t=17 ∧ r=14 ∧ eta=1 ∧ theta=0 ∧ phi=1 := by
  rcases hRows with h | h | h | h | h | h <;> omega

private theorem seven_bounds (x t r q eta theta phi : Nat)
    (hRows : OddSevenNextRows x t r q eta theta phi) : 7≤x ∧ x≤9 := by
  rcases hRows with h | h | h | h | h <;> omega

private theorem seven_strict_values (x t r q eta theta phi : Nat)
    (hRows : OddSevenNextRows x t r q eta theta phi) (hQ : q=9) :
    x=7 ∨ x=8 := by
  rcases hRows with h | h | h | h | h
  · exact Or.inl h.1
  · exact Or.inr h.1
  · omega
  · omega
  · omega

private theorem seven_exit_values (x t r q eta theta phi : Nat)
    (hRows : OddSevenNextRows x t r q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) :
    (x=8 ∧ q=10) ∨ (x=8 ∧ q=11) ∨ (x=9 ∧ q=14) := by
  rcases hRows with h | h | h | h | h
  · rcases hQ with hQ | hQ | hQ <;> omega
  · rcases hQ with hQ | hQ | hQ <;> omega
  · exact Or.inl ⟨h.1,h.2.2.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨h.1,h.2.2.2.1⟩)

private theorem eight_value (x t r q eta theta phi : Nat)
    (hRows : OddEightNextRows x t r q eta theta phi) : x=13 := by
  rcases hRows with h | h | h | h <;> exact h.1

private theorem seven_offset (x : Nat) (hLower : 7≤x) (hUpper : x≤9) :
    x=4+(x-4) ∧ 1≤x-4 ∧ x-4≤8 := by omega

private theorem grown_width_lt (E L : Nat) (h : L=E+1) : E<L := by omega

private theorem after_two_ge (i : Nat) : i≤(i+1)+1 := by omega

private theorem successor_rank (i selected : Nat) (h : i+1<selected) :
    selected-((i+1)+1)<selected-i := by omega

private theorem predecessor_successor (j : Nat) : (j+1)-1=j := by omega

private theorem strict_of_le_ne (j selected : Nat) (h : j≤selected)
    (hne : j≠selected) : j<selected := by omega

private theorem nine_before_selected (Q : Nat → Nat) (j selected : Nat)
    (h : j≤selected) (hNine : Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : j<selected := by
  by_cases hEqual : j=selected
  · have hAt : Q selected=9 := by simpa only [hEqual] using hNine
    rcases hExit with hExit | hExit | hExit <;> omega
  · exact strict_of_le_ne j selected h hEqual

private theorem same_selected_cover (Q : Nat → Nat) (i k selected : Nat)
    (hi : i≤k) (hk : k≤selected)
    (hPrefix : ∀ j, i≤j → j<selected → Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 := by
  by_cases hEqual : k=selected
  · exact Or.inr (by simpa only [hEqual] using hExit)
  · exact Or.inl (hPrefix k hi (strict_of_le_ne k selected hk hEqual))

private theorem eight_aliases (a back lowNext : Nat) (hBack : back≤1)
    (hA : a=8+9*back) (hLow : lowNext=back) :
    (a=8 ∧ back=0 ∧ lowNext=0) ∨ (a=17 ∧ back=1 ∧ lowNext=1) := by
  have hCases : back=0 ∨ back=1 := by omega
  rcases hCases with hZero | hOne
  · exact Or.inl ⟨by omega,hZero,by omega⟩
  · exact Or.inr ⟨by omega,hOne,by omega⟩


theorem one_or_successor_back_is_interior
    (u : Nat → Nat) (E L cursor : Nat)
    (hu : Admissible L u) (hEL : L=E+1)
    (hU0 : carry u L=0) (hFirst : u 0=1)
    (hLe : cursor≤E)
    (hBack : carry u (L-cursor)=1 ∨
      carry (nextColumns u L) (L-cursor)=1) :
    cursor<E := by
  have hULow : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hFirst]
  have hTLow : carry (nextColumns u L) 1=0 :=
    OneLowTwoBackNineEndpointFrame.first_digit_successor_low_one
      u L hu (by omega) hU0 hFirst
  have hNot : cursor≠E := by
    intro hEqual
    have hIndex : L-cursor=1 := by omega
    rw [hIndex] at hBack
    rcases hBack with hUBack | hTBack
    · exact (by decide : (0:Nat)≠1) (hULow.symm.trans hUBack)
    · exact (by decide : (0:Nat)≠1) (hTLow.symm.trans hTBack)
  omega

private theorem selected_odd_four_four_nine_with_first
    (e u : Nat → Nat) (E L i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))

    (hFour : u i=4) (hBefore : i<selected) (hSelectedRoom : selected<L)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hFirst : u 0=1) :
  (let j := i+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i<selected ∧ selected<L ∧
      (∀ k, i≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    FourFollowing e u E L i ∧
    ((j<selected ∧ Q j=9 ∧
        FourNextStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
     (j=selected ∧
        FourNextExitRows (u j) (T j) (R j) (Q j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))) ∧
  (u (i+1)=4 → OddFourFourNineProgress e u E L i selected) := by

  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hSelectedExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hSelectedL : selected<L := hSelectedRoom
  have hParent := selected_matched_one_four_following e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedL hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hFourJ
  obtain ⟨hECurrent,hLowCurrent,hJE,hRows,hEJ,hEJLow,hOutU,hOutT,hOutR⟩ := hParent.2.1
  have hFourAt : u j=4 := hFourJ
  have hRowsAt : FourNextRows (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := hRows
  have hFields : T j=9 ∧ R j=9 ∧ Q j=9 ∧
      carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 := by
    rcases hRowsAt with h | h | h | h | h | h <;> omega
  obtain ⟨hTNineJ,hRNineJ,hQNineJ,hUBK,hTBK,hRBK⟩ := hFields
  have hJLe : j≤selected := by dsimp [j]; omega
  have hJStrict : j<selected := by
    by_cases hEq : j=selected
    · have hAt : Q selected=9 := by simpa only [hEq] using hQNineJ
      rcases hSelectedExit with h | h | h <;> omega
    · omega
  have hKLe : k≤selected := by dsimp [k]; omega
  have hKE : k<E := one_or_successor_back_is_interior u E L k hu hEL
    hU0 hFirst (by omega) (Or.inl hUBK)
  have hKL : k<L := by omega
  have hULK : carry u k=0 := calc
    carry u k=u j/10 := hOutU
    _=0 := by rw [hFourJ]
  have hTLK : carry T k=0 := calc
    carry T k=T j/10 := hOutT
    _=0 := by rw [hTNineJ]
  have hRLK : carry R k=0 := calc
    carry R k=R j/10 := hOutR
    _=0 := by rw [hRNineJ]
  have hEJOne : e j=1+9*carry e (E-j) := by
    rw [hFourJ] at hEJ
    exact hEJ
  have hPred : k-1=j := by dsimp [k]
  have hGrowth := growth_identity e E k he heg (by dsimp [k]; omega) hKE
  rw [heu k hKL,hPred,hEJOne] at hGrowth
  have hDigit : output e k<10 := by
    change (e k+carry e k)%10<10
    exact Nat.mod_lt _ (by decide)
  have hBeta := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
  have hUpper : u k≤11 := by omega
  obtain ⟨hUNine,hTNine,hRNine,hQNine,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩ :=
    actual_low_zero_zero_zero_back_one_one_one u L k hu hKL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hUpper
  have hKStrict : k<selected := by
    by_cases hEq : k=selected
    · have hAt : Q selected=9 := by simpa only [hEq] using hQNine
      rcases hSelectedExit with h | h | h <;> omega
    · omega
  have hRank : selected-k<selected-i := by dsimp [k,j] at *; omega
  have hColumn := column_equation e k
  have hMatched : carry e k=carry e (E-j) := hEJLow
  rw [hMatched] at hColumn
  rw [hUNine] at hGrowth
  have hBalance : e k+carry e (E-k)=8+10*carry e (k+1) := by omega
  have hBack := back_equation e E k he hKE
  have hDelta := carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le _ _)
  have hLowBound := carry_bounded e E he.2.2.1 (k+1) (by omega)
  have hNext : e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) := by
    have hCases : carry e (k+1)=0 ∨ carry e (k+1)=1 := by omega
    rcases hCases with hZero | hOne <;> constructor <;> omega
  exact ⟨hJStrict,hKStrict,hKE,hRank,hUpper,hUNine,hTNine,hRNine,hQNine,
    hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext,hEJOne,hMatched,hNext.1,hNext.2⟩


private theorem selected_odd_seven_eight_with_first
    (e u : Nat → Nat) (E L i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))

    (hFour : u i=4) (hBefore : i<selected) (hSelectedRoom : selected<L)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hFirst : u 0=1) :
  ((let j := i+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i<selected ∧ selected<L ∧
      (∀ k, i≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    FourFollowing e u E L i ∧
    ((j<selected ∧ Q j=9 ∧
        FourNextStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
     (j=selected ∧
        FourNextExitRows (u j) (T j) (R j) (Q j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))) ∧
  (u (i+1)=4 → OddFourFourNineProgress e u E L i selected)) ∧
  (u (i+1)=7 → OddSevenFollowing e u E L i selected) ∧
  (i+1<selected → u (i+1)=8 → OddEightFollowing e u E L i selected) := by
  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hParent := selected_odd_four_four_nine_with_first e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit hFirst
  have hFollowing : FourFollowing e u E L i := hParent.1.2.1
  obtain ⟨_hECurrent,_hCurrentMatched,_hJE,hRows,hEJ,hEMatched,hOutU,hOutT,hOutR⟩ := hFollowing
  have hRowsAt : FourNextRows (u j) (T j) (R j) (Q j)
      (carry u (L-k)) (carry T (L-k)) (carry R (L-k)) := hRows
  have hEJAt : e j=(u j-3)+9*carry e (E-j) := hEJ
  have hMatchedAt : carry e k=carry e (E-j) := hEMatched
  have hOutUAt : carry u k=u j/10 := hOutU
  have hOutTAt : carry T k=T j/10 := hOutT
  have hOutRAt : carry R k=R j/10 := hOutR
  have hExitAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hPrefixAt : ∀ n, i≤n → n<selected → Q n=9 := hPrefix
  have hJLe : j≤selected := Nat.succ_le_of_lt hBefore
  have hIK : i≤k := after_two_ge i
  have hELt : E<L := grown_width_lt E L hEL
  have hPred : k-1=j := predecessor_successor j
  refine ⟨hParent,?_,?_⟩
  · intro hSeven
    have hSevenAt : u j=7 := hSeven
    obtain ⟨hTJ,hRJ,hQJ,hUBK,hTBK,hRBK⟩ := four_seven_fields
      (u j) (T j) (R j) (Q j)
      (carry u (L-k)) (carry T (L-k)) (carry R (L-k)) hRowsAt hSevenAt
    have hJStrict : j<selected := nine_before_selected Q j selected hJLe hQJ hExitAt
    have hKLe : k≤selected := Nat.succ_le_of_lt hJStrict
    have hKE : k<E := one_or_successor_back_is_interior u E L k hu hEL
      hU0 hFirst (by omega) (Or.inr hTBK)
    have hKL : k<L := Nat.lt_trans hKE hELt
    have hK0 : 0<k := Nat.zero_lt_succ j
    have hULK : carry u k=0 := calc
      carry u k=u j/10 := hOutUAt
      _=0 := by rw [hSevenAt]
    have hTLK : carry T k=1 := calc
      carry T k=T j/10 := hOutTAt
      _=1 := by rw [hTJ]
    have hRLK : carry R k=0 := calc
      carry R k=R j/10 := hOutRAt
      _=0 := by rw [hRJ]
    have hCover : Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 :=
      same_selected_cover Q i k selected hIK hKLe hPrefixAt hExitAt
    have hPoint := actual_low_zero_one_zero_back_zero_one_one u L k hu hKL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hCover
    have hPointCopy := hPoint
    obtain ⟨hNextRows,_hUNext,_hTNext,_hRNext⟩ := hPointCopy
    have hBounds := seven_bounds (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows
    have hEJFour : e j=4+9*carry e (E-j) := calc
      e j=(u j-3)+9*carry e (E-j) := hEJAt
      _=4+9*carry e (E-j) := by rw [hSevenAt]
    have hPreviousK : e (k-1)=4+9*carry e (E-(k-1)) := by
      rw [hPred]
      exact hEJFour
    have hLowK : carry e k=carry e (E-(k-1)) := by
      rw [hPred]
      exact hMatchedAt
    have hOffset := seven_offset (u k) hBounds.1 hBounds.2
    have hIncoming := matched_incoming e u E L k 4 (u k-4)
      he hEL heg heu hK0 hKE hPreviousK hLowK hOffset.1 hOffset.2.1 hOffset.2.2
    have hPosition :
        (k<selected ∧ Q k=9 ∧ (u k=7 ∨ u k=8)) ∨
        (k=selected ∧
          ((u k=8 ∧ Q k=10) ∨ (u k=8 ∧ Q k=11) ∨ (u k=9 ∧ Q k=14))) := by
      by_cases hEqual : k=selected
      · have hAt : Q k=10 ∨ Q k=11 ∨ Q k=14 := by
          simpa only [hEqual] using hExitAt
        exact Or.inr ⟨hEqual,seven_exit_values (u k) (T k) (R k) (Q k)
          (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows hAt⟩
      · have hStrict : k<selected := strict_of_le_ne k selected hKLe hEqual
        have hNine : Q k=9 := hPrefixAt k hIK hStrict
        exact Or.inl ⟨hStrict,hNine,seven_strict_values (u k) (T k) (R k) (Q k)
          (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows hNine⟩
    exact ⟨hJStrict,hKLe,hKE,successor_rank i selected hJStrict,
      hSevenAt,hTJ,hRJ,hQJ,hULK,hTLK,hRLK,hUBK,hTBK,hRBK,
      hEJFour,hMatchedAt,hBounds.1,hBounds.2,hPoint,hIncoming.1,hIncoming.2,hPosition⟩
  · intro hBeforeEight hEight
    have hJStrict : j<selected := hBeforeEight
    have hEightAt : u j=8 := hEight
    have hIJ : i≤j := Nat.le_succ i
    have hQJ : Q j=9 := hPrefixAt j hIJ hJStrict
    obtain ⟨hTJ,hRJ,hUBK,hTBK,hRBK⟩ := four_eight_strict_fields
      (u j) (T j) (R j) (Q j)
      (carry u (L-k)) (carry T (L-k)) (carry R (L-k)) hRowsAt hEightAt hQJ
    have hKLe : k≤selected := Nat.succ_le_of_lt hJStrict
    have hKE : k<E := one_or_successor_back_is_interior u E L k hu hEL
      hU0 hFirst (by omega) (Or.inl hUBK)
    have hKL : k<L := Nat.lt_trans hKE hELt
    have hK0 : 0<k := Nat.zero_lt_succ j
    have hULK : carry u k=0 := calc
      carry u k=u j/10 := hOutUAt
      _=0 := by rw [hEightAt]
    have hTLK : carry T k=1 := calc
      carry T k=T j/10 := hOutTAt
      _=1 := by rw [hTJ]
    have hRLK : carry R k=1 := calc
      carry R k=R j/10 := hOutRAt
      _=1 := by rw [hRJ]
    have hCover : Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 :=
      same_selected_cover Q i k selected hIK hKLe hPrefixAt hExitAt
    have hPoint := actual_low_zero_one_one_back_one_zero_one u L k hu hKL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hCover
    have hPointCopy := hPoint
    obtain ⟨hNextRows,_hUNext,_hTNext,_hRNext⟩ := hPointCopy
    have hThirteen : u k=13 := eight_value (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows
    have hEJFive : e j=5+9*carry e (E-j) := calc
      e j=(u j-3)+9*carry e (E-j) := hEJAt
      _=5+9*carry e (E-j) := by rw [hEightAt]
    have hPreviousK : e (k-1)=5+9*carry e (E-(k-1)) := by
      rw [hPred]
      exact hEJFive
    have hLowK : carry e k=carry e (E-(k-1)) := by
      rw [hPred]
      exact hMatchedAt
    have hIncoming := matched_incoming e u E L k 5 8
      he hEL heg heu hK0 hKE hPreviousK hLowK hThirteen (by decide) (by decide)
    have hBackBound := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
    have hAliases := eight_aliases (e k) (carry e (E-k)) (carry e (k+1))
      hBackBound hIncoming.1 hIncoming.2
    have hPosition : (k<selected ∧ Q k=9) ∨
        (k=selected ∧ (Q k=10 ∨ Q k=11 ∨ Q k=14)) := by
      by_cases hEqual : k=selected
      · exact Or.inr ⟨hEqual,by simpa only [hEqual] using hExitAt⟩
      · have hStrict : k<selected := strict_of_le_ne k selected hKLe hEqual
        exact Or.inl ⟨hStrict,hPrefixAt k hIK hStrict⟩
    exact ⟨hJStrict,hKLe,hKE,successor_rank i selected hJStrict,
      hEightAt,hTJ,hRJ,hQJ,hULK,hTLK,hRLK,hUBK,hTBK,hRBK,
      hEJFive,hMatchedAt,hThirteen,hPoint,hIncoming.1,hIncoming.2,hAliases,hPosition⟩



private theorem existing_advanced_frontier
    (e u : Nat → Nat) (E L currentStop selected : Nat)
    (hAdvanced : BaseOneAdvancedComplete e u E L currentStop selected) :
    BaseOneSurvivingDeparture e u E L currentStop selected := by
  have hPosition := hAdvanced.1.1.2.2
  rcases hPosition with hStrict | hEqual
  · obtain ⟨hBefore,_hQ,hRows⟩ := hStrict
    rcases hRows with hFour | hSeven | hEight
    · exact Or.inl ⟨hBefore,hFour.1,hAdvanced.1.2 hFour.1⟩
    · exact Or.inr (Or.inl ⟨hBefore,hSeven.1,hAdvanced.2.1 hSeven.1⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨hBefore,hEight.1,hAdvanced.2.2 hBefore hEight.1⟩))
  · exact Or.inr (Or.inr (Or.inr hEqual))

private theorem existing_advanced_endpoint
    (e u : Nat → Nat) (E L currentStop selected : Nat)
    (hAdvanced : BaseOneAdvancedComplete e u E L currentStop selected)
    (hEndpoint : selected=E) :
    BaseOneEndpointDeparture e u E L currentStop selected := by
  have hFrontier := existing_advanced_frontier e u E L currentStop selected hAdvanced
  rcases hFrontier with hFour | hSeven | hEight | hEqual
  · exact Or.inl hFour
  · have hSaved : OddSevenFollowing e u E L currentStop selected := hSeven.2.2
    obtain ⟨_,_,hRoom,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hPosition⟩ := hSaved
    have hStrict : (currentStop+1)+1<selected := by
      rw [hEndpoint]
      exact hRoom
    have hValues : u ((currentStop+1)+1)=7 ∨ u ((currentStop+1)+1)=8 := by
      rcases hPosition with hBefore | hAt
      · exact hBefore.2.2
      · have hBad : ¬((currentStop+1)+1)=selected := Nat.ne_of_lt hStrict
        exact False.elim (hBad hAt.1)
    exact Or.inr (Or.inl ⟨hSeven.1,hSeven.2.1,hSeven.2.2,hStrict,hValues⟩)
  · have hSaved : OddEightFollowing e u E L currentStop selected := hEight.2.2
    obtain ⟨_,_,hRoom,_,_,_,_,_,_,_,_,_,_,_,_,_,hThirteen,_,_,_,_,hPosition⟩ := hSaved
    have hStrict : (currentStop+1)+1<selected := by
      rw [hEndpoint]
      exact hRoom
    have hNine : MirroredThirdRow u L ((currentStop+1)+1)=9 := by
      rcases hPosition with hBefore | hAt
      · exact hBefore.2
      · have hBad : ¬((currentStop+1)+1)=selected := Nat.ne_of_lt hStrict
        exact False.elim (hBad hAt.1)
    exact Or.inr (Or.inr
      ⟨hEight.1,hEight.2.1,hEight.2.2,hStrict,hThirteen,hNine⟩)
  · have hRoom : currentStop+1<E := hAdvanced.1.1.2.1.2.2.1
    have hAt : currentStop+1=E := hEqual.1.trans hEndpoint
    have hBad : ¬currentStop+1=E := Nat.ne_of_lt hRoom
    exact False.elim (hBad hAt)

theorem selected_base_one_stop_frontier
    (e u : Nat → Nat) (E L origin currentStop selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ v, v<L → nextColumns e E v=u v)
    (hCurrent0 : 0<currentStop) (hCurrentE : currentStop<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hOrigin : origin<currentStop)
    (hLe : currentStop≤selected) (hSelectedRoom : selected<L)
    (hFrame : Frame e u E L currentStop 1)
    (hCases : u currentStop=4 ∨ u currentStop=6 ∨ u currentStop=8)
    (hEqual : currentStop=selected → u currentStop=8)
    (hPrefix : ∀ v, currentStop≤v → v<selected → MirroredThirdRow u L v=9)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14) :
    BaseOneStopFrontier e u E L origin currentStop selected := by
  have hParent := selected_base_one_stop_return e u E L origin currentStop selected
    he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0 hOrigin hLe hSelectedRoom
    hFrame hCases hEqual hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hFirst hFour
  have hBefore : currentStop<selected := by
    by_cases hSame : currentStop=selected
    · have hEight : u currentStop=8 := hEqual hSame
      exact False.elim ((by decide : (4:Nat)≠8) (hFour.symm.trans hEight))
    · omega
  obtain ⟨hPrevious,hELow,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hFrame
  have hAdvanced : BaseOneAdvancedComplete e u E L currentStop selected :=
    selected_odd_seven_eight_with_first e u E L currentStop selected
      he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB hPrevious hELow
      hFour hBefore hSelectedRoom hPrefix hExit hFirst
  exact ⟨hAdvanced,existing_advanced_frontier e u E L currentStop selected hAdvanced,
    existing_advanced_endpoint e u E L currentStop selected hAdvanced⟩


end P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopFrontier
