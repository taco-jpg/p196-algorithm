import P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet

/-! Two conditional SAME-row columns. The actual U9 guard is retained; no persistent run or imported predecessor history is asserted. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

private theorem large_base_impossible (a alpha back low base : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hBack : back≤1)
    (hLow : low=(a+alpha)/10) (hBase : 11≤base)
    (hBalance : a+back=base+10*low) : False := by
  have hLBound : low≤1 := by omega
  by_cases hZero : low=0
  · have hA : a≤9 := by omega
    omega
  · have hOne : low=1 := by omega
    omega

private theorem terminal_bounded_offset
    (a alpha inner back low e offset base : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hBackBound : back≤1) (hBase : 2≤base) (hBase8 : base≤8)
    (hSum : base+offset=8)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hE : e=8 ∨ e=17) (hBalance : a+back+offset=e+10*low) :
    e=8 ∧ a=base+9*back ∧ low=back := by
  rcases hE with hEight | hSeventeen
  · have hBal : a+back=base+10*low := by omega
    have h := incoming_a_base a alpha inner back low base ha hAlpha hInner
      (by omega) hBase8 hBack hLow hBal
    exact ⟨hEight,h.1,h.2⟩
  · have hBal : a+back=(base+9)+10*low := by omega
    exact False.elim (large_base_impossible a alpha back low (base+9)
      ha hAlpha hBackBound hLow (by omega) hBal)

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

private theorem pair_room_e (E L k : Nat)
    (hLE : L=E+1) (hRoom : k+2<E) :
    k+1<E ∧ k+1<L ∧ (k+1)+1<E ∧ (k+1)+1<L := by
  omega

private theorem pair_room_a (A E k : Nat)
    (hEA : E=A+1) (hRoom : k+2<A) :
    k+1<A ∧ (k+1)+1<A ∧ k+2<E := by
  omega

private theorem base_parameters (base : Nat) (hBase : base=5 ∨ base=7) :
    3≤base ∧ 1≤10-base ∧ 10-base≤8 ∧
    (10-base)+base=10 ∧ 2≤base-2 ∧ base-2≤8 ∧
    (base-2)+(10-base)=8 := by
  rcases hBase with hFive | hSeven <;> omega

private theorem one_or_ten_offset
    (a alpha inner back low e offset base : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hInner : inner≤1)
    (hOffset : 3≤offset) (hBase : 1≤base) (hBase8 : base≤8)
    (hSum : base+offset=10)
    (hBack : back=(a+inner)/10) (hLow : low=(a+alpha)/10)
    (hE : e=1 ∨ e=10) (hBalance : a+back+offset=e+10*low) :
    e=10 ∧ a=base+9*back ∧ low=back := by
  rcases hE with hOne | hTen
  · have hLowBound : low≤1 := by omega
    have hSmall : a≤8 := by omega
    have hDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hDiv] at hLow
    omega
  · have hBalance' : a+back=base+10*low := by omega
    have h := incoming_a_base a alpha inner back low base
      ha hAlpha hInner hBase hBase8 hBack hLow hBalance'
    exact ⟨hTen,h.1,h.2⟩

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

private theorem eight_seventeen_one_ten
    (e u : Nat → Nat) (E L k : Nat)
    (he : Admissible E e) (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hRoom : k+1<E)
    (hEPrevious : e k=8+9*carry e (E-k))
    (hELow : carry e (k+1)=carry e (E-k))
    (hUNine : u (k+1)=9) :
    let p := k+1
    carry e (E-k)≤1 ∧ carry e (E-p)≤1 ∧
    carry e (E-(p+1))≤1 ∧ carry e (p+1)≤1 ∧
    e p+carry e (E-p)=1+10*carry e (p+1) ∧
    e p=1+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) ∧
    ((e p=1 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨
      (e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1)) := by
  let p := k+1
  have hpE : p<E := hRoom
  have hpL : p<L := by omega
  have hp0 : 0<p := Nat.zero_lt_succ k
  have hPrev : p-1=k := Nat.add_sub_cancel k 1
  have hEP : carry e p=carry e (E-k) := hELow
  have hUP : u p=9 := hUNine
  have hPreviousBound : carry e (E-k)≤1 :=
    carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le E k)
  have hBackBound : carry e (E-p)≤1 :=
    carry_bounded e E he.2.2.1 (E-p) (Nat.sub_le E p)
  have hInnerBound : carry e (E-(p+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(p+1)) (Nat.sub_le E (p+1))
  have hLowBound : carry e (p+1)≤1 :=
    carry_bounded e E he.2.2.1 (p+1) (Nat.succ_le_of_lt hpE)
  have hGrowth := growth_identity e E p he heg hp0 hpE
  rw [hPrev,heu p hpL,hEPrevious,hUP] at hGrowth
  have hColumn := column_equation e p
  rw [hEP] at hColumn
  have hBalance : e p+carry e (E-p)=1+10*carry e (p+1) := by
    omega
  have hRef := back_equation e E p he hpE
  have hLow : carry e (p+1)=(e p+carry e (E-k))/10 := by
    change (e p+carry e p)/10=(e p+carry e (E-k))/10
    rw [hEP]
  have hProfile := incoming_a_base (e p) (carry e (E-k))
    (carry e (E-(p+1))) (carry e (E-p)) (carry e (p+1)) 1
    (he.2.2.1 p hpE) hPreviousBound hInnerBound (by decide) (by decide)
    hRef hLow hBalance
  have hCases :
      (e p=1 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨
      (e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1) := by
    by_cases hZero : carry e (E-p)=0
    · exact Or.inl ⟨by omega,hZero,by omega⟩
    · have hOne : carry e (E-p)=1 := by omega
      exact Or.inr ⟨by omega,hOne,by omega⟩
  exact ⟨hPreviousBound,hBackBound,hInnerBound,hLowBound,hBalance,
    hProfile.1,hProfile.2,hCases⟩

private theorem regular_incoming_data
    (a e : Nat → Nat) (A E k offset : Nat)
    (ha : Admissible A a) (hEA : E=A+1)
    (hag : carry a A=1) (hae : ∀ j, j<E → nextColumns a A j=e j)
    (hRoom : k+1<A)
    (hPrevious : a k=offset+9*carry a (A-k))
    (hLow : carry a (k+1)=carry a (A-k)) :
    let p := k+1
    a p≤18 ∧ carry a (A-k)≤1 ∧ carry a (A-(p+1))≤1 ∧
    carry a (A-p)≤1 ∧
    carry a (A-p)=(a p+carry a (A-(p+1)))/10 ∧
    carry a (p+1)=(a p+carry a (A-k))/10 ∧
    a p+carry a (A-p)+offset=e p+10*carry a (p+1) := by
  let p := k+1
  have hpA : p<A := hRoom
  have hLowP : carry a p=carry a (A-k) := hLow
  have hOriginal := incoming_column_balance a e A E k ha hEA hag hae hRoom
  have hBalance := shifted_balance (a p) (a k) (carry a (A-k))
    (carry a (A-p)) (carry a p) (carry a (p+1)) (e p) offset
    hPrevious hLowP hOriginal
  have hPreviousBound : carry a (A-k)≤1 :=
    carry_bounded a A ha.2.2.1 (A-k) (Nat.sub_le A k)
  have hInnerBound : carry a (A-(p+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(p+1)) (Nat.sub_le A (p+1))
  have hBackBound : carry a (A-p)≤1 :=
    carry_bounded a A ha.2.2.1 (A-p) (Nat.sub_le A p)
  have hBack := back_equation a A p ha hpA
  have hLowNext : carry a (p+1)=(a p+carry a (A-k))/10 := by
    change (a p+carry a p)/10=(a p+carry a (A-k))/10
    rw [hLowP]
  exact ⟨ha.2.2.1 p hpA,hPreviousBound,hInnerBound,hBackBound,
    hBack,hLowNext,hBalance⟩

theorem physical_eight_seventeen_nine_pair
    (e u : Nat → Nat) (E L k : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hRoom : k+2<E)
    (hEPrevious : e k=8+9*carry e (E-k))
    (hELow : carry e (k+1)=carry e (E-k))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=1)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(k+1))=1)
    (hUNine : u (k+1)=9) :
    let p := k+1
    let q := p+1
    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=9 ∧
    carry u (L-(p+1))=1 ∧ carry T (L-(p+1))=0 ∧ carry R (L-(p+1))=1 ∧
    carry u (p+1)=0 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0) ∧
    (    carry e (E-k)≤1 ∧ carry e (E-p)≤1 ∧
    carry e (E-(p+1))≤1 ∧ carry e (p+1)≤1 ∧
    e p+carry e (E-p)=1+10*carry e (p+1) ∧
    e p=1+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) ∧
    ((e p=1 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨
      (e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1))) ∧
    (    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u q=9 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry u (L-(q+1))=1 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=1 ∧
    carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=0) ∧
    carry e (E-(q-1))≤1 ∧ carry e (E-q)≤1 ∧
    carry e (E-(q+1))≤1 ∧ carry e (q+1)≤1 ∧
    u q+carry e (E-(q-1))=output e q+1+carry e (E-q) ∧
    e q+carry e (E-q)=8+10*carry e (q+1) ∧
    e q=8+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
    ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
      (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1))) := by
  let p := k+1
  let q := p+1
  obtain ⟨hpE,hpL,hqE,_hqL⟩ := pair_room_e E L k hLE hRoom
  have hUpper : u p≤11 := by
    have hValue : u p=9 := hUNine
    rw [hValue]
    decide
  have hFirst :=
    ElevenFiveFourMirroredFourNineInlet.actual_reflected_one_upper_eleven
      u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper
  have hEProfile := eight_seventeen_one_ten e u E L k he hLE heg heu
    hpE hEPrevious hELow hUNine
  have hFirstCopy := hFirst
  obtain ⟨_hUAt,_hTAt,_hRAt,_hQAt,hUBNext,hTBNext,hRBNext,
    hULNext,hTLNext,hRLNext⟩ := hFirstCopy
  have hEProfileCopy := hEProfile
  obtain ⟨_hPrevBound,_hBackBound,_hInnerBound,_hLowBound,_hBalance,
    hValue,hLow,_hCases⟩ := hEProfileCopy
  have hPreviousIndex : q-1=p := Nat.add_sub_cancel p 1
  have hPreviousQ : e (q-1)=1+9*carry e (E-(q-1)) := by
    rw [hPreviousIndex]
    exact hValue
  have hLowQ : carry e q=carry e (E-(q-1)) := by
    rw [hPreviousIndex]
    exact hLow
  have hSecond :=
    ElevenFiveFourMirroredFourNineInlet.physical_one_ten_incoming_nine
      e u E L q he hu hLE heg heu (Nat.zero_lt_succ p) hqE
      hPreviousQ hLowQ hU0 hT0 hR0
      hULNext hUBNext hTLNext hTBNext hRLNext hRBNext
  exact ⟨hFirst,hEProfile,hSecond⟩

theorem physical_seven_five_nine_pair
    (a e u : Nat → Nat) (A E L k base : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hEA : E=A+1) (hLE : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hRoom : k+2<A) (hBase : base=5 ∨ base=7)
    (hAPrevious : a k=base+9*carry a (A-k))
    (hALow : carry a (k+1)=carry a (A-k))
    (hEPrevious : e k=8+9*carry e (E-k))
    (hELow : carry e (k+1)=carry e (E-k))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=1)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(k+1))=1)
    (hUNine : u (k+1)=9) :
    (    let p := k+1
    let q := p+1
    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=9 ∧
    carry u (L-(p+1))=1 ∧ carry T (L-(p+1))=0 ∧ carry R (L-(p+1))=1 ∧
    carry u (p+1)=0 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0) ∧
    (    carry e (E-k)≤1 ∧ carry e (E-p)≤1 ∧
    carry e (E-(p+1))≤1 ∧ carry e (p+1)≤1 ∧
    e p+carry e (E-p)=1+10*carry e (p+1) ∧
    e p=1+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) ∧
    ((e p=1 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨
      (e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1))) ∧
    (    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u q=9 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry u (L-(q+1))=1 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=1 ∧
    carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=0) ∧
    carry e (E-(q-1))≤1 ∧ carry e (E-q)≤1 ∧
    carry e (E-(q+1))≤1 ∧ carry e (q+1)≤1 ∧
    u q+carry e (E-(q-1))=output e q+1+carry e (E-q) ∧
    e q+carry e (E-q)=8+10*carry e (q+1) ∧
    e q=8+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
    ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
      (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1)))) ∧
    (    let p := k+1
    let q := p+1
    carry a (A-k)≤1 ∧ carry a (A-p)≤1 ∧ carry a (A-q)≤1 ∧
    carry a (A-(q+1))≤1 ∧
    a p+carry a p+a k+carry a (A-p)=
      e p+10*carry a (A-k)+10*carry a q ∧
    a q+carry a q+a p+carry a (A-q)=
      e q+10*carry a (A-p)+10*carry a (q+1) ∧
    e p=10 ∧ carry e (E-p)=1 ∧ carry e q=1 ∧
    a p=(10-base)+9*carry a (A-p) ∧ carry a q=carry a (A-p) ∧
    e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧
    a q=(base-2)+9*carry a (A-q) ∧ carry a (q+1)=carry a (A-q)) := by
  let p := k+1
  let q := p+1
  obtain ⟨hpA,hqA,hRoomE⟩ := pair_room_a A E k hEA hRoom
  obtain ⟨hOffset,hFirstBase,hFirstBase8,hSum,hLastBase,hLastBase8,hLastSum⟩ :=
    base_parameters base hBase
  have hPair := physical_eight_seventeen_nine_pair e u E L k he hu hLE heg heu
    hRoomE hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine
  have hFirstECopy := hPair.2.1
  obtain ⟨_hPrevE,_hBackE,_hInnerE,_hLowE,_hBalanceE,_hValueE,
    _hLowEqE,hFirstECases⟩ := hFirstECopy
  have hFirstECover : e p=1 ∨ e p=10 := by
    rcases hFirstECases with hOne | hTen
    · exact Or.inl hOne.1
    · exact Or.inr hTen.1
  have hSecondECopy := hPair.2.2
  obtain ⟨_hPointQ,_hPrevQ,_hBackQ,_hInnerQ,_hLowQ,_hIdentityQ,
    _hBalanceQ,_hValueQ,_hLowEqQ,hSecondECases⟩ := hSecondECopy
  have hSecondECover : e q=8 ∨ e q=17 := by
    rcases hSecondECases with hEight | hSeventeen
    · exact Or.inl hEight.1
    · exact Or.inr hSeventeen.1
  have hFirstData := regular_incoming_data a e A E k base
    ha hEA hag hae hpA hAPrevious hALow
  obtain ⟨hAP,hAlpha,hInnerP,hBackP,hRefP,hLowP,hBalanceP⟩ := hFirstData
  have hFirst := one_or_ten_offset (a p) (carry a (A-k))
    (carry a (A-(p+1))) (carry a (A-p)) (carry a (p+1)) (e p)
    base (10-base) hAP hAlpha hInnerP hOffset hFirstBase hFirstBase8 hSum
    hRefP hLowP hFirstECover hBalanceP
  have hSecondData := regular_incoming_data a e A E p (10-base)
    ha hEA hag hae hqA hFirst.2.1 hFirst.2.2
  obtain ⟨hAQ,_hAlphaQ,hInnerQ,hBackQ,hRefQ,hLowQ,hBalanceAQ⟩ := hSecondData
  have hSecond := terminal_bounded_offset (a q) (carry a (A-p))
    (carry a (A-(q+1))) (carry a (A-q)) (carry a (q+1)) (e q)
    (10-base) (base-2) hAQ hBackP hInnerQ hBackQ hLastBase hLastBase8
    hLastSum hRefQ hLowQ hSecondECover hBalanceAQ
  have hFirstBits := select_ten (e p) (carry e (E-p)) (carry e (p+1))
    hFirst.1 hFirstECases
  have hSecondBits := select_eight (e q) (carry e (E-q)) (carry e (q+1))
    hSecond.1 hSecondECases
  have hOriginalP := incoming_column_balance a e A E k ha hEA hag hae hpA
  have hOriginalQ := incoming_column_balance a e A E p ha hEA hag hae hqA
  exact ⟨hPair,hAlpha,hBackP,hBackQ,hInnerQ,hOriginalP,hOriginalQ,
    hFirst.1,hFirstBits.1,hFirstBits.2,hFirst.2.1,hFirst.2.2,
    hSecond.1,hSecondBits.1,hSecondBits.2,hSecond.2.1,hSecond.2.2⟩

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn.physical_seven_five_nine_pair

end P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn
