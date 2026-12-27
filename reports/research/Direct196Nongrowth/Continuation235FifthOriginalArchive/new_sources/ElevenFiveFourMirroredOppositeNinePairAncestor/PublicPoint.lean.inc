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

