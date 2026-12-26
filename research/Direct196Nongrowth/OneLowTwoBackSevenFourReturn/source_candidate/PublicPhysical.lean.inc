theorem physical_three_twelve_low_zero_one_one_return
    (e u : Nat → Nat) (E L k : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hk : k<E) (hFirst : u 0=1)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=0)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(k+1))=0)
    (hECurrent : e k=3+9*carry e (E-k))
    (hEMatched : carry e (k+1)=carry e (E-k)) :
    SevenFourReturnProfile e u E L k := by
  let ell := k+1
  let m := ell+1
  let T := nextColumns u L
  have hFirstTen := growing_one_outer_ten e u E L he hEL heg heu hFirst
  have hCurrentNotTen : e k≠10 := by
    rw [hECurrent]
    omega
  have hEllE := room_after_non_ten_e e E k he hk hFirstTen hCurrentNotTen
  have hEllL : ell<L := by omega
  have hPred : ell-1=k := Nat.add_sub_cancel k 1
  have hAlpha : carry e (E-k)≤1 := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
  have hGrowth := growth_identity e E ell he heg (Nat.zero_lt_succ k) hEllE
  rw [heu ell hEllL,hPred,hECurrent] at hGrowth
  have hLower := growth_three_lower (u ell) (output e ell)
    (carry e (E-k)) (carry e (E-ell)) hAlpha hGrowth
  have hPoint := physical_low_zero_one_one_lower_two u L ell hu hEllL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hLower
  obtain ⟨hR9,hQ9,hTBNext,hRBNext,hULNext,hRLNext,hCases⟩ := hPoint
  have hFourProfile : u ell=4 ∧ T ell=9 ∧
      carry u (L-(ell+1))=1 ∧ carry T (ell+1)=1 := by
    rcases hCases with ⟨hTwo,_hT4,hUBNext0,_hTLNext0⟩ | hFour
    · have hGrowthTwo : 2+10*carry e (E-k)=
          output e ell+(3+9*carry e (E-k))+carry e (E-ell) := by
        have hAtGrowth : u ell+10*carry e (E-k)=
            output e ell+(3+9*carry e (E-k))+carry e (E-ell) := hGrowth
        simpa only [hTwo] using hAtGrowth
      obtain ⟨hAlphaOne,hDigitZero,hBackZero⟩ := three_growth_two
        (output e ell) (carry e (E-k)) (carry e (E-ell)) hAlpha hGrowthTwo
      have hELowOne : carry e ell=1 := hEMatched.trans hAlphaOne
      have hEBack := back_equation e E ell he hEllE
      have hZeroDigit : 0=(e ell+1)%10+(e ell+carry e (E-(ell+1)))/10 := by
        have hZeroSum : 0=output e ell+carry e (E-ell) := by rw [hDigitZero,hBackZero]
        change 0=(e ell+carry e ell)%10+carry e (E-ell) at hZeroSum
        rw [hELowOne,hEBack] at hZeroSum
        exact hZeroSum
      have hENine := zero_after_one (e ell) (carry e (E-(ell+1))) hZeroDigit
      have hNotTen : e ell≠10 := by
        simpa only [hENine] using (by decide : (9:Nat)≠10)
      have hME := room_after_non_ten_e e E ell he hEllE hFirstTen hNotTen
      have hML : m<L := by omega
      have hPredM : m-1=ell := Nat.add_sub_cancel ell 1
      have hGrowthM := growth_identity e E m he heg (Nat.zero_lt_succ ell) hME
      rw [heu m hML,hPredM,hENine,hBackZero] at hGrowthM
      have hLowerM : 9≤u m := by omega
      exact False.elim (physical_zero_low_nine_impossible
        u L m hu hML hU0 hULNext hUBNext0 hTBNext hLowerM)
    · exact hFour
  obtain ⟨hU4,hT9,hUBNext,hTLNext⟩ := hFourProfile
  have hPrevious : e (ell-1)=3+9*carry e (E-(ell-1)) := by
    rw [hPred]
    exact hECurrent
  have hLow : carry e ell=carry e (E-(ell-1)) := by
    rw [hPred]
    exact hEMatched
  have hNext : nextColumns e E ell=3+1 := (heu ell hEllL).trans hU4
  have hNextE := matched_e_step e E ell 3 1 he (Nat.zero_lt_succ k) hEllE heg
    (by decide) (by decide) hPrevious hLow hNext
  exact ⟨hFirstTen,hEllE,hLower,hU4,hT9,hR9,hQ9,hUBNext,hTBNext,hRBNext,
    hULNext,hTLNext,hRLNext,hECurrent,hEMatched,hNextE.1,hNextE.2⟩

