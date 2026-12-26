import P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourNineThirteen

/-! SAME Q11four/Q12nine current and incoming index14 classification.
Every actual carry correlation and the entire finite-exit parent are retained.
A fixed scalar assignment below has no claimed global realization. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourNineFourteen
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

private theorem fourteen_current_scalar
    (x y z q ul tl rl eta theta phi : Nat)
    (hEta : eta ≤ 1) (hTheta : theta ≤ 1) (hPhi : phi ≤ 1)
    (hUB : 1 = (x+eta)/10) (hTB : 0 = (y+theta)/10)
    (hRB : 1 = (z+phi)/10)
    (hUL : ul = x/10) (hTL : tl = (y+1)/10) (hRL : rl = z/10)
    (hU : y+10*(ul+1) = 2*x+eta)
    (hT : z+10*tl = 2*y+1+theta)
    (hR : q+10*(rl+1) = 2*z+phi)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    (x=9 ∨ x=12 ∨ x=13 ∨ x=14) ∧
    ((x=9 ∧ y=9 ∧ z=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
        ul=0 ∧ tl=1 ∧ rl=0) ∨
     (x=12 ∧ y=4 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧
        ul=1 ∧ tl=0 ∧ rl=0) ∨
     (x=13 ∧ y=6 ∧ z=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧
        ul=1 ∧ tl=0 ∧ rl=1) ∨
     (x=13 ∧ y=7 ∧ z=15 ∧ q=10+phi ∧ eta=1 ∧ theta=0 ∧
        ul=1 ∧ tl=0 ∧ rl=1) ∨
     (x=14 ∧ y=8 ∧ z=17 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧
        ul=1 ∧ tl=0 ∧ rl=1) ∨
     (x=14 ∧ y=9 ∧ z=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
        ul=1 ∧ tl=1 ∧ rl=0)) := by
  have hxLower : 9 ≤ x := by omega
  have hxUpper : x ≤ 19 := by omega
  have hyUpper : y ≤ 9 := by omega
  have hzLower : 9 ≤ z := by omega
  by_cases hNine : x=9
  · have hEtaOne : eta=1 := by omega
    have hULZero : ul=0 := by omega
    have hYNine : y=9 := by omega
    have hThetaZero : theta=0 := by omega
    have hTLOne : tl=1 := by omega
    have hZNine : z=9 := by omega
    have hPhiOne : phi=1 := by omega
    have hRLZero : rl=0 := by omega
    have hQNine : q=9 := by omega
    exact ⟨Or.inl hNine,Or.inl ⟨hNine,hYNine,hZNine,hQNine,hEtaOne,
      hThetaZero,hPhiOne,hULZero,hTLOne,hRLZero⟩⟩
  · have hxTen : 10 ≤ x := by omega
    have hULOne : ul=1 := by omega
    have hxFourteen : x ≤ 14 := by omega
    have hxTwelve : 12 ≤ x := by
      by_cases hTwelve : 12 ≤ x
      · exact hTwelve
      · have hyThree : y ≤ 3 := by omega
        have hTLZero : tl=0 := by omega
        omega
    have hxCases : x=12 ∨ x=13 ∨ x=14 := by omega
    refine ⟨Or.inr hxCases,?_⟩
    have hEtaCases : eta=0 ∨ eta=1 := by omega
    have hThetaCases : theta=0 ∨ theta=1 := by omega
    rcases hxCases with hTwelve | hThirteen | hFourteen
    · rcases hEtaCases with hEtaZero | hEtaOne
      · have hYFour : y=4 := by omega
        have hTLZero : tl=0 := by omega
        rcases hThetaCases with hThetaZero | hThetaOne
        · have hZNine : z=9 := by omega
          have hPhiOne : phi=1 := by omega
          have hRLZero : rl=0 := by omega
          have hQNine : q=9 := by omega
          exact Or.inr (Or.inl ⟨hTwelve,hYFour,hZNine,hQNine,hEtaZero,
            hThetaZero,hPhiOne,hULOne,hTLZero,hRLZero⟩)
        · have hZTen : z=10 := by omega
          have hRLOne : rl=1 := by omega
          exfalso
          omega
      · have hYFive : y=5 := by omega
        have hTLZero : tl=0 := by omega
        have hZBounds : 11 ≤ z ∧ z ≤ 12 := by omega
        have hRLOne : rl=1 := by omega
        exfalso
        omega
    · rcases hEtaCases with hEtaZero | hEtaOne
      · have hYSix : y=6 := by omega
        have hTLZero : tl=0 := by omega
        have hZBounds : 13 ≤ z ∧ z ≤ 14 := by omega
        have hRLOne : rl=1 := by omega
        have hThetaOne : theta=1 := by omega
        have hPhiOne : phi=1 := by omega
        have hZFourteen : z=14 := by omega
        have hQNine : q=9 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hThirteen,hYSix,hZFourteen,hQNine,
          hEtaZero,hThetaOne,hPhiOne,hULOne,hTLZero,hRLOne⟩))
      · have hYSeven : y=7 := by omega
        have hTLZero : tl=0 := by omega
        have hZBounds : 15 ≤ z ∧ z ≤ 16 := by omega
        have hRLOne : rl=1 := by omega
        rcases hThetaCases with hThetaZero | hThetaOne
        · have hZFifteen : z=15 := by omega
          have hQ : q=10+phi := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hThirteen,hYSeven,hZFifteen,
            hQ,hEtaOne,hThetaZero,hULOne,hTLZero,hRLOne⟩)))
        · exfalso
          omega
    · rcases hEtaCases with hEtaZero | hEtaOne
      · have hYEight : y=8 := by omega
        have hTLZero : tl=0 := by omega
        have hZBounds : 17 ≤ z ∧ z ≤ 18 := by omega
        have hRLOne : rl=1 := by omega
        have hThetaZero : theta=0 := by omega
        have hPhiZero : phi=0 := by omega
        have hZSeventeen : z=17 := by omega
        have hQFourteen : q=14 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hFourteen,hYEight,
          hZSeventeen,hQFourteen,hEtaZero,hThetaZero,hPhiZero,hULOne,hTLZero,hRLOne⟩))))
      · have hYNine : y=9 := by omega
        have hThetaZero : theta=0 := by omega
        have hTLOne : tl=1 := by omega
        have hZNine : z=9 := by omega
        have hPhiOne : phi=1 := by omega
        have hRLZero : rl=0 := by omega
        have hQNine : q=9 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hFourteen,hYNine,
          hZNine,hQNine,hEtaOne,hThetaZero,hPhiOne,hULOne,hTLOne,hRLZero⟩))))

private theorem last_fourteen_profile
    (u e o el eb ebNext : Nat)
    (heLower : 3 ≤ e) (heUpper : e ≤ 13)
    (heb : eb ≤ 1) (hebNext : ebNext ≤ 1)
    (hreflection : eb = (e+ebNext)/10)
    (hcolumn : o+10*el = e)
    (hbalance : u = o+8+eb) :
    (u=9 → e=10 ∧ eb=1 ∧ el=1) ∧
    (u=12 → (e=4 ∧ eb=0 ∧ el=0) ∨ (e=13 ∧ eb=1 ∧ el=1)) ∧
    (u=13 → e=5 ∧ eb=0 ∧ el=0) ∧
    (u=14 → e=6 ∧ eb=0 ∧ el=0) := by
  have hEq : e+8+eb = u+10*el := by omega
  have hCases : eb=0 ∨ eb=1 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro hu
    rcases hCases with hZero | hOne
    · have heSmall : e ≤ 9 := by omega
      omega
    · have heLarge : 9 ≤ e := by omega
      exact ⟨by omega,hOne,by omega⟩
  · intro hu
    rcases hCases with hZero | hOne
    · have heSmall : e ≤ 9 := by omega
      exact Or.inl ⟨by omega,hZero,by omega⟩
    · have heLarge : 9 ≤ e := by omega
      exact Or.inr ⟨by omega,hOne,by omega⟩
  · intro hu
    rcases hCases with hZero | hOne
    · have heSmall : e ≤ 9 := by omega
      exact ⟨by omega,hZero,by omega⟩
    · have heLarge : 9 ≤ e := by omega
      omega
  · intro hu
    rcases hCases with hZero | hOne
    · have heSmall : e ≤ 9 := by omega
      exact ⟨by omega,hZero,by omega⟩
    · have heLarge : 9 ≤ e := by omega
      omega

private theorem middle_fourteen_profile
    (e a o al ab abNext : Nat)
    (ha : a ≤ 13) (hab : ab ≤ 1) (habNext : abNext ≤ 1)
    (hreflection : ab = (a+abNext)/10)
    (hcolumn : o+10*al = a)
    (hbalance : e = o+3+ab) :
    (e=10 → a=7 ∧ ab=0 ∧ al=0) ∧
    (e=4 → (a=1 ∧ ab=0 ∧ al=0) ∨ (a=10 ∧ ab=1 ∧ al=1)) ∧
    (e=13 → a=9 ∧ ab=1 ∧ abNext=1 ∧ al=0) ∧
    (e=5 → (a=2 ∧ ab=0 ∧ al=0) ∨ (a=11 ∧ ab=1 ∧ al=1)) ∧
    (e=6 → (a=3 ∧ ab=0 ∧ al=0) ∨ (a=12 ∧ ab=1 ∧ al=1)) := by
  have hEq : a+3+ab = e+10*al := by omega
  have hCases : ab=0 ∨ ab=1 := by omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro he
    rcases hCases with hZero | hOne
    · have haSmall : a ≤ 9 := by omega
      exact ⟨by omega,hZero,by omega⟩
    · have haLarge : 9 ≤ a := by omega
      omega
  · intro he
    rcases hCases with hZero | hOne
    · have haSmall : a ≤ 9 := by omega
      exact Or.inl ⟨by omega,hZero,by omega⟩
    · have haLarge : 9 ≤ a := by omega
      exact Or.inr ⟨by omega,hOne,by omega⟩
  · intro he
    rcases hCases with hZero | hOne
    · have haSmall : a ≤ 9 := by omega
      omega
    · have haLarge : 9 ≤ a := by omega
      have haNine : a=9 := by omega
      exact ⟨haNine,hOne,by omega,by omega⟩
  · intro he
    rcases hCases with hZero | hOne
    · have haSmall : a ≤ 9 := by omega
      exact Or.inl ⟨by omega,hZero,by omega⟩
    · have haLarge : 9 ≤ a := by omega
      exact Or.inr ⟨by omega,hOne,by omega⟩
  · intro he
    rcases hCases with hZero | hOne
    · have haSmall : a ≤ 9 := by omega
      exact Or.inl ⟨by omega,hZero,by omega⟩
    · have haLarge : 9 ≤ a := by omega
      exact Or.inr ⟨by omega,hOne,by omega⟩

private theorem first_fourteen_low_zero
    (f a o fl fb fbNext : Nat)
    (hf : f ≤ 18) (ho : o ≤ 9) (hfb : fb ≤ 1) (hfbNext : fbNext ≤ 1)
    (hreflection : fb = (f+fbNext)/10)
    (hcolumn : o+10*fl = f)
    (hbalance : f+fb+2 = a+10*fl) :
    (f+2=a ∧ fb=0 ∧ fl=0 ∧ (f=9 → fbNext=0)) ∨
    (f=9 ∧ a=12 ∧ fb=1 ∧ fbNext=1 ∧ fl=0) ∨
    (f+3=a+10 ∧ fb=1 ∧ fl=1 ∧ 10≤f) := by
  by_cases hSmall : f ≤ 9
  · have hFLZero : fl=0 := by omega
    have hCases : fb=0 ∨ fb=1 := by omega
    rcases hCases with hZero | hOne
    · refine Or.inl ⟨by omega,hZero,hFLZero,?_⟩
      intro hNine
      omega
    · have hFNine : f=9 := by omega
      exact Or.inr (Or.inl ⟨hFNine,by omega,hOne,by omega,hFLZero⟩)
  · have hLarge : 10 ≤ f := by omega
    have hFBOne : fb=1 := by omega
    have hFLOne : fl=1 := by omega
    exact Or.inr (Or.inr ⟨by omega,hFBOne,hFLOne,hLarge⟩)

private theorem first_fourteen_low_one
    (f a o fl fb fbNext k : Nat)
    (hf : f ≤ 18) (ho : o ≤ 9) (hfb : fb ≤ 1) (hfbNext : fbNext ≤ 1)
    (hreflection : fb = (f+fbNext)/10)
    (hcolumn : o+10*fl = f+1)
    (hbalance : f+fb+k = a+10*fl) :
    (f+k=a ∧ fb=0 ∧ fl=0 ∧ f≤8) ∨
    (f=9 ∧ a+1=k ∧ fb=0 ∧ fbNext=0 ∧ fl=1) ∨
    (f=9 ∧ a=k ∧ fb=1 ∧ fbNext=1 ∧ fl=1) ∨
    (f+k+1=a+10 ∧ fb=1 ∧ fl=1 ∧ 10≤f) := by
  by_cases hSmall : f ≤ 8
  · have hFLZero : fl=0 := by omega
    have hFBZero : fb=0 := by omega
    exact Or.inl ⟨by omega,hFBZero,hFLZero,hSmall⟩
  · by_cases hNine : f=9
    · have hFLOne : fl=1 := by omega
      have hCases : fb=0 ∨ fb=1 := by omega
      rcases hCases with hZero | hOne
      · exact Or.inr (Or.inl ⟨hNine,by omega,hZero,by omega,hFLOne⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hNine,by omega,hOne,by omega,hFLOne⟩))
    · have hLarge : 10 ≤ f := by omega
      have hFBOne : fb=1 := by omega
      have hFLOne : fl=1 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨by omega,hFBOne,hFLOne,hLarge⟩))

private theorem physical_fourteen_current
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hi : 14<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u 14=0) (hUBack : carry u (L-14)=1)
    (hTLow : carry (nextColumns u L) 14=1)
    (hTBack : carry (nextColumns u L) (L-14)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) 14=0)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-14)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q 14=9 ∨ Q 14=10 ∨ Q 14=11 ∨ Q 14=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let eta := carry u (L-15)
    let theta := carry T (L-15)
    let phi := carry R (L-15)
    (u 14=9 ∨ u 14=12 ∨ u 14=13 ∨ u 14=14) ∧ eta≤1 ∧ theta≤1 ∧ phi≤1 ∧
    ((u 14=9 ∧ T 14=9 ∧ R 14=9 ∧ Q 14=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
        carry u 15=0 ∧ carry T 15=1 ∧ carry R 15=0) ∨
     (u 14=12 ∧ T 14=4 ∧ R 14=9 ∧ Q 14=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=0) ∨
     (u 14=13 ∧ T 14=6 ∧ R 14=14 ∧ Q 14=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=1) ∨
     (u 14=13 ∧ T 14=7 ∧ R 14=15 ∧ Q 14=10+phi ∧ eta=1 ∧ theta=0 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=1) ∨
     (u 14=14 ∧ T 14=8 ∧ R 14=17 ∧ Q 14=14 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=1) ∨
     (u 14=14 ∧ T 14=9 ∧ R 14=9 ∧ Q 14=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
        carry u 15=1 ∧ carry T 15=1 ∧ carry R 15=0)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-15)
  let theta := carry T (L-15)
  let phi := carry R (L-15)
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTL : carry T 14=1 := hTLow
  have hTB : carry T (L-14)=0 := hTBack
  have hRL : carry R 14=0 := hRLow
  have hRB : carry R (L-14)=1 := hRBack
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 := carry_bounded u L hu.2.2.1 (L-15) (Nat.sub_le L 15)
  have hTheta : theta≤1 := carry_bounded T L hTAdm.2.2.1 (L-15) (Nat.sub_le L 15)
  have hPhi : phi≤1 := carry_bounded R L hRAdm.2.2.1 (L-15) (Nat.sub_le L 15)
  have hUB := back_equation u L 14 hu hi
  have hTBq := back_equation T L 14 hTAdm hi
  have hRBq := back_equation R L 14 hRAdm hi
  rw [hUBack] at hUB
  rw [hTB] at hTBq
  rw [hRB] at hRBq
  change 1=(u 14+eta)/10 at hUB
  change 0=(T 14+theta)/10 at hTBq
  change 1=(R 14+phi)/10 at hRBq
  have hUL : carry u 15=u 14/10 := by
    change (u 14+carry u 14)/10=u 14/10
    rw [hULow,Nat.add_zero]
  have hTLq : carry T 15=(T 14+1)/10 := by
    change (T 14+carry T 14)/10=(T 14+1)/10
    rw [hTL]
  have hRLq : carry R 15=R 14/10 := by
    change (R 14+carry R 14)/10=R 14/10
    rw [hRL,Nat.add_zero]
  have hind : L-1-14=L-15 := by omega
  have hUEq := next_column_no_overflow u L 14 hi hu.2.2.2.1 hU0
  rw [hind,hULow,hUBack] at hUEq
  change T 14+10*(carry u 15+1)=2*u 14+eta at hUEq
  have hTEq := next_column_no_overflow T L 14 hi hTAdm.2.2.2.1 hTNG
  rw [hind,hTL,hTB] at hTEq
  change R 14+10*carry T 15=2*T 14+1+theta at hTEq
  have hREq := next_column_no_overflow R L 14 hi hRAdm.2.2.2.1 hRNG
  rw [hind,hRL,hRB] at hREq
  change Q 14+10*(carry R 15+1)=2*R 14+phi at hREq
  have hScalar := fourteen_current_scalar (u 14) (T 14) (R 14) (Q 14)
    (carry u 15) (carry T 15) (carry R 15) eta theta phi
    hEta hTheta hPhi hUB hTBq hRBq hUL hTLq hRLq hUEq hTEq hREq hCover
  exact ⟨hScalar.1,hEta,hTheta,hPhi,hScalar.2⟩

private theorem physical_fourteen_incoming
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hF : 14<F) (hA : 14<A) (hE : 14<E)
    (hfg : carry f F=1) (hag : carry a A=1) (heg : carry e E=1)
    (hfa : nextColumns f F 14=a 14)
    (hae : nextColumns a A 14=e 14)
    (heu : nextColumns e E 14=u 14)
    (hPrevious :
    (e) 13=8 ∧ carry (e) (E-13)=0 ∧ carry (e) 14=0 ∧
    (a) 13=3 ∧ carry (a) (A-13)=0 ∧ carry (a) 14=0 ∧
    (((f) 13=2 ∧ carry (f) (F-13)=0 ∧ carry (f) 14=0) ∨
     ((f) 13=11 ∧ carry (f) (F-13)=1 ∧ carry (f) 14=1) ∨
     ((f) 13=13 ∧ carry (f) (F-13)=1 ∧ carry (f) 14=1))) :
    (a) 14≤13 ∧ 3≤(e) 14 ∧ (e) 14≤13 ∧
    ((u) 14=9 → (e) 14=10 ∧ carry (e) (E-14)=1 ∧ carry (e) 15=1 ∧
      (a) 14=7 ∧ carry (a) (A-14)=0 ∧ carry (a) 15=0) ∧
    ((u) 14=12 →
      ((e) 14=4 ∧ carry (e) (E-14)=0 ∧ carry (e) 15=0 ∧
        (((a) 14=1 ∧ carry (a) (A-14)=0 ∧ carry (a) 15=0) ∨ ((a) 14=10 ∧ carry (a) (A-14)=1 ∧ carry (a) 15=1))) ∨
      ((e) 14=13 ∧ carry (e) (E-14)=1 ∧ carry (e) 15=1 ∧ (a) 14=9 ∧
        carry (a) (A-14)=1 ∧ carry (a) (A-15)=1 ∧ carry (a) 15=0)) ∧
    ((u) 14=13 → (e) 14=5 ∧ carry (e) (E-14)=0 ∧ carry (e) 15=0 ∧
      (((a) 14=2 ∧ carry (a) (A-14)=0 ∧ carry (a) 15=0) ∨ ((a) 14=11 ∧ carry (a) (A-14)=1 ∧ carry (a) 15=1))) ∧
    ((u) 14=14 → (e) 14=6 ∧ carry (e) (E-14)=0 ∧ carry (e) 15=0 ∧
      (((a) 14=3 ∧ carry (a) (A-14)=0 ∧ carry (a) 15=0) ∨ ((a) 14=12 ∧ carry (a) (A-14)=1 ∧ carry (a) 15=1))) ∧
    ((f) 13=2 →
    (((f) 14+2=(a) 14 ∧ carry (f) (F-14)=0 ∧ carry (f) 15=0 ∧
        ((f) 14=9 → carry (f) (F-15)=0)) ∨
     ((f) 14=9 ∧ (a) 14=12 ∧ carry (f) (F-14)=1 ∧
        carry (f) (F-15)=1 ∧ carry (f) 15=0) ∨
     ((f) 14+3=(a) 14+10 ∧ carry (f) (F-14)=1 ∧
        carry (f) 15=1 ∧ 10≤(f) 14))) ∧
    ((f) 13=11 →
    (((f) 14+2=(a) 14 ∧ carry (f) (F-14)=0 ∧ carry (f) 15=0 ∧ (f) 14≤8) ∨
     ((f) 14=9 ∧ (a) 14+1=2 ∧ carry (f) (F-14)=0 ∧
        carry (f) (F-15)=0 ∧ carry (f) 15=1) ∨
     ((f) 14=9 ∧ (a) 14=2 ∧ carry (f) (F-14)=1 ∧
        carry (f) (F-15)=1 ∧ carry (f) 15=1) ∨
     ((f) 14+2+1=(a) 14+10 ∧ carry (f) (F-14)=1 ∧
        carry (f) 15=1 ∧ 10≤(f) 14))) ∧
    ((f) 13=13 →
    (((f) 14+4=(a) 14 ∧ carry (f) (F-14)=0 ∧ carry (f) 15=0 ∧ (f) 14≤8) ∨
     ((f) 14=9 ∧ (a) 14+1=4 ∧ carry (f) (F-14)=0 ∧
        carry (f) (F-15)=0 ∧ carry (f) 15=1) ∨
     ((f) 14=9 ∧ (a) 14=4 ∧ carry (f) (F-14)=1 ∧
        carry (f) (F-15)=1 ∧ carry (f) 15=1) ∨
     ((f) 14+4+1=(a) 14+10 ∧ carry (f) (F-14)=1 ∧
        carry (f) 15=1 ∧ 10≤(f) 14))) := by
  obtain ⟨he13,heb13,hel14,ha13,hab13,hal14,hFCase⟩ := hPrevious
  have hfOut := output_bounded f 14
  have haOut := output_bounded a 14
  have hfBound : f 14≤18 := hf.2.2.1 14 hF
  have hfBack14 := carry_bounded f F hf.2.2.1 (F-14) (Nat.sub_le F 14)
  have hfBack15 := carry_bounded f F hf.2.2.1 (F-15) (Nat.sub_le F 15)
  have haBack14 := carry_bounded a A ha.2.2.1 (A-14) (Nat.sub_le A 14)
  have haBack15 := carry_bounded a A ha.2.2.1 (A-15) (Nat.sub_le A 15)
  have heBack14 := carry_bounded e E he.2.2.1 (E-14) (Nat.sub_le E 14)
  have heBack15 := carry_bounded e E he.2.2.1 (E-15) (Nat.sub_le E 15)
  have hfGrowth := growth_identity f F 14 hf hfg (by decide) hF
  change nextColumns f F 14+10*carry f (F-13)=output f 14+f 13+carry f (F-14) at hfGrowth
  rw [hfa] at hfGrowth
  have haGrowth := growth_identity a A 14 ha hag (by decide) hA
  change nextColumns a A 14+10*carry a (A-13)=output a 14+a 13+carry a (A-14) at haGrowth
  rw [hae,ha13,hab13] at haGrowth
  have heGrowth := growth_identity e E 14 he heg (by decide) hE
  change nextColumns e E 14+10*carry e (E-13)=output e 14+e 13+carry e (E-14) at heGrowth
  rw [heu,he13,heb13] at heGrowth
  have haUpper : a 14≤13 := by
    rcases hFCase with hTwo | hEleven | hThirteen
    · rw [hTwo.1,hTwo.2.1] at hfGrowth
      omega
    · rw [hEleven.1,hEleven.2.1] at hfGrowth
      omega
    · rw [hThirteen.1,hThirteen.2.1] at hfGrowth
      omega
  have heLower : 3≤e 14 := by omega
  have heUpper : e 14≤13 := by omega
  have haReflection := back_equation a A 14 ha hA
  change carry a (A-14)=(a 14+carry a (A-15))/10 at haReflection
  have heReflection := back_equation e E 14 he hE
  change carry e (E-14)=(e 14+carry e (E-15))/10 at heReflection
  have haColumn := column_equation a 14
  change output a 14+10*carry a 15=a 14+carry a 14 at haColumn
  rw [hal14,Nat.add_zero] at haColumn
  have heColumn := column_equation e 14
  change output e 14+10*carry e 15=e 14+carry e 14 at heColumn
  rw [hel14,Nat.add_zero] at heColumn
  have hMiddle := middle_fourteen_profile (e 14) (a 14) (output a 14)
    (carry a 15) (carry a (A-14)) (carry a (A-15))
    haUpper haBack14 haBack15 haReflection haColumn (by omega)
  have hLast := last_fourteen_profile (u 14) (e 14) (output e 14)
    (carry e 15) (carry e (E-14)) (carry e (E-15))
    heLower heUpper heBack14 heBack15 heReflection heColumn (by omega)
  have hfReflection := back_equation f F 14 hf hF
  change carry f (F-14)=(f 14+carry f (F-15))/10 at hfReflection
  have hfColumn := column_equation f 14
  change output f 14+10*carry f 15=f 14+carry f 14 at hfColumn
  refine ⟨haUpper,heLower,heUpper,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hNine
    obtain ⟨hE,hEB,hEL⟩ := hLast.1 hNine
    exact ⟨hE,hEB,hEL,hMiddle.1 hE⟩
  · intro hTwelve
    rcases hLast.2.1 hTwelve with hFour | hThirteen
    · exact Or.inl ⟨hFour.1,hFour.2.1,hFour.2.2,hMiddle.2.1 hFour.1⟩
    · exact Or.inr ⟨hThirteen.1,hThirteen.2.1,hThirteen.2.2,hMiddle.2.2.1 hThirteen.1⟩
  · intro hThirteen
    obtain ⟨hE,hEB,hEL⟩ := hLast.2.2.1 hThirteen
    exact ⟨hE,hEB,hEL,hMiddle.2.2.2.1 hE⟩
  · intro hFourteen
    obtain ⟨hE,hEB,hEL⟩ := hLast.2.2.2 hFourteen
    exact ⟨hE,hEB,hEL,hMiddle.2.2.2.2 hE⟩
  · intro hF13
    have hState : carry f (F-13)=0 ∧ carry f 14=0 := by
      rcases hFCase with hTwo | hEleven | hThirteen
      · exact hTwo.2
      · omega
      · omega
    have hColumn := hfColumn
    rw [hState.2,Nat.add_zero] at hColumn
    have hGrowth := hfGrowth
    rw [hF13,hState.1] at hGrowth
    have hBalance : f 14+carry f (F-14)+2=a 14+10*carry f 15 := by omega
    exact first_fourteen_low_zero (f 14) (a 14) (output f 14) (carry f 15)
      (carry f (F-14)) (carry f (F-15)) hfBound (by omega)
      hfBack14 hfBack15 hfReflection hColumn hBalance
  · intro hF13
    have hState : carry f (F-13)=1 ∧ carry f 14=1 := by
      rcases hFCase with hTwo | hEleven | hThirteen
      · omega
      · exact hEleven.2
      · omega
    have hColumn := hfColumn
    rw [hState.2] at hColumn
    have hGrowth := hfGrowth
    rw [hF13,hState.1] at hGrowth
    have hBalance : f 14+carry f (F-14)+2=a 14+10*carry f 15 := by omega
    exact first_fourteen_low_one (f 14) (a 14) (output f 14) (carry f 15)
      (carry f (F-14)) (carry f (F-15)) 2 hfBound (by omega)
      hfBack14 hfBack15 hfReflection hColumn hBalance
  · intro hF13
    have hState : carry f (F-13)=1 ∧ carry f 14=1 := by
      rcases hFCase with hTwo | hEleven | hThirteen
      · omega
      · omega
      · exact hThirteen.2
    have hColumn := hfColumn
    rw [hState.2] at hColumn
    have hGrowth := hfGrowth
    rw [hF13,hState.1] at hGrowth
    have hBalance : f 14+carry f (F-14)+4=a 14+10*carry f 15 := by omega
    exact first_fourteen_low_one (f 14) (a 14) (output f 14) (carry f 15)
      (carry f (F-14)) (carry f (F-15)) 4 hfBound (by omega)
      hfBack14 hfBack15 hfReflection hColumn hBalance

private theorem canonical_fourteen_incoming
    (t : Nat) (f a e d : Nat → Nat) (F A E L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A)
    (he : Canonical (orbit 196 (t-1)) e E)
    (hd : Canonical (orbit 196 t) d L) (hL : 21≤L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hPrevious :
    (columnSum e E) 13=8 ∧ carry (columnSum e E) (E-13)=0 ∧ carry (columnSum e E) 14=0 ∧
    (columnSum a A) 13=3 ∧ carry (columnSum a A) (A-13)=0 ∧ carry (columnSum a A) 14=0 ∧
    (((columnSum f F) 13=2 ∧ carry (columnSum f F) (F-13)=0 ∧ carry (columnSum f F) 14=0) ∨
     ((columnSum f F) 13=11 ∧ carry (columnSum f F) (F-13)=1 ∧ carry (columnSum f F) 14=1) ∨
     ((columnSum f F) 13=13 ∧ carry (columnSum f F) (F-13)=1 ∧ carry (columnSum f F) 14=1))) :
    (columnSum a A) 14≤13 ∧ 3≤(columnSum e E) 14 ∧ (columnSum e E) 14≤13 ∧
    ((columnSum d L) 14=9 → (columnSum e E) 14=10 ∧ carry (columnSum e E) (E-14)=1 ∧ carry (columnSum e E) 15=1 ∧
      (columnSum a A) 14=7 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∧
    ((columnSum d L) 14=12 →
      ((columnSum e E) 14=4 ∧ carry (columnSum e E) (E-14)=0 ∧ carry (columnSum e E) 15=0 ∧
        (((columnSum a A) 14=1 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∨ ((columnSum a A) 14=10 ∧ carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) 15=1))) ∨
      ((columnSum e E) 14=13 ∧ carry (columnSum e E) (E-14)=1 ∧ carry (columnSum e E) 15=1 ∧ (columnSum a A) 14=9 ∧
        carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) (A-15)=1 ∧ carry (columnSum a A) 15=0)) ∧
    ((columnSum d L) 14=13 → (columnSum e E) 14=5 ∧ carry (columnSum e E) (E-14)=0 ∧ carry (columnSum e E) 15=0 ∧
      (((columnSum a A) 14=2 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∨ ((columnSum a A) 14=11 ∧ carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) 15=1))) ∧
    ((columnSum d L) 14=14 → (columnSum e E) 14=6 ∧ carry (columnSum e E) (E-14)=0 ∧ carry (columnSum e E) 15=0 ∧
      (((columnSum a A) 14=3 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∨ ((columnSum a A) 14=12 ∧ carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) 15=1))) ∧
    ((columnSum f F) 13=2 →
    (((columnSum f F) 14+2=(columnSum a A) 14 ∧ carry (columnSum f F) (F-14)=0 ∧ carry (columnSum f F) 15=0 ∧
        ((columnSum f F) 14=9 → carry (columnSum f F) (F-15)=0)) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14=12 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) (F-15)=1 ∧ carry (columnSum f F) 15=0) ∨
     ((columnSum f F) 14+3=(columnSum a A) 14+10 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) 15=1 ∧ 10≤(columnSum f F) 14))) ∧
    ((columnSum f F) 13=11 →
    (((columnSum f F) 14+2=(columnSum a A) 14 ∧ carry (columnSum f F) (F-14)=0 ∧ carry (columnSum f F) 15=0 ∧ (columnSum f F) 14≤8) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14+1=2 ∧ carry (columnSum f F) (F-14)=0 ∧
        carry (columnSum f F) (F-15)=0 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14=2 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) (F-15)=1 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14+2+1=(columnSum a A) 14+10 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) 15=1 ∧ 10≤(columnSum f F) 14))) ∧
    ((columnSum f F) 13=13 →
    (((columnSum f F) 14+4=(columnSum a A) 14 ∧ carry (columnSum f F) (F-14)=0 ∧ carry (columnSum f F) 15=0 ∧ (columnSum f F) 14≤8) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14+1=4 ∧ carry (columnSum f F) (F-14)=0 ∧
        carry (columnSum f F) (F-15)=0 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14=4 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) (F-15)=1 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14+4+1=(columnSum a A) 14+10 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) 15=1 ∧ 10≤(columnSum f F) 14))) := by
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
  have hFroom : 14<F := by omega
  have hAroom : 14<A := by omega
  have hEroom : 14<E := by omega
  exact physical_fourteen_incoming (columnSum f F) (columnSum a A)
    (columnSum e E) (columnSum d L) F A E hfAdm haAdm heAdm
    hFroom hAroom hEroom hfg hag heg
    (hfa 14 (by omega)) (hae 14 (by omega)) (heu 14 (by omega)) hPrevious

/- This is only a supplied fixed scalar assignment. It asserts no Admissible word, Canonical representation or actual196 orbit. -/
private theorem local_fourteen_exit_scalar_witness :
    ((0+0)/10 = 0) ∧
    ((0+0)/10 = 0) ∧
    ((0+0)%10 = 0) ∧
    (2+10*0 = 0+2+0) ∧
    ((2+0)/10 = 0) ∧
    ((2+0)/10 = 0) ∧
    ((2+0)%10 = 2) ∧
    (5+10*0 = 2+3+0) ∧
    ((5+0)/10 = 0) ∧
    ((5+0)/10 = 0) ∧
    ((5+0)%10 = 5) ∧
    (13+10*0 = 5+8+0) ∧
    ((13+0)/10 = 1) ∧
    ((13+1)/10 = 1) ∧
    ((13+0)%10 = 3) ∧
    (7+10*1 = 3+13+1) ∧
    ((7+1)/10 = 0) ∧
    ((7+0)/10 = 0) ∧
    ((7+1)%10 = 8) ∧
    (15+10*0 = 8+7+0) ∧
    ((15+0)/10 = 1) ∧
    ((15+0)/10 = 1) ∧
    ((15+0)%10 = 5) ∧
    (10+10*1 = 5+15+0) ∧
    ((10+0)/10 = 1) ∧
    ((10+0)/10 = 1) ∧
    ((10+0)%10 = 0) ∧
    (0+10*1 = 0+9+1) ∧
    ((0+1)/10 = 0) ∧
    ((0+0)/10 = 0) ∧
    ((0+1)%10 = 1) ∧
    (1+10*0 = 1+0+0) ∧
    ((1+1)/10 = 0) ∧
    ((1+0)/10 = 0) ∧
    ((1+1)%10 = 2) ∧
    (3+10*0 = 2+1+0) := by decide

theorem actual196_five_four_nine_incoming_fourteen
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
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=4 → Q 12=9 →
    let eta := carry u (L-15)
    let theta := carry T (L-15)
    let phi := carry R (L-15)
    (
    (u 14=9 ∨ u 14=12 ∨ u 14=13 ∨ u 14=14) ∧ eta≤1 ∧ theta≤1 ∧ phi≤1 ∧
    ((u 14=9 ∧ T 14=9 ∧ R 14=9 ∧ Q 14=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
        carry u 15=0 ∧ carry T 15=1 ∧ carry R 15=0) ∨
     (u 14=12 ∧ T 14=4 ∧ R 14=9 ∧ Q 14=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=0) ∨
     (u 14=13 ∧ T 14=6 ∧ R 14=14 ∧ Q 14=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=1) ∨
     (u 14=13 ∧ T 14=7 ∧ R 14=15 ∧ Q 14=10+phi ∧ eta=1 ∧ theta=0 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=1) ∨
     (u 14=14 ∧ T 14=8 ∧ R 14=17 ∧ Q 14=14 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=1) ∨
     (u 14=14 ∧ T 14=9 ∧ R 14=9 ∧ Q 14=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
        carry u 15=1 ∧ carry T 15=1 ∧ carry R 15=0))
    ) ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
    (columnSum a A) 14≤13 ∧ 3≤(columnSum e E) 14 ∧ (columnSum e E) 14≤13 ∧
    ((columnSum d L) 14=9 → (columnSum e E) 14=10 ∧ carry (columnSum e E) (E-14)=1 ∧ carry (columnSum e E) 15=1 ∧
      (columnSum a A) 14=7 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∧
    ((columnSum d L) 14=12 →
      ((columnSum e E) 14=4 ∧ carry (columnSum e E) (E-14)=0 ∧ carry (columnSum e E) 15=0 ∧
        (((columnSum a A) 14=1 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∨ ((columnSum a A) 14=10 ∧ carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) 15=1))) ∨
      ((columnSum e E) 14=13 ∧ carry (columnSum e E) (E-14)=1 ∧ carry (columnSum e E) 15=1 ∧ (columnSum a A) 14=9 ∧
        carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) (A-15)=1 ∧ carry (columnSum a A) 15=0)) ∧
    ((columnSum d L) 14=13 → (columnSum e E) 14=5 ∧ carry (columnSum e E) (E-14)=0 ∧ carry (columnSum e E) 15=0 ∧
      (((columnSum a A) 14=2 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∨ ((columnSum a A) 14=11 ∧ carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) 15=1))) ∧
    ((columnSum d L) 14=14 → (columnSum e E) 14=6 ∧ carry (columnSum e E) (E-14)=0 ∧ carry (columnSum e E) 15=0 ∧
      (((columnSum a A) 14=3 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∨ ((columnSum a A) 14=12 ∧ carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) 15=1))) ∧
    ((columnSum f F) 13=2 →
    (((columnSum f F) 14+2=(columnSum a A) 14 ∧ carry (columnSum f F) (F-14)=0 ∧ carry (columnSum f F) 15=0 ∧
        ((columnSum f F) 14=9 → carry (columnSum f F) (F-15)=0)) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14=12 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) (F-15)=1 ∧ carry (columnSum f F) 15=0) ∨
     ((columnSum f F) 14+3=(columnSum a A) 14+10 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) 15=1 ∧ 10≤(columnSum f F) 14))) ∧
    ((columnSum f F) 13=11 →
    (((columnSum f F) 14+2=(columnSum a A) 14 ∧ carry (columnSum f F) (F-14)=0 ∧ carry (columnSum f F) 15=0 ∧ (columnSum f F) 14≤8) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14+1=2 ∧ carry (columnSum f F) (F-14)=0 ∧
        carry (columnSum f F) (F-15)=0 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14=2 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) (F-15)=1 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14+2+1=(columnSum a A) 14+10 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) 15=1 ∧ 10≤(columnSum f F) 14))) ∧
    ((columnSum f F) 13=13 →
    (((columnSum f F) 14+4=(columnSum a A) 14 ∧ carry (columnSum f F) (F-14)=0 ∧ carry (columnSum f F) 15=0 ∧ (columnSum f F) 14≤8) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14+1=4 ∧ carry (columnSum f F) (F-14)=0 ∧
        carry (columnSum f F) (F-15)=0 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14=4 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) (F-15)=1 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14+4+1=(columnSum a A) 14+10 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) 15=1 ∧ 10≤(columnSum f F) 14)))
    )
    ) := by
  have hparent := ElevenSixFourteenIncomingFiveFourNineThirteen.actual196_five_four_nine_incoming_thirteen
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
  intro h16 hU10 hQ11 hQ12
  change Q 5=16 at h16
  change u 10=5 at hU10
  change Q 11=4 at hQ11
  change Q 12=9 at hQ12
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  change carry S (L+1) = 0 at hcS
  change carry Z (L+1) = 0 at hcZ
  let W := nextColumns Z (L+1)
  have hbase := hparent.1
  have hIncoming := hbase.1
  have hFour := hIncoming.1
  have hAttachment := hFour.1.1.1
  have hL21 : 21≤L := (hAttachment.2.1 (Or.inl h16)).1
  have hTail := hbase.2 h16 hU10 hQ11 hQ12
  obtain ⟨_hU13,_hT13,_hR13,hQ13,hUB14,hTB14,hRB14,hUL14,hTL14,hRL14⟩ := hTail.2.1
  obtain ⟨hQB13,_hQ13Cover,_hS13Cover,hNine13,_hTen13,_hEleven13,_hFourteen13⟩ := hTail.2.2.1
  obtain ⟨_hQB14,hQL14,_hS13,hSB14,_hZ13,hZB14,_hW13,hSL14,hZL14⟩ := hNine13 hQ13
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have wU : nextWidth u L=L := by simp [nextWidth,hcU]
  have wT : nextWidth T L=L := by simp [nextWidth,hcT]
  have wR : nextWidth R L=L := by simp [nextWidth,hcR]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hGeneric := (hAttachment.2.2 h16).1
  have hSmall : ∀ j, j<L+1 → W j≤9 := hGeneric.2.1
  have hMirror14 := Q1127161716MirroredNineTailStep.growth_two_nongrowths_mirrored_nine_tail_step
    Q L 14 hQAdm (by decide) (by omega) hcQ hcS hcZ
    hQ13 hQL14 hQB13 hSL14 hSB14 hZL14 hZB14 (hSmall 14 (by omega))
  have hCurrent := physical_fourteen_current u L hu (by omega) hcU hcT hcR
    hUL14 hUB14 hTL14 hTB14 hRL14 hRB14 hMirror14.2.1
  refine ⟨hCurrent,?_⟩
  intro f a e F A E hf ha he
  have hPrevious := hparent.2 h16 hU10 hQ11 hQ12 f a e F A E hf ha he
  exact canonical_fourteen_incoming t f a e d F A E L hf ha he hd hL21 hp hPrevious

#print axioms actual196_five_four_nine_incoming_fourteen

end P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourNineFourteen
