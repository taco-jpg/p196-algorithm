import P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows

def MirroredOneLowRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=
  (x=11 ∧ t=4 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
  (x=12 ∧ t=6 ∧ r=14 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=13 ∧ t=7 ∧ r=15 ∧ q=10 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=13 ∧ t=7 ∧ r=15 ∧ q=11 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=13 ∧ t=8 ∧ r=17 ∧ q=14 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=1 ∧ rl=0)


private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem mirrored_upper_sixteen_values
    (x t r eta theta phi : Nat)
    (hx : x≤16) (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hxBack : 1=(x+eta)/10) (htBack : 0=(t+theta)/10)
    (hrBack : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10) :
    x=9 ∨ x=12 ∨ x=13 ∨ x=14 := by
  have hLower : 9≤x := by omega
  by_cases hNine : x=9
  · exact Or.inl hNine
  have hTen : 10≤x := by omega
  have hXDiv : x/10=1 := by omega
  have hEtaDiv : (x+eta)/10=1 := by omega
  have hXMod := Nat.mod_add_div x 10
  have hEtaMod := Nat.mod_add_div (x+eta) 10
  rw [hXDiv] at hXMod
  rw [hEtaDiv] at hEtaMod
  have hTUpper : t≤9 := by omega
  have hXUpper : x≤14 := by omega
  have hRLower : 9≤r := by omega
  have hModOne : (t+1)%10≤t+1 := Nat.mod_le (t+1) 10
  have hModInner : (t+theta)%10≤t+theta := Nat.mod_le (t+theta) 10
  have hNotSmall : 12≤x := by
    apply Classical.byContradiction
    intro hSmall
    have hTThree : t≤3 := by omega
    omega
  omega

private theorem scalar_mirrored_seven_rows
    (x t r q eta theta phi ul tl rl : Nat)
    (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hxBack : 1=(x+eta)/10) (htBack : 0=(t+theta)/10)
    (hrBack : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=r%10+(r+phi)%10)
    (hUL : ul=x/10) (hTL : tl=(t+1)/10) (hRL : rl=r/10)
    (hValues : x=9 ∨ x=12 ∨ x=13 ∨ x=14)
    (hAllowed : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    MirroredSeventeenRows x t r q eta theta phi ul tl rl := by
  have hQLower : 9≤q := by
    rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
  unfold MirroredSeventeenRows
  rcases hValues with hX | hX | hX | hX
  · have hEtaOne : eta=1 := by omega
    have hTNine : t=9 := by omega
    have hThetaZero : theta=0 := by omega
    have hRNine : r=9 := by omega
    have hPhiOne : phi=1 := by omega
    exact Or.inl ⟨hX,hTNine,hRNine,by omega,hEtaOne,hThetaZero,
      hPhiOne,by omega,by omega,by omega⟩
  · have hTBounds : 4≤t ∧ t≤5 := by omega
    have hRBounds : 9≤r ∧ r≤12 := by omega
    have hRNine : r=9 := by omega
    have hTFour : t=4 := by omega
    have hEtaZero : eta=0 := by omega
    have hThetaZero : theta=0 := by omega
    have hPhiOne : phi=1 := by omega
    exact Or.inr (Or.inl ⟨hX,hTFour,hRNine,by omega,hEtaZero,hThetaZero,
      hPhiOne,by omega,by omega,by omega⟩)
  · by_cases hEtaZero : eta=0
    · have hTSix : t=6 := by omega
      have hRBounds : 13≤r ∧ r≤14 := by omega
      have hRFourteen : r=14 := by omega
      have hThetaOne : theta=1 := by omega
      have hPhiOne : phi=1 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hX,hTSix,hRFourteen,by omega,
        hEtaZero,hThetaOne,hPhiOne,by omega,by omega,by omega⟩))
    · have hEtaOne : eta=1 := by omega
      have hTSeven : t=7 := by omega
      have hRValue : r=15+theta := by omega
      have hThetaZero : theta=0 := by
        rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
      have hRFifteen : r=15 := by omega
      have hPhiCases : phi=0 ∨ phi=1 := by omega
      rcases hPhiCases with hPhiZero | hPhiOne
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hX,hTSeven,hRFifteen,by omega,hEtaOne,hThetaZero,
            hPhiZero,by omega,by omega,by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hX,hTSeven,hRFifteen,by omega,hEtaOne,hThetaZero,
            hPhiOne,by omega,by omega,by omega⟩))))
  · by_cases hEtaZero : eta=0
    · have hTEight : t=8 := by omega
      have hRValue : r=17+theta := by omega
      have hThetaZero : theta=0 := by
        rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
      have hRSeventeen : r=17 := by omega
      have hPhiZero : phi=0 := by
        rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hX,hTEight,hRSeventeen,by omega,hEtaZero,hThetaZero,
          hPhiZero,by omega,by omega,by omega⟩)))))
    · have hEtaOne : eta=1 := by omega
      have hTNine : t=9 := by omega
      have hThetaZero : theta=0 := by omega
      have hRNine : r=9 := by omega
      have hPhiOne : phi=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hX,hTNine,hRNine,by omega,hEtaOne,hThetaZero,
          hPhiOne,by omega,by omega,by omega⟩)))))

private theorem one_low_bounds (x t eta theta : Nat)
    (hx : x≤18) (he : eta≤1)
    (hxBack : 1=(x+eta)/10) (htBack : 0=(t+theta)/10)
    (hT : t=(x+1)%10+(x+eta)%10) :
    9≤x ∧ x≤14 ∧ (x+1)/10=1 := by
  have hLower : 9≤x := by omega
  have hTUpper : t≤9 := by omega
  have hLowDiv : (x+1)/10=1 := by omega
  have hLowRemainder := Nat.mod_add_div (x+1) 10
  have hBackRemainder := Nat.mod_add_div (x+eta) 10
  rw [hLowDiv] at hLowRemainder
  rw [←hxBack] at hBackRemainder
  exact ⟨hLower,by omega,hLowDiv⟩

private theorem zero_inner_div (x : Nat)
    (_hUpper : x≤14) (hBack : 1=(x+0)/10) :
    10≤x ∧ x/10=1 := by
  omega

private theorem shadow_zero_values (x : Nat)
    (hLower : 10≤x) (hValues : x=9 ∨ x=12 ∨ x=13 ∨ x=14) :
    x=11 ∨ x=12 ∨ x=13 ∨ x=14 := by
  omega

private theorem shadow_one_values (x : Nat)
    (hLower : 9≤x)
    (hValues : x+1=9 ∨ x+1=12 ∨ x+1=13 ∨ x+1=14) :
    x=11 ∨ x=12 ∨ x=13 ∨ x=14 := by
  omega

private theorem shadow_zero_rows
    (x t r q theta phi ul tl rl : Nat)
    (hLower : 10≤x)
    (hRows : MirroredSeventeenRows x t r q 1 theta phi ul tl rl) :
    MirroredOneLowRows x t r q 0 theta phi ul tl rl := by
  unfold MirroredSeventeenRows at hRows
  unfold MirroredOneLowRows
  rcases hRows with h | h | h | h | h | h | h
  · have hActual : x=9 := h.1
    omega
  · have hImpossible : (1:Nat)=0 := h.2.2.2.2.1
    exact False.elim ((by decide : ¬((1:Nat)=0)) hImpossible)
  · have hImpossible : (1:Nat)=0 := h.2.2.2.2.1
    exact False.elim ((by decide : ¬((1:Nat)=0)) hImpossible)
  · rcases h with ⟨hX,hT,hR,hQ,_hEta,hTheta,hPhi,hUL,hTL,hRL⟩
    exact Or.inr (Or.inr (Or.inl ⟨hX,hT,hR,hQ,rfl,hTheta,hPhi,hUL,hTL,hRL⟩))
  · rcases h with ⟨hX,hT,hR,hQ,_hEta,hTheta,hPhi,hUL,hTL,hRL⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hX,hT,hR,hQ,rfl,hTheta,hPhi,hUL,hTL,hRL⟩)))
  · have hImpossible : (1:Nat)=0 := h.2.2.2.2.1
    exact False.elim ((by decide : ¬((1:Nat)=0)) hImpossible)
  · rcases h with ⟨hX,hT,hR,hQ,_hEta,hTheta,hPhi,hUL,hTL,hRL⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hX,hT,hR,hQ,rfl,hTheta,hPhi,hUL,hTL,hRL⟩)))))

private theorem shadow_one_rows
    (x t r q theta phi ul tl rl : Nat)
    (_hLower : 9≤x)
    (hRows : MirroredSeventeenRows (x+1) t r q 0 theta phi ul tl rl) :
    MirroredOneLowRows x t r q 1 theta phi ul tl rl := by
  unfold MirroredSeventeenRows at hRows
  unfold MirroredOneLowRows
  rcases hRows with h | h | h | h | h | h | h
  · have hImpossible : (0:Nat)=1 := h.2.2.2.2.1
    exact False.elim ((by decide : ¬((0:Nat)=1)) hImpossible)
  · rcases h with ⟨hX,hT,hR,hQ,_hEta,hTheta,hPhi,hUL,hTL,hRL⟩
    have hActual : x=11 := Nat.succ.inj hX
    exact Or.inl ⟨hActual,hT,hR,hQ,rfl,hTheta,hPhi,hUL,hTL,hRL⟩
  · rcases h with ⟨hX,hT,hR,hQ,_hEta,hTheta,hPhi,hUL,hTL,hRL⟩
    have hActual : x=12 := Nat.succ.inj hX
    exact Or.inr (Or.inl ⟨hActual,hT,hR,hQ,rfl,hTheta,hPhi,hUL,hTL,hRL⟩)
  · have hImpossible : (0:Nat)=1 := h.2.2.2.2.1
    exact False.elim ((by decide : ¬((0:Nat)=1)) hImpossible)
  · have hImpossible : (0:Nat)=1 := h.2.2.2.2.1
    exact False.elim ((by decide : ¬((0:Nat)=1)) hImpossible)
  · rcases h with ⟨hX,hT,hR,hQ,_hEta,hTheta,hPhi,hUL,hTL,hRL⟩
    have hActual : x=13 := Nat.succ.inj hX
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hActual,hT,hR,hQ,rfl,hTheta,hPhi,hUL,hTL,hRL⟩))))
  · have hImpossible : (0:Nat)=1 := h.2.2.2.2.1
    exact False.elim ((by decide : ¬((0:Nat)=1)) hImpossible)

private theorem scalar_one_low_shadow
    (x t r q eta theta phi ul tl rl : Nat)
    (hx : x≤18) (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hxBack : 1=(x+eta)/10) (htBack : 0=(t+theta)/10)
    (hrBack : 1=(r+phi)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=r%10+(r+phi)%10)
    (hUL : ul=(x+1)/10) (hTL : tl=(t+1)/10) (hRL : rl=r/10) :
    (x=11 ∨ x=12 ∨ x=13 ∨ x=14) ∧
    ((q=9 ∨ q=10 ∨ q=11 ∨ q=14) →
      MirroredOneLowRows x t r q eta theta phi ul tl rl) := by
  have hBounds := one_low_bounds x t eta theta hx he hxBack htBack hT
  have hCases : eta=0 ∨ eta=1 := by omega
  rcases hCases with rfl | rfl
  · have hZero := zero_inner_div x hBounds.2.1 hxBack
    have hTActual : t=(x+1)%10+x%10 := by
      simpa only [Nat.add_zero] using hT
    have hTShadow : t=x%10+(x+1)%10 :=
      hTActual.trans (Nat.add_comm _ _)
    have hBackShadow : 1=(x+1)/10 := hBounds.2.2.symm
    have hUpper : x≤16 := Nat.le_trans hBounds.2.1 (by decide)
    have hValues := mirrored_upper_sixteen_values x t r 1 theta phi
      hUpper (by decide) ht hp hBackShadow htBack hrBack hTShadow hR
    refine ⟨shadow_zero_values x hZero.1 hValues,?_⟩
    intro hAllowed
    have hULShadow : ul=x/10 :=
      hUL.trans (hBounds.2.2.trans hZero.2.symm)
    have hRows := scalar_mirrored_seven_rows x t r q 1 theta phi ul tl rl
      (by decide) ht hp hBackShadow htBack hrBack hTShadow hR hQ
      hULShadow hTL hRL hValues hAllowed
    exact shadow_zero_rows x t r q theta phi ul tl rl hZero.1 hRows
  · have hUpper : x+1≤16 := by
      have h := hBounds.2.1
      omega
    have hBackShadow : 1=(x+1+0)/10 := by
      simpa only [Nat.add_zero] using hxBack
    have hTShadow : t=(x+1)%10+(x+1+0)%10 := by
      simpa only [Nat.add_zero] using hT
    have hULShadow : ul=(x+1)/10 := hUL
    have hValues := mirrored_upper_sixteen_values (x+1) t r 0 theta phi
      hUpper (by decide) ht hp hBackShadow htBack hrBack hTShadow hR
    refine ⟨shadow_one_values x hBounds.1 hValues,?_⟩
    intro hAllowed
    have hRows := scalar_mirrored_seven_rows (x+1) t r q 0 theta phi ul tl rl
      (by decide) ht hp hBackShadow htBack hrBack hTShadow hR hQ
      hULShadow hTL hRL hValues hAllowed
    exact shadow_one_rows x t r q theta phi ul tl rl hBounds.1 hRows

theorem actual_reflected_mirrored_one_low_rows
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hk : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=1) (hUB : carry u (L-k)=1)
    (hTL : carry (nextColumns u L) k=1)
    (hTB : carry (nextColumns u L) (L-k)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (u k=11 ∨ u k=12 ∨ u k=13 ∨ u k=14) ∧
    ((Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14) →
      MirroredOneLowRows (u k) (T k) (R k) (Q k)
        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))
        (carry u (k+1)) (carry T (k+1)) (carry R (k+1))) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(k+1))
  let theta := carry T (L-(k+1))
  let phi := carry R (L-(k+1))
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTLow : carry T k=1 := hTL
  have hTBack : carry T (L-k)=0 := hTB
  have hRLow : carry R k=0 := hRL
  have hRBack : carry R (L-k)=1 := hRB
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 :=
    carry_bounded u L hu.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hTheta : theta≤1 :=
    carry_bounded T L hTAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hPhi : phi≤1 :=
    carry_bounded R L hRAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hUBEq := back_equation u L k hu hk
  have hTBEq := back_equation T L k hTAdm hk
  have hRBEq := back_equation R L k hRAdm hk
  rw [hUB] at hUBEq
  rw [hTBack] at hTBEq
  rw [hRBack] at hRBEq
  change 1=(u k+eta)/10 at hUBEq
  change 0=(T k+theta)/10 at hTBEq
  change 1=(R k+phi)/10 at hRBEq
  have hind : L-1-k=L-(k+1) := by omega
  have hTF := folded_emission_no_overflow u L k hk hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L k hk hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L k hk hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T k=(u k+carry u k)%10+(u k+eta)%10 at hTF
  change R k=(T k+carry T k)%10+(T k+theta)%10 at hRF
  change Q k=(R k+carry R k)%10+(R k+phi)%10 at hQF
  rw [hUL] at hTF
  rw [hTLow] at hRF
  rw [hRLow,Nat.add_zero] at hQF
  have hUNext : carry u (k+1)=(u k+1)/10 := by
    change (u k+carry u k)/10=(u k+1)/10
    rw [hUL]
  have hTNext : carry T (k+1)=(T k+1)/10 := by
    change (T k+carry T k)/10=(T k+1)/10
    rw [hTLow]
  have hRNext : carry R (k+1)=R k/10 := by
    change (R k+carry R k)/10=R k/10
    rw [hRLow,Nat.add_zero]
  exact scalar_one_low_shadow (u k) (T k) (R k) (Q k) eta theta phi
    (carry u (k+1)) (carry T (k+1)) (carry R (k+1))
    (hu.2.2.1 k hk) hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF
    hUNext hTNext hRNext

end P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows.actual_reflected_mirrored_one_low_rows
