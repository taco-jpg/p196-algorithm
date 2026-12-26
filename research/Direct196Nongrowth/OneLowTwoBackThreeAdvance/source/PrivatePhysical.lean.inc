private theorem actual_zero_back_small
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i≤1 ∧
    ((carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0) →
      u i=1 ∧ T i=2 ∧ R i=5 ∧ Q i=10) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hWU : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hWT : nextWidth T L=L := by
    unfold nextWidth
    exact if_pos (show carry T L=0 from hTNG)
  have hTAdm : Admissible L T := by
    simpa only [hWU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [hWT] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  have hUBEq := back_equation u L i hu hi
  have hTBEq := back_equation T L i hTAdm hi
  have hRBEq := back_equation R L i hRAdm hi
  rw [hUB] at hUBEq
  rw [hTB] at hTBEq
  rw [hRB] at hRBEq
  have hIndex : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hIndex,hUL,Nat.add_zero] at hTF
  rw [hIndex,hTL] at hRF
  rw [hIndex,hRL,Nat.add_zero] at hQF
  have hSmall := zero_back_small (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCover
  refine ⟨hSmall,?_⟩
  intro hZeros
  rcases hZeros with ⟨hEta0,hTheta0,hPhi0⟩
  rw [hEta0,Nat.add_zero] at hTF
  rw [hTheta0,Nat.add_zero] at hRF
  rw [hPhi0,Nat.add_zero] at hQF
  exact zero_inner_boundary (u i) (T i) (R i) (Q i) hSmall hTF hRF hQF hCover

private theorem six_tail_boundary
    (e u : Nat → Nat) (E L j selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ k, k<L → nextColumns e E k=u k)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hE : e j=3+9*carry e (E-j))
    (hUL : carry u (j+1)=0) (hUB : carry u (L-(j+1))=0)
    (hTL : carry (nextColumns u L) (j+1)=1)
    (hTB : carry (nextColumns u L) (L-(j+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (j+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(j+1))=0)
    (hNextLe : j+1≤selected) (hSelectedL : selected<L)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (j+1)=9 ∨ Q (j+1)=10 ∨ Q (j+1)=11 ∨ Q (j+1)=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    j+1=selected ∧ selected=E ∧
    u (j+1)=1 ∧ T (j+1)=2 ∧ R (j+1)=5 ∧ Q (j+1)=10 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hNextL : j+1<L := Nat.lt_of_le_of_lt hNextLe hSelectedL
  have hSmall := actual_zero_back_small u L (j+1) hu hNextL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hEnd : j+1=E := by
    by_cases hInterior : j+1<E
    · have hGrowth := growth_identity e E (j+1) he heg (Nat.zero_lt_succ j) hInterior
      have hPred : (j+1)-1=j := by omega
      rw [heu (j+1) hNextL,hPred,hE] at hGrowth
      have hAlpha := carry_bounded e E he.2.2.1 (E-j) (Nat.sub_le _ _)
      have hLower := growth_three_lower (u (j+1)) (output e (j+1))
        (carry e (E-j)) (carry e (E-(j+1))) hAlpha hGrowth
      exact False.elim (two_not_one (u (j+1)) hLower hSmall.1)
    · omega
  have hSelectedEnd : selected=E := by omega
  have hZeroIndex : L-((j+1)+1)=0 := by omega
  have hZeros : carry u (L-((j+1)+1))=0 ∧
      carry T (L-((j+1)+1))=0 ∧ carry R (L-((j+1)+1))=0 := by
    rw [hZeroIndex]
    exact ⟨rfl,rfl,rfl⟩
  exact ⟨hEnd.trans hSelectedEnd.symm,hSelectedEnd,hSmall.2 hZeros⟩

private theorem six_end_excluded_by_second
    (u : Nat → Nat) (E L j : Nat) (hu : Admissible L u)
    (hEL : L=E+1) (hEnd : j+1=E)
    (hSix : u j=6) (hSecond : u 1=7) : False := by
  have hjL : j<L := by omega
  have hIndex : L-1-j=1 := by omega
  have hMirror := hu.2.2.2.1 j hjL
  rw [hIndex,hSecond] at hMirror
  exact (by decide : (6 : Nat)≠7) (hSix.symm.trans hMirror)
