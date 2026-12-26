import P196.Foundations.LychrelDigitSums

/-! Exact one-low/two-back scalar boundary used by the pending cc808
selected-corridor endpoint. Source preparation only until native validation. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackBoundary
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def BoundaryRows (x y z q eta theta phi : Nat) : Prop :=
  (x=4 ∧ y=9 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=6 ∧ y=14 ∧ z=9 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=8 ∧ y=17 ∧ z=14 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=8 ∧ y=17 ∧ z=15 ∧ q=10 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=8 ∧ y=17 ∧ z=15 ∧ q=11 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=8 ∧ y=18 ∧ z=17 ∧ q=14 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=9 ∧ y=9 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1)

theorem scalar_boundary_rows (x y z q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXBack : 0=(x+eta)/10)
    (hYBack : 1=(y+theta)/10)
    (hZBack : 1=(z+phi)/10)
    (hY : y=(x+1)%10+(x+eta)%10)
    (hZ : z=y%10+(y+theta)%10)
    (hQ : q=z%10+(z+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    BoundaryRows x y z q eta theta phi := by
  have hX9 : x≤9 := by omega
  by_cases hNine : x=9
  · have hE0 : eta=0 := by omega
    have hY9 : y=9 := by simpa only [hNine,hE0] using hY
    have hT1 : theta=1 := by omega
    have hZ9 : z=9 := by simpa only [hY9,hT1] using hZ
    have hP1 : phi=1 := by omega
    have hQ9 : q=9 := by simpa only [hZ9,hP1] using hQ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hNine,hY9,hZ9,hQ9,hE0,hT1,hP1⟩)))))
  · have hX8 : x≤8 := by omega
    have hXL : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    have hXR : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
    have hYLinear : y=2*x+1+eta := by rw [hXL,hXR] at hY; omega
    have hYRange : 9≤y ∧ y≤18 := by omega
    by_cases hYNine : y=9
    · have hX4 : x=4 := by omega
      have hE0 : eta=0 := by omega
      have hT1 : theta=1 := by omega
      have hZ9 : z=9 := by simpa only [hYNine,hT1] using hZ
      have hP1 : phi=1 := by omega
      have hQ9 : q=9 := by simpa only [hZ9,hP1] using hQ
      exact Or.inl ⟨hX4,hYNine,hZ9,hQ9,hE0,hT1,hP1⟩
    · have hY10 : 10≤y := by omega
      have hYL : y%10=y-10 := by omega
      have hYR : (y+theta)%10=y+theta-10 := by omega
      have hZLinear : z+20=2*y+theta := by rw [hYL,hYR] at hZ; omega
      have hZRange : 9≤z ∧ z≤17 := by omega
      by_cases hZNine : z=9
      · have hY14 : y=14 := by omega
        have hT1 : theta=1 := by omega
        have hX6 : x=6 := by omega
        have hE1 : eta=1 := by omega
        have hP1 : phi=1 := by omega
        have hQ9 : q=9 := by simpa only [hZNine,hP1] using hQ
        exact Or.inr (Or.inl ⟨hX6,hY14,hZNine,hQ9,hE1,hT1,hP1⟩)
      · have hZ10 : 10≤z := by omega
        have hZL : z%10=z-10 := by omega
        have hZR : (z+phi)%10=z+phi-10 := by omega
        have hQLinear : q+20=2*z+phi := by rw [hZL,hZR] at hQ; omega
        rcases hCover with hQ9 | hQ10 | hQ11 | hQ14
        · have hZ14 : z=14 := by omega
          have hP1 : phi=1 := by omega
          have hY17 : y=17 := by omega
          have hT0 : theta=0 := by omega
          have hX8' : x=8 := by omega
          have hE0 : eta=0 := by omega
          exact Or.inr (Or.inr (Or.inl ⟨hX8',hY17,hZ14,hQ9,hE0,hT0,hP1⟩))
        · have hZ15 : z=15 := by omega
          have hP0 : phi=0 := by omega
          have hY17 : y=17 := by omega
          have hT1 : theta=1 := by omega
          have hX8' : x=8 := by omega
          have hE0 : eta=0 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hX8',hY17,hZ15,hQ10,hE0,hT1,hP0⟩)))
        · have hZ15 : z=15 := by omega
          have hP1 : phi=1 := by omega
          have hY17 : y=17 := by omega
          have hT1 : theta=1 := by omega
          have hX8' : x=8 := by omega
          have hE0 : eta=0 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hX8',hY17,hZ15,hQ11,hE0,hT1,hP1⟩))))
        · have hZ17 : z=17 := by omega
          have hP0 : phi=0 := by omega
          have hY18 : y=18 := by omega
          have hT1 : theta=1 := by omega
          have hX8' : x=8 := by omega
          have hE1 : eta=1 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hX8',hY18,hZ17,hQ14,hE1,hT1,hP0⟩)))))

theorem strict_with_seven_lower (x y z q eta theta phi : Nat)
    (hRows : BoundaryRows x y z q eta theta phi)
    (hLower : 7≤x) (hQ : q=9) :
    (x=8 ∧ y=17 ∧ z=14 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
    (x=9 ∧ y=9 ∧ z=9 ∧ eta=0 ∧ theta=1 ∧ phi=1) := by
  rcases hRows with h | h | h | h | h | h | h
  · omega
  · omega
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  · omega
  · omega
  · omega
  · exact Or.inr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

theorem selected_boundary_rows (x y z q eta theta phi : Nat)
    (hRows : BoundaryRows x y z q eta theta phi)
    (hExit : q=10 ∨ q=11 ∨ q=14) :
    (x=8 ∧ y=17 ∧ z=15 ∧ q=10 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (x=8 ∧ y=17 ∧ z=15 ∧ q=11 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (x=8 ∧ y=18 ∧ z=17 ∧ q=14 ∧ eta=1 ∧ theta=1 ∧ phi=0) := by
  rcases hRows with h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · omega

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

theorem actual_boundary_rows
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    BoundaryRows (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) ∧
    carry u (i+1)=(u i+1)/10 ∧
    carry T (i+1)=T i/10 ∧ carry R (i+1)=R i/10 := by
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
  have hEta := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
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
  rw [hIndex,hUL] at hTF
  rw [hIndex,hTL,Nat.add_zero] at hRF
  rw [hIndex,hRL,Nat.add_zero] at hQF
  have hRows := scalar_boundary_rows (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCover
  refine ⟨hRows,?_,?_,?_⟩
  · change (u i+carry u i)/10=(u i+1)/10
    rw [hUL]
  · change (T i+carry T i)/10=T i/10
    rw [hTL,Nat.add_zero]
  · change (R i+carry R i)/10=R i/10
    rw [hRL,Nat.add_zero]

theorem matched_eight_predecessor_lower
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1))) :
    7≤u i := by
  have hG := growth_identity e E i he heg hi0 hi
  have hiL : i<L := by omega
  rw [heu i hiL,hPrevious] at hG
  have hB := carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le E (i-1))
  omega

theorem actual_matched_eight_strict
    (e u : Nat → Nat) (E L i : Nat)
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
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i=9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q i=9 ∧
    ((u i=8 ∧ T i=17 ∧ R i=14 ∧
      carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
      carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1) ∨
     (u i=9 ∧ T i=9 ∧ R i=9 ∧
      carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧
      carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hiL : i<L := by omega
  have hCover : Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14 := Or.inl hNine
  obtain ⟨hRows,hOutU,hOutT,hOutR⟩ := actual_boundary_rows u L i hu hiL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hLower := matched_eight_predecessor_lower e u E L i he hEL heg heu hi0 hi hPrevious
  have hStrict := strict_with_seven_lower (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    hRows hLower hNine
  refine ⟨hNine,?_⟩
  rcases hStrict with ⟨hX,hY,hZ,hE,hT,hP⟩ | ⟨hX,hY,hZ,hE,hT,hP⟩
  · have hOU : carry u (i+1)=0 := by simpa only [hX] using hOutU
    have hOT : carry T (i+1)=1 := calc
      carry T (i+1)=T i/10 := hOutT
      _=1 := by rw [hY]
    have hOR : carry R (i+1)=1 := calc
      carry R (i+1)=R i/10 := hOutR
      _=1 := by rw [hZ]
    exact Or.inl ⟨hX,hY,hZ,hE,hT,hP,hOU,hOT,hOR⟩
  · have hOU : carry u (i+1)=1 := by simpa only [hX] using hOutU
    have hOT : carry T (i+1)=0 := calc
      carry T (i+1)=T i/10 := hOutT
      _=0 := by rw [hY]
    have hOR : carry R (i+1)=0 := calc
      carry R (i+1)=R i/10 := hOutR
      _=0 := by rw [hZ]
    exact Or.inr ⟨hX,hY,hZ,hE,hT,hP,hOU,hOT,hOR⟩

end P196.Direct196Nongrowth.OneLowTwoBackBoundary
