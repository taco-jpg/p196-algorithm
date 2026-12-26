import P196.Direct196Nongrowth.OneLowTwoBackOddDeparture

/-! The strict odd U4/U4 branch reaches an actual all-nine column before the SAME selected exit.
The selected<E caller is explicit. No permanent nine corridor or global entry is asserted. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def OddFourFourNineProgress (e u : Nat → Nat) (E L i selected : Nat) : Prop :=
  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  j<selected ∧ k<selected ∧ k<E ∧ selected-k<selected-i ∧
  u k≤11 ∧ u k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
  carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
  carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0 ∧
  e j=1+9*carry e (E-j) ∧ carry e k=carry e (E-j) ∧
  e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k)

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

theorem actual_low_zero_zero_zero_back_one_one_one
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hULow : carry u i = 0) (hUBack : carry u (L-i) = 1)
    (hTLow : carry (nextColumns u L) i = 0)
    (hTBack : carry (nextColumns u L) (L-i) = 1)
    (hRLow : carry (nextColumns (nextColumns u L) L) i = 0)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 1)
    (hUpper : u i ≤ 11) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=0 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hTNG : carry T L = 0 := hT0
  have hRNG : carry R L = 0 := hR0
  have hTL : carry T i = 0 := hTLow
  have hTB : carry T (L-i) = 1 := hTBack
  have hRL : carry R i = 0 := hRLow
  have hRB : carry R (L-i) = 1 := hRBack
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta ≤ 1 := carry_bounded u L hu.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta : theta ≤ 1 := carry_bounded T L hTAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi : phi ≤ 1 := carry_bounded R L hRAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  have hRBq := back_equation R L i hRAdm hi
  rw [hUBack] at hUB
  rw [hTB] at hTBq
  rw [hRB] at hRBq
  change 1 = (u i+eta)/10 at hUB
  change 1 = (T i+theta)/10 at hTBq
  change 1 = (R i+phi)/10 at hRBq
  have hind : L-1-i = L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T i = (u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i = (T i+carry T i)%10+(T i+theta)%10 at hRF
  change Q i = (R i+carry R i)%10+(R i+phi)%10 at hQF
  rw [hULow,Nat.add_zero] at hTF
  rw [hTL] at hRF
  rw [hRL] at hQF
  have hUNine : u i=9 := by
    by_cases hNine : u i=9
    · exact hNine
    · have hTen : 10≤u i := by omega
      have hUpper12 : u i+eta≤12 := by omega
      have hLeft : u i%10=u i-10 := by omega
      have hRight : (u i+eta)%10=u i+eta-10 := by omega
      have hTLe : T i≤3 := by
        rw [hLeft,hRight] at hTF
        omega
      omega
  have hEtaOne : eta=1 := by omega
  have hTNine : T i=9 := by
    rw [hUNine,hEtaOne] at hTF
    omega
  have hThetaOne : theta=1 := by omega
  have hRNine : R i=9 := by
    rw [hTNine,hThetaOne] at hRF
    omega
  have hPhiOne : phi=1 := by omega
  have hQNine : Q i=9 := by
    rw [hRNine,hPhiOne] at hQF
    omega
  have hUNext : carry u (i+1)=0 := by
    change (u i+carry u i)/10=0
    rw [hUNine,hULow]
  have hTNext : carry T (i+1)=0 := by
    change (T i+carry T i)/10=0
    rw [hTNine,hTL]
  have hRNext : carry R (i+1)=0 := by
    change (R i+carry R i)/10=0
    rw [hRNine,hRL]
  exact ⟨hUNine,hTNine,hRNine,hQNine,hEtaOne,hThetaOne,hPhiOne,hUNext,hTNext,hRNext⟩

theorem selected_odd_four_four_nine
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

    (hFour : u i=4) (hBefore : i<selected) (hSelectedRoom : selected<E)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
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
  have hSelectedL : selected<L := by omega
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
  have hKE : k<E := Nat.lt_of_le_of_lt hKLe hSelectedRoom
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

end P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
