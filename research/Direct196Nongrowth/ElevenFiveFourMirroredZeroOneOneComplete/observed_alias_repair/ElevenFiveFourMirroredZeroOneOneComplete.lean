import P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen
import P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTwelve
import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete

def ZeroOneOneNineRow (u : Nat → Nat) (L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1)

def ZeroOneOneElevenRows (u : Nat → Nat) (L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u i=11 ∧ T i=2 ∧ R i=5 ∧ Q i=11 ∧ carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
  (u i=11 ∧ T i=2 ∧ R i=6 ∧ Q i=14 ∧ carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0)

def CompleteZeroOneOneNine (e u : Nat → Nat) (E L i : Nat) : Prop :=
  ZeroOneOneNineRow u L i ∧ i+1<E ∧ i+2<E ∧
  e i=1+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) ∧
  ((e i=1 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0) ∨
    (e i=10 ∧ carry e (E-i)=1 ∧ carry e (i+1)=1))

def CompleteZeroOneOneEleven (e u : Nat → Nat) (E L i : Nat) : Prop :=
  ZeroOneOneElevenRows u L i ∧
  e i=3+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) ∧
  ((e i=3 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0) ∨
    (e i=12 ∧ carry e (E-i)=1 ∧ carry e (i+1)=1))

def CompleteZeroOneOneBoundary (e u : Nat → Nat) (E L i : Nat) : Prop :=
  i+1<E ∧ u i≠10 ∧ u i≠12 ∧
  (CompleteZeroOneOneNine e u E L i ∨
    CompleteZeroOneOneEleven e u E L i ∨
    (u i=14 ∧ EightSeventeenFourteenFollowingProfile e u E L i))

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

private theorem matched_frame_balance
    (x value base c alpha beta digit low : Nat)
    (hValue : value=base+c)
    (hGrowth : value+10*alpha=digit+(base+9*alpha)+beta)
    (hColumn : digit+10*low=x+alpha) :
    x+beta=c+10*low := by
  omega

private theorem matched_e_step
    (e : Nat → Nat) (E i base c : Nat)
    (he : Admissible E e) (hi0 : 0<i) (hi : i<E)
    (heg : carry e E=1) (hc0 : 1≤c) (hc8 : c≤8)
    (hPrevious : e (i-1)=base+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hNext : nextColumns e E i=base+c) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  have hAlpha : carry e (E-(i-1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta : carry e (E-(i+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [hNext,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance := matched_frame_balance (e i) (base+c) base c
    (carry e (E-(i-1))) (carry e (E-i)) (output e i) (carry e (i+1))
    rfl hGrowth hColumn
  have hBack := back_equation e E i he hi
  have hLowEquation : carry e (i+1)=(e i+carry e (E-(i-1)))/10 := by
    change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10
    rw [hLow]
  exact incoming_a_base (e i) (carry e (E-(i-1)))
    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) c
    (he.2.2.1 i hi) hAlpha hDelta hc0 hc8 hBack hLowEquation hBalance

private theorem matched_aliases (x back low base : Nat)
    (hBack : back≤1) (hValue : x=base+9*back) (hLow : low=back) :
    (x=base ∧ back=0 ∧ low=0) ∨
    (x=base+9 ∧ back=1 ∧ low=1) := by
  by_cases hZero : back=0
  · exact Or.inl ⟨by omega,hZero,by omega⟩
  · have hOne : back=1 := by omega
    exact Or.inr ⟨by omega,hOne,by omega⟩

private theorem actual_two_equations
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0) :
    let T := nextColumns u L
    let R := nextColumns T L
    let eta := carry u (L-(i+1))
    let theta := carry T (L-(i+1))
    let phi := carry R (L-(i+1))
    eta≤1 ∧ theta≤1 ∧
    carry u (L-i)=(u i+eta)/10 ∧
    carry T (L-i)=(T i+theta)/10 ∧
    carry R (L-i)=(R i+phi)/10 ∧
    T i=(u i+carry u i)%10+(u i+eta)%10 ∧
    R i=(T i+carry T i)%10+(T i+theta)%10 := by
  let T := nextColumns u L
  let R := nextColumns T L
  have hTNG : carry T L=0 := hT0
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTB := back_equation T L i hTAdm hi
  have hRB := back_equation R L i hRAdm hi
  have hIndex : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  rw [hIndex] at hTF hRF
  exact ⟨hEta,hTheta,hUB,hTB,hRB,hTF,hRF⟩

private theorem next_room_from_t_zero
    (T : Nat → Nat) (E L j : Nat)
    (hEL : L=E+1) (hj : j<E)
    (hTB : carry T (L-j)=0) (hTTwo : carry T 2=1) :
    j+1<E := by
  by_cases hRoom : j+1<E
  · exact hRoom
  · have hBoundary : L-j=2 := by omega
    rw [hBoundary,hTTwo] at hTB
    exact False.elim ((by decide : (1 : Nat)≠0) hTB)

private theorem selected_after_nine
    (q : Nat → Nat) (i selected : Nat)
    (hOrder : i≤selected) (hNine : q i=9)
    (hExit : q selected=10 ∨ q selected=11 ∨ q selected=14) :
    i<selected := by
  by_cases hEqual : i=selected
  · rw [hEqual] at hNine
    rcases hExit with h | h | h <;> omega
  · omega

private theorem zero_cut_upper (v b : Nat)
    (hCut : 0=(v+b)/10) : v≤9 := by
  omega

private theorem zero_one_one_range_values
    (x t r eta theta phi : Nat)
    (hX : x≤18) (hEta : eta≤1) (hTheta : theta≤1)
    (hUB : 1=(x+eta)/10) (hTB : 0=(t+theta)/10) (hRB : 0=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10) :
    x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=14 := by
  have hLower : 9≤x := by omega
  have hTUpper : t≤9 := zero_cut_upper t theta hTB
  have hRUpper : r≤9 := zero_cut_upper r phi hRB
  have hUpper : x≤14 := by
    by_cases hGood : x≤14
    · exact hGood
    · have hFifteen : 15≤x := by omega
      have hDiv : x/10=1 := by omega
      have hBackDiv : (x+eta)/10=1 := hUB.symm
      have hMod := Nat.mod_add_div x 10
      have hBackMod := Nat.mod_add_div (x+eta) 10
      rw [hDiv] at hMod
      rw [hBackDiv] at hBackMod
      have hBalance : t+20=2*x+eta := by omega
      omega
  have hNotThirteen : x≠13 := by
    intro hThirteen
    have hDiv : (13+eta)/10=1 := by omega
    have hMod := Nat.mod_add_div (13+eta) 10
    rw [hDiv] at hMod
    rw [hThirteen] at hT
    change t=3+(13+eta)%10 at hT
    have hTValue : t=6+eta := by omega
    have hLowMod : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    have hBackMod : (t+theta)%10=t+theta := Nat.mod_eq_of_lt (by omega)
    rw [hLowMod,hBackMod] at hR
    omega
  omega

private theorem existing_nine_fields
    (u : Nat → Nat) (L i : Nat)
    (hRows : ElevenFiveFourMirroredZeroOneOneNoTen.HistoricalZeroOneOneRows u L i)
    (hNine : u i=9) :
    ZeroOneOneNineRow u L i := by
  rcases hRows with h | h | h | h | h
  · exact h
  · omega
  · omega
  · omega
  · omega

private theorem existing_eleven_fields
    (u : Nat → Nat) (L i : Nat)
    (hRows : ElevenFiveFourMirroredZeroOneOneNoTen.HistoricalZeroOneOneRows u L i)
    (hEleven : u i=11) :
    ZeroOneOneElevenRows u L i := by
  rcases hRows with h | h | h | h | h
  · omega
  · omega
  · omega
  · exact Or.inl h
  · exact Or.inr h

private theorem complete_u_q_cases
    (e u : Nat → Nat) (E L i : Nat)
    (hProfile : CompleteZeroOneOneBoundary e u E L i) :
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    (u i=9 ∧ Q i=9) ∨
    (u i=11 ∧ (Q i=11 ∨ Q i=14)) ∨
    (u i=14 ∧ Q i=9) := by
  rcases hProfile.2.2.2 with hNine | hEleven | hFourteen
  · exact Or.inl ⟨hNine.1.1,hNine.1.2.2.2.1⟩
  · rcases hEleven.1 with h | h
    · exact Or.inr (Or.inl ⟨h.1,Or.inl h.2.2.2.1⟩)
    · exact Or.inr (Or.inl ⟨h.1,Or.inr h.2.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨hFourteen.1,hFourteen.2.1.2.2.2.2.2.1⟩)

theorem actual_zero_one_one_back_one_zero_zero_range
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0) :
    u i=9 ∨ u i=10 ∨ u i=11 ∨ u i=12 ∨ u i=14 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  obtain ⟨hEta,hTheta,hUBEq,hTBEq,hRBEq,hTF,hRF⟩ :=
    actual_two_equations u L i hu hi hU0 hT0
  change carry u (L-i)=(u i+eta)/10 at hUBEq
  change carry T (L-i)=(T i+theta)/10 at hTBEq
  change carry R (L-i)=(R i+phi)/10 at hRBEq
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF
  have hTLow : carry T i=1 := hTL
  have hTBack : carry T (L-i)=0 := hTB
  have hRBack : carry R (L-i)=0 := hRB
  rw [hUB] at hUBEq
  rw [hTBack] at hTBEq
  rw [hRBack] at hRBEq
  rw [hUL,Nat.add_zero] at hTF
  rw [hTLow] at hRF
  exact zero_one_one_range_values (u i) (T i) (R i)
    eta theta phi (hu.2.2.1 i hi) hEta hTheta hUBEq hTBEq hRBEq hTF hRF

theorem physical_eight_seventeen_zero_one_one_complete
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    CompleteZeroOneOneBoundary e u E L i := by
  let T := nextColumns u L
  have hiL : i<L := by omega
  have hNoTen :=
    ElevenFiveFourMirroredZeroOneOneNoTen.physical_eight_seventeen_zero_one_one_not_ten
      e u E L i he hu hEL heg heu hi0 hiE hPrevious hELow
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hTTwo hCover
  have hNoTwelve :=
    ElevenFiveFourMirroredZeroOneOneNoTwelve.physical_eight_seventeen_zero_one_one_not_twelve
      e u E L i he hu hEL heg heu hi0 hiE hPrevious hELow
      hU0 hT0 hUL hUB hTL hTB hRB hTTwo
  have hRange := actual_zero_one_one_back_one_zero_zero_range
    u L i hu hiL hU0 hT0 hUL hUB hTL hTB hRB
  have hCases : u i=9 ∨ u i=11 ∨ u i=14 := by
    rcases hRange with h | h | h | h | h
    · exact Or.inl h
    · exact False.elim (hNoTen h)
    · exact Or.inr (Or.inl h)
    · exact False.elim (hNoTwelve h)
    · exact Or.inr (Or.inr h)
  have hRoom : i+1<E :=
    ElevenFiveFourMirroredPairedFirstExit.mirrored_pair_frontier_room
      u E L i hu hEL hiL hU0 hUL hUB hTB hTTwo
  have hBeta : carry e (E-i)≤1 :=
    carry_bounded e E he.2.2.1 (E-i) (Nat.sub_le _ _)
  refine ⟨hRoom,hNoTen,hNoTwelve,?_⟩
  rcases hCases with hNine | hEleven | hFourteen
  · have hRows :=
      ElevenFiveFourMirroredThirteenFollowing.physical_low_zero_one_one_back_one_zero_zero
        u L i hu hiL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
        (by omega) (by omega) hCover
    have hFields := existing_nine_fields u L i hRows hNine
    have hOutput : nextColumns e E i=8+1 := by
      rw [heu i hiL,hNine]
    have hE := matched_e_step e E i 8 1 he hi0 hiE heg
      (by decide) (by decide) hPrevious hELow hOutput
    have hAliases := matched_aliases (e i) (carry e (E-i)) (carry e (i+1))
      1 hBeta hE.1 hE.2
    have hNextTBack : carry T (L-(i+1))=0 := hFields.2.2.2.2.2.1
    have hKIndex : (i+1)+1=i+2 := by omega
    have hRoomTwo : i+2<E := by
      have hNextRoom := next_room_from_t_zero T E L (i+1) hEL hRoom hNextTBack hTTwo
      simpa only [hKIndex] using hNextRoom
    exact Or.inl ⟨hFields,hRoom,hRoomTwo,hE.1,hE.2,hAliases⟩
  · have hRows :=
      ElevenFiveFourMirroredThirteenFollowing.physical_low_zero_one_one_back_one_zero_zero
        u L i hu hiL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
        (by omega) (by omega) hCover
    have hFields := existing_eleven_fields u L i hRows hEleven
    have hOutput : nextColumns e E i=8+3 := by
      rw [heu i hiL,hEleven]
    have hE := matched_e_step e E i 8 3 he hi0 hiE heg
      (by decide) (by decide) hPrevious hELow hOutput
    have hAliases := matched_aliases (e i) (carry e (E-i)) (carry e (i+1))
      3 hBeta hE.1 hE.2
    exact Or.inr (Or.inl ⟨hFields,hE.1,hE.2,hAliases⟩)
  · have hFull :=
      ElevenFiveFourMirroredOneOneOneFourteen.physical_eight_seventeen_fourteen_following
        e u E L i he hu hEL heg heu hi0 hiE hPrevious hELow
        hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hFourteen hTTwo
    exact Or.inr (Or.inr ⟨hFourteen,hFull⟩)

theorem physical_eight_seventeen_zero_one_one_selected
    (e u : Nat → Nat) (E L i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hOrder : i≤selected) (hSelectedRoom : selected<L)
    (hSelected : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    CompleteZeroOneOneBoundary e u E L i ∧
    selected<L ∧ (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧
    (∀ j, i≤j → j<selected → Q j=9) ∧
    ((i<selected ∧ (u i=9 ∨ u i=14)) ∨
      (i=selected ∧ u i=11 ∧ (Q i=11 ∨ Q i=14))) := by
  let Q := nextColumns (nextColumns (nextColumns u L) L) L
  have hSelectedAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hSelected
  have hPrefixAt : ∀ j, i≤j → j<selected → Q j=9 := hPrefix
  have hCover : Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14 := by
    by_cases hEqual : i=selected
    · exact Or.inr (by simpa only [hEqual] using hSelectedAt)
    · exact Or.inl (hPrefixAt i (Nat.le_refl i) (by omega))
  have hProfile := physical_eight_seventeen_zero_one_one_complete
    e u E L i he hu hEL heg heu hi0 hiE hPrevious hELow
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hTTwo hCover
  have hCases := complete_u_q_cases e u E L i hProfile
  have hPosition :
      (i<selected ∧ (u i=9 ∨ u i=14)) ∨
      (i=selected ∧ u i=11 ∧ (Q i=11 ∨ Q i=14)) := by
    rcases hCases with hNine | hEleven | hFourteen
    · have hLess := selected_after_nine Q i selected hOrder hNine.2 hSelectedAt
      exact Or.inl ⟨hLess,Or.inl hNine.1⟩
    · have hEqual : i=selected := by
        by_cases hAt : i=selected
        · exact hAt
        · have hLess : i<selected := by omega
          have hNine : Q i=9 := hPrefixAt i (Nat.le_refl i) hLess
          have hExit : Q i=11 ∨ Q i=14 := hEleven.2
          rcases hExit with h | h <;> omega
      exact Or.inr ⟨hEqual,hEleven.1,hEleven.2⟩
    · have hLess := selected_after_nine Q i selected hOrder hFourteen.2 hSelectedAt
      exact Or.inl ⟨hLess,Or.inr hFourteen.1⟩
  exact ⟨hProfile,hSelectedRoom,hSelectedAt,hPrefixAt,hPosition⟩

#print axioms actual_zero_one_one_back_one_zero_zero_range
#print axioms physical_eight_seventeen_zero_one_one_complete
#print axioms physical_eight_seventeen_zero_one_one_selected

end P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete
