import P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing
import P196.Direct196Nongrowth.OneLowTwoBackNineCorridor

/-! Reuse the saved strict-U11 core with only the selected projections actually used.
The original32 parent and every equality/collision alternative remain explicit.
The controlled branch returns the existing Root Frame at a shorter selected rank. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackSevenElevenReturn
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
open P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
open P196.Direct196Nongrowth.OneLowTwoBackThreeFourNine
open P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance
open P196.Direct196Nongrowth.OneLowTwoBackSevenFourReturn
open P196.Direct196Nongrowth.OneLowTwoBackSevenNineTenReturn
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen
open P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows
open P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore
open P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing
open P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def ElevenOneLowEntry
    (e u : Nat → Nat) (E L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  e (j-1)=5+9*carry e (E-(j-1)) ∧
  carry e j=carry e (E-(j-1)) ∧
  carry u j=1 ∧ carry u (L-j)=1 ∧
  carry T j=0 ∧ carry T (L-j)=0 ∧
  carry R j=0 ∧ carry R (L-j)=1

def ElevenOneLowStrictPoint
    (e u : Nat → Nat) (E L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u j=11 ∧ T j=4 ∧ R j=9 ∧ Q j=9 ∧
  carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧
  carry R (L-(j+1))=1 ∧
  carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0 ∧
  e j=6+9*carry e (E-j) ∧ carry e (j+1)=carry e (E-j) ∧
  ((e j=6 ∧ carry e (E-j)=0 ∧ carry e (j+1)=0) ∨
    (e j=15 ∧ carry e (E-j)=1 ∧ carry e (j+1)=1))

def OneLowThreeBackFollowingRows
    (e u : Nat → Nat) (E L k : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  R k=9 ∧ Q k=9 ∧
  carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
  carry u (k+1)=1 ∧ carry R (k+1)=0 ∧
  ((u k=14 ∧ T k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (k+1)=0 ∧
      e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) ∧
      ((e k=8 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0) ∨
        (e k=17 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1))) ∨
    (u k=16 ∧ T k=14 ∧ carry u (L-(k+1))=1 ∧ carry T (k+1)=1 ∧
      e k=9 ∧ carry e (E-k)=1 ∧ carry e (k+1)=0 ∧
      carry e (E-(k+1))=1 ∧ e (k-1)=6 ∧
      carry e (E-(k-1))=0 ∧ carry e k=0))

def ElevenControlledFourteen
    (e u : Nat → Nat) (E L k : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  k+1<E ∧ u k=14 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
  carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧
  carry R (L-(k+1))=1 ∧
  carry u (k+1)=1 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0 ∧
  e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) ∧
  ((e k=8 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0) ∨
    (e k=17 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1))

def ElevenSelectedAdvancedFrame
    (e u : Nat → Nat) (E L s selected : Nat) : Prop :=
  let k := (s+1)+1+1
  let Q := nextColumns (nextColumns (nextColumns u L) L) L
  ElevenControlledFourteen e u E L k ∧
  k+1≤selected ∧ selected-(k+1)<selected-s ∧
  ((k+1<selected ∧ Q (k+1)=9) ∨
    (k+1=selected ∧ (Q (k+1)=10 ∨ Q (k+1)=11 ∨ Q (k+1)=14)))

def ElevenSelectedFollowingProfile
    (e u : Nat → Nat) (E L s selected : Nat) : Prop :=
  let j := (s+1)+1
  let k := j+1
  let Q := nextColumns (nextColumns (nextColumns u L) L) L
  ElevenOneLowEntry e u E L j ∧ j+1<E ∧ j≤selected ∧
  ((j=selected ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14)) ∨
    (j<selected ∧ ElevenOneLowStrictPoint e u E L j ∧
      k<selected ∧ OneLowThreeBackFollowingRows e u E L k ∧
      (ElevenSelectedAdvancedFrame e u E L s selected ∨
        (k+1=E ∧ (u 1=14 ∨ u 1=16))) ∧
      (u 1=7 → ElevenSelectedAdvancedFrame e u E L s selected)))


def SevenElevenControlledReturn
    (e u : Nat → Nat) (E L start s selected : Nat) : Prop :=
  let Q := MirroredThirdRow u L
  s+4<E ∧ start≤s+4 ∧ s+4≤selected ∧ selected-(s+4)<selected-s ∧
  Frame e u E L (s+4) 8 ∧
  ((s+4<selected ∧ Q (s+4)=9) ∨
    (s+4=selected ∧ (Q (s+4)=10 ∨ Q (s+4)=11 ∨ Q (s+4)=14)))

def SevenElevenReturnProfile
    (e u : Nat → Nat) (E L start s selected : Nat) : Prop :=
  let j := (s+1)+1
  let Q := MirroredThirdRow u L
  ElevenSelectedFollowingProfile e u E L s selected ∧
  (u 1=7 →
    ((j=selected ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14)) ∨
      SevenElevenControlledReturn e u E L start s selected))

def SevenElevenOriginalResult
    (e u : Nat → Nat) (E L start s selected : Nat) : Prop :=
  let j := (s+1)+1
  let Q := MirroredThirdRow u L
  SevenElevenReturnProfile e u E L start s selected ∧
  ((j=selected ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14)) ∨
    SevenElevenControlledReturn e u E L start s selected)

def SevenElevenSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  SevenFifteenFollowingSelectedProgress e u E L start i selected ∧
  (i+3<selected → u (i+2)=7 → u (i+5)=10 → i+6<selected → u (i+7)=11 →
    (carry (nextColumns u L) 2=1 →
      SevenElevenReturnProfile e u E L start (i+6) selected) ∧
    (u 1=7 → SevenElevenOriginalResult e u E L start (i+6) selected))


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

private theorem selected_nine_strict (Q : Nat → Nat) (r selected : Nat)
    (hBefore : r≤selected)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hNine : Q r=9) : r<selected := by
  by_cases hSame : r=selected
  · rw [hSame] at hNine
    rcases hExit with hTen | hEleven | hFourteen <;> omega
  · omega

private theorem exit_not_nine (v : Nat)
    (h : v=10 ∨ v=11 ∨ v=14) : v≠9 := by
  omega

private theorem selected_next_cover (Q : Nat → Nat) (start p selected : Nat)
    (hStart : start≤p) (hBefore : p≤selected)
    (hSelected : Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected → Q j=9)
    (hNine : Q p=9) :
    Q (p+1)=9 ∨ Q (p+1)=10 ∨ Q (p+1)=11 ∨ Q (p+1)=14 := by
  have hExitNotNine : Q selected≠9 := exit_not_nine (Q selected) hSelected
  have hDifferent : p≠selected := by
    intro hEqual
    apply hExitNotNine
    simpa only [hEqual] using hNine
  have hNextBefore : p+1≤selected := by omega
  have hNextStart : start≤p+1 := by omega
  by_cases hEqual : p+1=selected
  · exact Or.inr (by simpa only [hEqual] using hSelected)
  · have hStrict : p+1<selected := by omega
    exact Or.inl (hPrefix (p+1) hNextStart hStrict)

private theorem strictly_before (p selected : Nat)
    (h : p≤selected) (hne : p≠selected) : p<selected := by
  omega

private theorem actual_three_equations
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let eta := carry u (L-(i+1))
    let theta := carry T (L-(i+1))
    let phi := carry R (L-(i+1))
    eta≤1 ∧ theta≤1 ∧ phi≤1 ∧
    carry u (L-i)=(u i+eta)/10 ∧
    carry T (L-i)=(T i+theta)/10 ∧
    carry R (L-i)=(R i+phi)/10 ∧
    T i=(u i+carry u i)%10+(u i+eta)%10 ∧
    R i=(T i+carry T i)%10+(T i+theta)%10 ∧
    Q i=(R i+carry R i)%10+(R i+phi)%10 := by
  let T := nextColumns u L
  let R := nextColumns T L
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTB := back_equation T L i hTAdm hi
  have hRB := back_equation R L i hRAdm hi
  have hIndex : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hIndex] at hTF hRF hQF
  exact ⟨hEta,hTheta,hPhi,hUB,hTB,hRB,hTF,hRF,hQF⟩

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

private theorem inside_E_fits_L (q E L : Nat)
    (hEL : L=E+1) (hqE : q<E) : q<L := by
  omega

private theorem zero_cut_upper (v b : Nat)
    (hCut : 0=(v+b)/10) : v≤9 := by
  omega

private theorem zero_cut_nine_bit (b : Nat)
    (hCut : 0=(9+b)/10) : b=0 := by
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

private theorem growth_lower_seven (x out previous oldBack nextBack : Nat)
    (hPair : (previous=8 ∧ oldBack=0) ∨ (previous=17 ∧ oldBack=1))
    (hGrowth : x+10*oldBack=out+previous+nextBack) : 7≤x := by
  rcases hPair with ⟨hPrevious,hOldBack⟩ | ⟨hPrevious,hOldBack⟩ <;> omega

private theorem lower_eight_from_seven (x y eta theta : Nat)
    (hLower : 7≤x) (hEta : eta≤1) (hTheta : theta≤1)
    (hBack : 0=(y+theta)/10)
    (hT : y=(x+1)%10+(x+eta)%10) : 8≤x := by
  by_cases hEight : 8≤x
  · exact hEight
  · have hSeven : x=7 := by omega
    have hMod : (7+eta)%10=7+eta := Nat.mod_eq_of_lt (by omega)
    rw [hSeven] at hT
    change y=8+(7+eta)%10 at hT
    rw [hMod] at hT
    have hDiv : (y+theta)/10=1 := by omega
    exact False.elim ((by decide : (0 : Nat)≠1) (hBack.trans hDiv))

private theorem bounded_low_one_zero_one_scalar
    (x t r q eta theta phi : Nat)
    (hx : x≤16) (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 1=(x+eta)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hTB : 1=(t+theta)/10)
    (hR : r=t%10+(t+theta)%10)
    (hRB : 1=(r+phi)/10)
    (hQ : q=(r+1)%10+(r+phi)%10) :
    r=9 ∧ q=0 ∧ theta=1 ∧ phi=1 ∧
    ((x=14 ∧ t=9 ∧ eta=0) ∨ (x=16 ∧ t=14 ∧ eta=1)) := by
  have hxLower : 9≤x := by omega
  by_cases hNine : x=9
  · have hEtaOne : eta=1 := by omega
    rw [hNine,hEtaOne] at hT
    omega
  · have hxTen : 10≤x := by omega
    have hTLinear : t+20=2*x+1+eta := by omega
    have hTLower : 9≤t := by omega
    have hTUpper : t≤14 := by omega
    by_cases hTNine : t=9
    · have hTheta : theta=1 := by omega
      rw [hTNine,hTheta] at hR
      have hRNine : r=9 := by omega
      have hPhi : phi=1 := by omega
      have hX : x=14 := by omega
      have hEta : eta=0 := by omega
      rw [hRNine,hPhi] at hQ
      exact ⟨hRNine,by omega,hTheta,hPhi,Or.inl ⟨hX,hTNine,hEta⟩⟩
    · have hTTen : 10≤t := by omega
      have hRLinear : r+20=2*t+theta := by omega
      have hRLower : 9≤r := by omega
      have hTFourteen : t=14 := by omega
      have hTheta : theta=1 := by omega
      have hRNine : r=9 := by omega
      have hPhi : phi=1 := by omega
      have hX : x=16 := by omega
      have hEta : eta=1 := by omega
      rw [hRNine,hPhi] at hQ
      exact ⟨hRNine,by omega,hTheta,hPhi,Or.inr ⟨hX,hTFourteen,hEta⟩⟩

private theorem one_low_eleven_fields
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : MirroredOneLowRows x t r q eta theta phi ul tl rl)
    (hEleven : x=11) :
    t=4 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
    ul=1 ∧ tl=0 ∧ rl=0 := by
  rcases hRows with h11 | h12 | h13a | h13b | h13c | h14
  · obtain ⟨_hX,hT,hR,hQ,hEta,hTheta,hPhi,hUL,hTL,hRL⟩ := h11
    exact ⟨hT,hR,hQ,hEta,hTheta,hPhi,hUL,hTL,hRL⟩
  · exact False.elim ((by decide : (11 : Nat)≠12) (hEleven.symm.trans h12.1))
  · exact False.elim ((by decide : (11 : Nat)≠13) (hEleven.symm.trans h13a.1))
  · exact False.elim ((by decide : (11 : Nat)≠13) (hEleven.symm.trans h13b.1))
  · exact False.elim ((by decide : (11 : Nat)≠13) (hEleven.symm.trans h13c.1))
  · exact False.elim ((by decide : (11 : Nat)≠14) (hEleven.symm.trans h14.1))

private theorem one_low_incoming_eleven
    (e u : Nat → Nat) (E q : Nat)
    (hIncoming : MirroredOneLowIncoming e u E q) (hEleven : u q=11) :
    e q=5+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) := by
  rcases hIncoming with h11 | h12 | h13 | h14
  · exact ⟨h11.2.1,h11.2.2.1⟩
  · exact False.elim ((by decide : (11 : Nat)≠12) (hEleven.symm.trans h12.1))
  · exact False.elim ((by decide : (11 : Nat)≠13) (hEleven.symm.trans h13.1))
  · exact False.elim ((by decide : (11 : Nat)≠14) (hEleven.symm.trans h14.1))

private theorem one_zero_zero_nine_scalar
    (x t r eta theta phi : Nat)
    (hx : x≤18) (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 1=(x+eta)/10) (hTB : 0=(t+theta)/10)
    (hRB : 1=(r+phi)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hR : r=t%10+(t+theta)%10)
    (hQ : 9=r%10+(r+phi)%10) :
    (x=11 ∧ t=4 ∧ r=9 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
    (x=13 ∧ t=7 ∧ r=14 ∧ eta=0 ∧ theta=0 ∧ phi=1) := by
  have hTUpper : t≤9 := zero_cut_upper t theta hTB
  have hRLower : 9≤r := by omega
  have hRUpper : r≤18 := by
    have hA := Nat.mod_lt t (by decide : 0<10)
    have hB := Nat.mod_lt (t+theta) (by decide : 0<10)
    omega
  have hRCases : (r=9 ∧ phi=1) ∨ (r=14 ∧ phi=1) := by
    by_cases hNine : r=9
    · exact Or.inl ⟨hNine,by omega⟩
    · have hTen : 10≤r := by omega
      have hRDiv : r/10=1 := by omega
      have hRPDiv : (r+phi)/10=1 := hRB.symm
      have hRRem := Nat.mod_add_div r 10
      have hRPRem := Nat.mod_add_div (r+phi) 10
      rw [hRDiv] at hRRem
      rw [hRPDiv] at hRPRem
      exact Or.inr ⟨by omega,by omega⟩
  have hTNotNine : t≠9 := by
    intro hNine
    have hTheta : theta=0 := zero_cut_nine_bit theta (by simpa only [hNine] using hTB)
    have hREighteen : r=18 := by
      simpa only [hNine,hTheta] using hR
    rcases hRCases with h | h <;> omega
  have hTEight : t≤8 := by omega
  have hTMod : t%10=t := Nat.mod_eq_of_lt (by omega)
  have hTPMod : (t+theta)%10=t+theta := Nat.mod_eq_of_lt (by omega)
  have hRLinear : r=2*t+theta := by
    rw [hTMod,hTPMod] at hR
    omega
  have hXLower : 9≤x := by omega
  have hXNotNine : x≠9 := by
    intro hNine
    have hEta : eta=1 := by omega
    have hTZero : t=0 := by simpa only [hNine,hEta] using hT
    rcases hRCases with h | h <;> omega
  have hXTen : 10≤x := by omega
  have hXLDiv : (x+1)/10=1 := by omega
  have hXBdiv : (x+eta)/10=1 := hUB.symm
  have hXLRem := Nat.mod_add_div (x+1) 10
  have hXBRem := Nat.mod_add_div (x+eta) 10
  rw [hXLDiv] at hXLRem
  rw [hXBdiv] at hXBRem
  have hTLinear : t+20=2*x+1+eta := by omega
  rcases hRCases with hNine | hFourteen
  · exact Or.inl ⟨by omega,by omega,hNine.1,by omega,by omega,hNine.2⟩
  · exact Or.inr ⟨by omega,by omega,hFourteen.1,by omega,by omega,hFourteen.2⟩

private theorem matched_growth_upper
    (value digit oldBack nextBack base : Nat)
    (hDigit : digit≤9) (hNext : nextBack≤1)
    (hGrowth : value+10*oldBack=digit+(base+9*oldBack)+nextBack) :
    value≤base+10 := by
  omega

private theorem rank_after_four (s selected : Nat)
    (h : ((s+1)+1+1)+1≤selected) :
    selected-(((s+1)+1+1)+1)<selected-s := by
  omega

private theorem successor_boundary_from_value
    (u : Nat → Nat) (L E k : Nat) (hu : Admissible L u)
    (hEL : L=E+1) (hk : k<E) (hValues : u k=14 ∨ u k=16) :
    k+1<E ∨ (k+1=E ∧ (u 1=14 ∨ u 1=16)) := by
  by_cases hRoom : k+1<E
  · exact Or.inl hRoom
  · have hBoundary : k+1=E := by omega
    have hkL : k<L := by omega
    have hIndex : L-1-k=1 := by omega
    have hMirror := hu.2.2.2.1 k hkL
    rw [hIndex] at hMirror
    rcases hValues with hFourteen | hSixteen
    · exact Or.inr ⟨hBoundary,Or.inl (hMirror.symm.trans hFourteen)⟩
    · exact Or.inr ⟨hBoundary,Or.inr (hMirror.symm.trans hSixteen)⟩

private theorem actual_low_one_zero_zero_three_backs
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hk : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=1) (hUB : carry u (L-k)=1)
    (hTL : carry (nextColumns u L) k=0)
    (hTB : carry (nextColumns u L) (L-k)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hUpper : u k≤16) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    R k=9 ∧ Q k=9 ∧
    carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
    carry u (k+1)=1 ∧ carry R (k+1)=0 ∧
    ((u k=14 ∧ T k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (k+1)=0) ∨
      (u k=16 ∧ T k=14 ∧ carry u (L-(k+1))=1 ∧ carry T (k+1)=1)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  obtain ⟨hEta,hTheta,hPhi,hUBack,hTBack,hRBack,hT,hR,hQ⟩ :=
    actual_three_equations u L k hu hk hU0 hT0 hR0
  change carry T (L-k)=(T k+carry T (L-(k+1)))/10 at hTBack
  change carry R (L-k)=(R k+carry R (L-(k+1)))/10 at hRBack
  change T k=(u k+carry u k)%10+(u k+carry u (L-(k+1)))%10 at hT
  change R k=(T k+carry T k)%10+(T k+carry T (L-(k+1)))%10 at hR
  change Q k=(R k+carry R k)%10+(R k+carry R (L-(k+1)))%10 at hQ
  have hTLow : carry T k=0 := hTL
  have hTBackOne : carry T (L-k)=1 := hTB
  have hRLow : carry R k=0 := hRL
  have hRBackOne : carry R (L-k)=1 := hRB
  rw [hUB] at hUBack
  rw [hTBackOne] at hTBack
  rw [hRBackOne] at hRBack
  rw [hUL] at hT
  rw [hTLow] at hR
  have hShadow :=
    bounded_low_one_zero_one_scalar (u k) (T k) (R k)
      ((R k+1)%10+(R k+carry R (L-(k+1)))%10)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))
      hUpper hEta hTheta hPhi hUBack hT hTBack hR hRBack rfl
  obtain ⟨hRNine,_hShadowZero,hThetaOne,hPhiOne,hCases⟩ := hShadow
  have hQNine : Q k=9 := by
    simpa only [hRNine,hRLow,hPhiOne] using hQ
  have hRNext : carry R (k+1)=0 := by
    change (R k+carry R k)/10=0
    simpa only [hRNine,hRLow] using (show (9+0)/10=0 from rfl)
  rcases hCases with hFourteen | hSixteen
  · obtain ⟨hU,hTValue,hEtaZero⟩ := hFourteen
    have hUNext : carry u (k+1)=1 := by
      change (u k+carry u k)/10=1
      simpa only [hU,hUL] using (show (14+1)/10=1 from rfl)
    have hTNext : carry T (k+1)=0 := by
      change (T k+carry T k)/10=0
      simpa only [hTValue,hTLow] using (show (9+0)/10=0 from rfl)
    exact ⟨hRNine,hQNine,hThetaOne,hPhiOne,hUNext,hRNext,
      Or.inl ⟨hU,hTValue,hEtaZero,hTNext⟩⟩
  · obtain ⟨hU,hTValue,hEtaOne⟩ := hSixteen
    have hUNext : carry u (k+1)=1 := by
      change (u k+carry u k)/10=1
      simpa only [hU,hUL] using (show (16+1)/10=1 from rfl)
    have hTNext : carry T (k+1)=1 := by
      change (T k+carry T k)/10=1
      simpa only [hTValue,hTLow] using (show (14+0)/10=1 from rfl)
    exact ⟨hRNine,hQNine,hThetaOne,hPhiOne,hUNext,hRNext,
      Or.inr ⟨hU,hTValue,hEtaOne,hTNext⟩⟩

private theorem matched_six_sixteen_incoming
    (e : Nat → Nat) (E k : Nat) (he : Admissible E e)
    (hk0 : 0<k) (hk : k<E) (heg : carry e E=1)
    (hPrevious : e (k-1)=6+9*carry e (E-(k-1)))
    (hLow : carry e k=carry e (E-(k-1)))
    (hNext : nextColumns e E k=16) :
    e k=9 ∧ carry e (E-k)=1 ∧ carry e (k+1)=0 ∧
    carry e (E-(k+1))=1 ∧ e (k-1)=6 ∧
    carry e (E-(k-1))=0 ∧ carry e k=0 := by
  have hDigit : output e k≤9 := output_bounded e k
  have hBack : carry e (E-k)≤1 :=
    carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
  have hInner : carry e (E-(k+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le _ _)
  have hCoefficient : e k≤18 := he.2.2.1 k hk
  have hGrowth := growth_identity e E k he heg hk0 hk
  rw [hNext,hPrevious] at hGrowth
  have hOutput : output e k=9 := by omega
  have hBackOne : carry e (E-k)=1 := by omega
  have hOldBack : carry e (E-(k-1))=0 := by omega
  have hLowZero : carry e k=0 := hLow.trans hOldBack
  have hColumn := column_equation e k
  rw [hOutput,hLowZero] at hColumn
  have hValue : e k=9 := by omega
  have hNextLow : carry e (k+1)=0 := by omega
  have hReflected := back_equation e E k he hk
  rw [hBackOne,hValue] at hReflected
  have hInnerOne : carry e (E-(k+1))=1 := by omega
  exact ⟨hValue,hBackOne,hNextLow,hInnerOne,by omega,hOldBack,hLowZero⟩

private theorem one_zero_one_zero_backs_impossible
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hLower : 7≤u i)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    False := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  obtain ⟨hEta,hTheta,hPhi,hUBack,hTBack,_hRBack,hT,hR,hQ⟩ :=
    actual_three_equations u L i hu hi hU0 hT0 hR0
  change carry T (L-i)=(T i+carry T (L-(i+1)))/10 at hTBack
  change T i=(u i+carry u i)%10+(u i+carry u (L-(i+1)))%10 at hT
  change R i=(T i+carry T i)%10+(T i+carry T (L-(i+1)))%10 at hR
  change Q i=(R i+carry R i)%10+(R i+carry R (L-(i+1)))%10 at hQ
  change carry T (L-(i+1))≤1 at hTheta
  change carry R (L-(i+1))≤1 at hPhi
  have hTLow : carry T i=0 := hTL
  have hTBackZero : carry T (L-i)=0 := hTB
  have hRLow : carry R i=1 := hRL
  rw [hUB] at hUBack
  rw [hTBackZero] at hTBack
  rw [hUL] at hT
  rw [hTLow] at hR
  rw [hRLow] at hQ
  have hUpper : u i≤9 := zero_cut_upper (u i) (carry u (L-(i+1))) hUBack
  have hLowerEight : 8≤u i :=
    lower_eight_from_seven (u i) (T i) (carry u (L-(i+1)))
      (carry T (L-(i+1))) hLower hEta hTheta hTBack hT
  have hUNine : u i=9 := by
    by_cases hEight : u i=8
    · have hMod : (8+carry u (L-(i+1)))%10=8+carry u (L-(i+1)) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hEight] at hT
      change T i=9+(8+carry u (L-(i+1)))%10 at hT
      rw [hMod] at hT
      have hTUpper := zero_cut_upper (T i) (carry T (L-(i+1))) hTBack
      omega
    · omega
  have hEtaZero : carry u (L-(i+1))=0 :=
    zero_cut_nine_bit (carry u (L-(i+1))) (by simpa only [hUNine] using hUBack)
  have hTNine : T i=9 := by
    simpa only [hUNine,hEtaZero] using hT
  have hThetaZero : carry T (L-(i+1))=0 :=
    zero_cut_nine_bit (carry T (L-(i+1))) (by simpa only [hTNine] using hTBack)
  have hREighteen : R i=18 := by
    simpa only [hTNine,hThetaZero] using hR
  have hPhiMod : (18+carry R (L-(i+1)))%10=8+carry R (L-(i+1)) := by
    omega
  rw [hREighteen] at hQ
  change Q i=9+(18+carry R (L-(i+1)))%10 at hQ
  rw [hPhiMod] at hQ
  change Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14 at hCover
  rcases hCover with h | h | h | h <;> omega

private theorem physical_five_one_low_nine
    (e u : Nat → Nat) (E L j : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ v, v<L → nextColumns e E v=u v)
    (hj0 : 0<j) (hRoom : j+1<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hEntry : ElevenOneLowEntry e u E L j)
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hNextCover : nextColumns (nextColumns (nextColumns u L) L) L (j+1)=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (j+1)=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (j+1)=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (j+1)=14) :
    ElevenOneLowStrictPoint e u E L j := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hjE : j<E := by omega
  have hjL : j<L := inside_E_fits_L j E L hEL hjE
  have hNextL : j+1<L := inside_E_fits_L (j+1) E L hEL hRoom
  obtain ⟨hPrevious,hELow,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hEntry
  obtain ⟨hEta,hTheta,hPhi,hUBack,hTBack,hRBack,hT,hR,hQ⟩ :=
    actual_three_equations u L j hu hjL hU0 hT0 hR0
  change carry T (L-j)=(T j+carry T (L-(j+1)))/10 at hTBack
  change carry R (L-j)=(R j+carry R (L-(j+1)))/10 at hRBack
  change T j=(u j+carry u j)%10+(u j+carry u (L-(j+1)))%10 at hT
  change R j=(T j+carry T j)%10+(T j+carry T (L-(j+1)))%10 at hR
  change Q j=(R j+carry R j)%10+(R j+carry R (L-(j+1)))%10 at hQ
  change carry T j=0 at hTL
  change carry T (L-j)=0 at hTB
  change carry R j=0 at hRL
  change carry R (L-j)=1 at hRB
  have hQNine : Q j=9 := hNine
  rw [hUB] at hUBack
  rw [hTB] at hTBack
  rw [hRB] at hRBack
  rw [hUL] at hT
  rw [hTL] at hR
  rw [hRL,hQNine] at hQ
  have hCases := one_zero_zero_nine_scalar (u j) (T j) (R j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))
    (hu.2.2.1 j hjL) hEta hTheta hPhi hUBack hTBack hRBack hT hR hQ
  rcases hCases with hEleven | hThirteen
  · obtain ⟨hU,hTV,hRV,hUI,hTI,hRI⟩ := hEleven
    have hUNext : carry u (j+1)=1 := by
      change (u j+carry u j)/10=1
      simpa only [hU,hUL] using (show ((11 : Nat)+1)/10=1 from rfl)
    have hTNext : carry T (j+1)=0 := by
      change (T j+carry T j)/10=0
      simpa only [hTV,hTL] using (show ((4 : Nat)+0)/10=0 from rfl)
    have hRNext : carry R (j+1)=0 := by
      change (R j+carry R j)/10=0
      simpa only [hRV,hRL] using (show ((9 : Nat)+0)/10=0 from rfl)
    have hOutput : nextColumns e E j=5+6 := (heu j hjL).trans hU
    have hMatched := matched_e_step e E j 5 6 he hj0 hjE heg
      (by decide) (by decide) hPrevious hELow hOutput
    have hEBound := carry_bounded e E he.2.2.1 (E-j) (Nat.sub_le _ _)
    have hAliases := matched_aliases (e j) (carry e (E-j)) (carry e (j+1)) 6
      hEBound hMatched.1 hMatched.2
    exact ⟨hU,hTV,hRV,hQNine,hUI,hTI,hRI,hUNext,hTNext,hRNext,
      hMatched.1,hMatched.2,hAliases⟩
  · obtain ⟨hU,hTV,hRV,hUI,hTI,_hRI⟩ := hThirteen
    have hUNext : carry u (j+1)=1 := by
      change (u j+carry u j)/10=1
      simpa only [hU,hUL] using (show ((13 : Nat)+1)/10=1 from rfl)
    have hTNext : carry T (j+1)=0 := by
      change (T j+carry T j)/10=0
      simpa only [hTV,hTL] using (show ((7 : Nat)+0)/10=0 from rfl)
    have hRNext : carry R (j+1)=1 := by
      change (R j+carry R j)/10=1
      simpa only [hRV,hRL] using (show ((14 : Nat)+0)/10=1 from rfl)
    have hOutput : nextColumns e E j=5+8 := (heu j hjL).trans hU
    have hMatched := matched_e_step e E j 5 8 he hj0 hjE heg
      (by decide) (by decide) hPrevious hELow hOutput
    have hEBound := carry_bounded e E he.2.2.1 (E-j) (Nat.sub_le _ _)
    have hAliases := matched_aliases (e j) (carry e (E-j)) (carry e (j+1)) 8
      hEBound hMatched.1 hMatched.2
    have hPair : (e j=8 ∧ carry e (E-j)=0) ∨
        (e j=17 ∧ carry e (E-j)=1) := by
      rcases hAliases with h | h
      · exact Or.inl ⟨h.1,h.2.1⟩
      · exact Or.inr ⟨h.1,h.2.1⟩
    have hPred : (j+1)-1=j := by omega
    have hGrowth := growth_identity e E (j+1) he heg (by omega) hRoom
    rw [hPred,heu (j+1) hNextL] at hGrowth
    have hLower := growth_lower_seven (u (j+1)) (output e (j+1)) (e j)
      (carry e (E-j)) (carry e (E-(j+1))) hPair hGrowth
    exact False.elim (one_zero_one_zero_backs_impossible u L (j+1) hu hNextL
      hU0 hT0 hR0 hUNext hUI hTNext hTI hRNext hLower hNextCover)

private theorem physical_six_three_back_following
    (e u : Nat → Nat) (E L j : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ v, v<L → nextColumns e E v=u v)
    (hRoom : j+1<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hPoint : ElevenOneLowStrictPoint e u E L j) :
    OneLowThreeBackFollowingRows e u E L (j+1) := by
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  have hk0 : 0<k := Nat.zero_lt_succ j
  have hkE : k<E := hRoom
  have hkL : k<L := inside_E_fits_L k E L hEL hkE
  obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL,hE,hELow,_hAliases⟩ := hPoint
  have hPred : k-1=j := by omega
  have hPrevious : e (k-1)=6+9*carry e (E-(k-1)) := by
    simpa only [hPred] using hE
  have hLow : carry e k=carry e (E-(k-1)) := by
    simpa only [hPred] using hELow
  have hGrowth := growth_identity e E k he heg hk0 hkE
  rw [heu k hkL,hPrevious] at hGrowth
  have hDigit : output e k≤9 := output_bounded e k
  have hBack : carry e (E-k)≤1 :=
    carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
  have hUpper : u k≤16 :=
    matched_growth_upper (u k) (output e k) (carry e (E-(k-1)))
      (carry e (E-k)) 6 hDigit hBack hGrowth
  have hFollowing := actual_low_one_zero_zero_three_backs u L k hu hkL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper
  obtain ⟨hRNine,hQNine,hTI,hRI,hUNext,hRNext,hCases⟩ := hFollowing
  refine ⟨hRNine,hQNine,hTI,hRI,hUNext,hRNext,?_⟩
  rcases hCases with hFourteen | hSixteen
  · obtain ⟨hUV,hTV,hUI,hTNext⟩ := hFourteen
    have hOutput : nextColumns e E k=6+8 := (heu k hkL).trans hUV
    have hMatched := matched_e_step e E k 6 8 he hk0 hkE heg
      (by decide) (by decide) hPrevious hLow hOutput
    have hEAliases := matched_aliases (e k) (carry e (E-k)) (carry e (k+1)) 8
      hBack hMatched.1 hMatched.2
    exact Or.inl ⟨hUV,hTV,hUI,hTNext,hMatched.1,hMatched.2,hEAliases⟩
  · obtain ⟨hUV,hTV,hUI,hTNext⟩ := hSixteen
    have hOutput : nextColumns e E k=16 := (heu k hkL).trans hUV
    have hIncoming := matched_six_sixteen_incoming e E k he hk0 hkE heg
      hPrevious hLow hOutput
    exact Or.inr ⟨hUV,hTV,hUI,hTNext,hIncoming⟩

private theorem three_back_sixteen_impossible_with_room
    (e u : Nat → Nat) (E L k : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ v, v<L → nextColumns e E v=u v)
    (hU0 : carry u L=0) (hRoom : k+1<E)
    (hRows : OneLowThreeBackFollowingRows e u E L k)
    (hSixteen : u k=16) :
    False := by
  obtain ⟨_hR,_hQ,hTI,_hRI,hUNext,_hRNext,hCases⟩ := hRows
  rcases hCases with hFourteen | hSixteenCase
  · exact (by decide : (16 : Nat)≠14) (hSixteen.symm.trans hFourteen.1)
  · obtain ⟨_hU,_hT,hUI,_hTL,hENine,hEBack,_hELow,_hEI,_hPrev,_hOld,_hLow⟩ :=
      hSixteenCase
    have hNextL : k+1<L := inside_E_fits_L (k+1) E L hEL hRoom
    have hLower :=
      ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen
        u L (k+1) hu hNextL hU0 hUNext hUI hTI
    have hPred : (k+1)-1=k := by omega
    have hGrowth := growth_identity e E (k+1) he heg (Nat.zero_lt_succ k) hRoom
    rw [hPred,heu (k+1) hNextL,hENine,hEBack] at hGrowth
    have hDigit : output e (k+1)≤9 := output_bounded e (k+1)
    have hBack : carry e (E-(k+1))≤1 :=
      carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le _ _)
    omega

private theorem three_back_values
    (e u : Nat → Nat) (E L k : Nat)
    (hRows : OneLowThreeBackFollowingRows e u E L k) :
    u k=14 ∨ u k=16 := by
  rcases hRows.2.2.2.2.2.2 with hFourteen | hSixteen
  · exact Or.inl hFourteen.1
  · exact Or.inr hSixteen.1

private theorem controlled_fourteen_of_not_sixteen
    (e u : Nat → Nat) (E L k : Nat)
    (hRoom : k+1<E)
    (hRows : OneLowThreeBackFollowingRows e u E L k)
    (hNotSixteen : u k≠16) :
    ElevenControlledFourteen e u E L k := by
  obtain ⟨hR,hQ,hTI,hRI,hUL,hRL,hCases⟩ := hRows
  rcases hCases with hFourteen | hSixteen
  · obtain ⟨hU,hT,hUI,hTL,hE,hELow,hEAliases⟩ := hFourteen
    exact ⟨hRoom,hU,hT,hR,hQ,hUI,hTI,hRI,hUL,hTL,hRL,hE,hELow,hEAliases⟩
  · exact False.elim (hNotSixteen hSixteen.1)

private theorem start_after_four (start s : Nat) (h : start≤s) : start≤s+4 := by omega

private theorem start_after_six (start i : Nat) (h : start≤i) : start≤i+6 := by omega

private theorem after_six (i : Nat) : (i+6)+1=i+7 := by omega

private theorem controlled_fourteen_existing_frame
    (e u : Nat → Nat) (E L k : Nat)
    (hPoint : ElevenControlledFourteen e u E L k) :
    k+1<E ∧ Frame e u E L (k+1) 8 := by
  obtain ⟨hRoom,_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL,hE,hLow,_hAliases⟩ := hPoint
  have hPred : (k+1)-1=k := Nat.add_sub_cancel k 1
  have hPrevious : e ((k+1)-1)=8+9*carry e (E-((k+1)-1)) := by
    simpa only [hPred] using hE
  have hMatched : carry e (k+1)=carry e (E-((k+1)-1)) := by
    simpa only [hPred] using hLow
  exact ⟨hRoom,hPrevious,hMatched,hUL,hUB,hTL,hTB,hRL,hRB⟩

private theorem advanced_existing_frame_return
    (e u : Nat → Nat) (E L start s selected : Nat)
    (hStart : start≤s)
    (hAdvanced : ElevenSelectedAdvancedFrame e u E L s selected) :
    SevenElevenControlledReturn e u E L start s selected := by
  obtain ⟨hPoint,hBefore,hRank,hPosition⟩ := hAdvanced
  have hFrame := controlled_fourteen_existing_frame e u E L (((s+1)+1)+1) hPoint
  exact ⟨hFrame.1,start_after_four start s hStart,hBefore,hRank,hFrame.2,hPosition⟩


private theorem projected_eleven_continuation
    (e u : Nat → Nat) (E L start s selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hStart : start≤s) (hBefore : s<selected)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hPrefix : ∀ v, start≤v → v<selected → MirroredThirdRow u L v=9)
    (hRoom : s+2<E)
    (hKnownProfile : MirroredFourteenFollowingProfile e u E L s) :
    u (s+1)=11 → ElevenSelectedFollowingProfile e u E L s selected := by
  intro hEleven
  let q := s+1
  let j := q+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hQRoom : q+1<E := hRoom
  have hProfile : MirroredFourteenFollowingProfile e u E L s := hKnownProfile
  have hRows : MirroredOneLowRows (u q) (T q) (R q) (Q q)
      (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1)))
      (carry u (q+1)) (carry T (q+1)) (carry R (q+1)) := hProfile.2.2.2.1
  have hIncoming : MirroredOneLowIncoming e u E q := hProfile.2.2.2.2
  obtain ⟨_hTq,_hRq,hQq,hUB,hTB,hRB,hUL,hTL,hRL⟩ :=
    one_low_eleven_fields (u q) (T q) (R q) (Q q)
      (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1)))
      (carry u (q+1)) (carry T (q+1)) (carry R (q+1)) hRows hEleven
  have hFive := one_low_incoming_eleven e u E q hIncoming hEleven
  have hPred : j-1=q := by omega
  have hEntry : ElevenOneLowEntry e u E L j := by
    have hPrevious : e (j-1)=5+9*carry e (E-(j-1)) := by
      simpa only [hPred] using hFive.1
    have hLow : carry e j=carry e (E-(j-1)) := by
      simpa only [hPred] using hFive.2
    exact ⟨hPrevious,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩
  have hJE : j<E := hQRoom
  have hJRoom : j+1<E := next_room_from_t_zero T E L j hEL hJE hTB hTTwo
  have hQBefore : q≤selected := Nat.succ_le_of_lt hBefore
  have hQStrict : q<selected := selected_nine_strict Q q selected hQBefore hExit hQq
  have hJBefore : j≤selected := Nat.succ_le_of_lt hQStrict
  have hJStart : start≤j := by omega
  refine ⟨hEntry,hJRoom,hJBefore,?_⟩
  by_cases hJEqual : j=selected
  · have hExitAtJ : Q j=10 ∨ Q j=11 ∨ Q j=14 := by
      rw [hJEqual]
      exact hExit
    exact Or.inl ⟨hJEqual,hExitAtJ⟩
  · have hJStrict : j<selected := strictly_before j selected hJBefore hJEqual
    have hJNine : Q j=9 := hPrefix j hJStart hJStrict
    have hNextCover : Q (j+1)=9 ∨ Q (j+1)=10 ∨ Q (j+1)=11 ∨ Q (j+1)=14 :=
      selected_next_cover Q start j selected hJStart hJBefore hExit hPrefix hJNine
    have hPoint := physical_five_one_low_nine e u E L j he hu hEL heg heu
      (Nat.zero_lt_succ q) hJRoom hU0 hT0 hR0 hEntry hJNine hNextCover
    have hFollowing := physical_six_three_back_following e u E L j he hu hEL heg heu
      hJRoom hU0 hT0 hR0 hPoint
    have hKBefore : k≤selected := Nat.succ_le_of_lt hJStrict
    have hKNine : Q k=9 := hFollowing.2.1
    have hKStrict : k<selected := selected_nine_strict Q k selected hKBefore hExit hKNine
    have hNextBefore : k+1≤selected := Nat.succ_le_of_lt hKStrict
    have hNextStart : start≤k+1 := by omega
    have hNextPosition : (k+1<selected ∧ Q (k+1)=9) ∨
        (k+1=selected ∧ (Q (k+1)=10 ∨ Q (k+1)=11 ∨ Q (k+1)=14)) := by
      by_cases hEqual : k+1=selected
      · have hExitAtNext : Q (k+1)=10 ∨ Q (k+1)=11 ∨ Q (k+1)=14 := by
          rw [hEqual]
          exact hExit
        exact Or.inr ⟨hEqual,hExitAtNext⟩
      · have hStrict : k+1<selected := strictly_before (k+1) selected hNextBefore hEqual
        exact Or.inl ⟨hStrict,hPrefix (k+1) hNextStart hStrict⟩
    have hRank : selected-(k+1)<selected-s := rank_after_four s selected hNextBefore
    have hFromRoom : k+1<E → ElevenSelectedAdvancedFrame e u E L s selected := by
      intro hRoom
      have hNotSixteen : u k≠16 := by
        intro hSixteen
        exact three_back_sixteen_impossible_with_room e u E L k he hu hEL heg heu
          hU0 hRoom hFollowing hSixteen
      have hFourteen := controlled_fourteen_of_not_sixteen e u E L k
        hRoom hFollowing hNotSixteen
      exact ⟨hFourteen,hNextBefore,hRank,hNextPosition⟩
    have hValues := three_back_values e u E L k hFollowing
    have hBoundary := successor_boundary_from_value u L E k hu hEL hJRoom hValues
    have hRoomOrCollision : ElevenSelectedAdvancedFrame e u E L s selected ∨
        (k+1=E ∧ (u 1=14 ∨ u 1=16)) := by
      rcases hBoundary with hRoom | hCollision
      · exact Or.inl (hFromRoom hRoom)
      · exact Or.inr hCollision
    have hOriginal : u 1=7 → ElevenSelectedAdvancedFrame e u E L s selected := by
      intro hOne
      rcases hRoomOrCollision with hReturn | hCollision
      · exact hReturn
      · rcases hCollision.2 with hFourteen | hSixteen
        · exact False.elim ((by decide : (7 : Nat)≠14) (hOne.symm.trans hFourteen))
        · exact False.elim ((by decide : (7 : Nat)≠16) (hOne.symm.trans hSixteen))
    exact Or.inr ⟨hJStrict,hPoint,hKStrict,hFollowing,hRoomOrCollision,hOriginal⟩


theorem physical_seven_eleven_return
    (e u : Nat → Nat) (E L start s selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hStart : start≤s) (hBefore : s<selected)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hPrefix : ∀ v, start≤v → v<selected → MirroredThirdRow u L v=9)
    (hRoom : s+2<E)
    (hKnownProfile : MirroredFourteenFollowingProfile e u E L s) :
    s+2<E ∧ MirroredFourteenFollowingProfile e u E L s ∧
    (u (s+1)=11 → SevenElevenReturnProfile e u E L start s selected) := by
  have hContinuation := projected_eleven_continuation e u E L start s selected
    he hu hEL heg heu hU0 hT0 hR0 hTTwo hStart hBefore hExit hPrefix hRoom hKnownProfile
  refine ⟨hRoom,hKnownProfile,?_⟩
  intro hEleven
  have hBase := hContinuation hEleven
  refine ⟨hBase,?_⟩
  intro hOne
  obtain ⟨_hEntry,_hRoom,_hBefore,hCases⟩ := hBase
  rcases hCases with hEqual | ⟨_hStrict,_hPoint,_hKStrict,_hFollowing,_hBoundary,hOriginal⟩
  · exact Or.inl hEqual
  · exact Or.inr (advanced_existing_frame_return e u E L start s selected hStart (hOriginal hOne))


theorem selected_eight_three_seven_eleven_return






    (e u : Nat → Nat) (E L start i selected : Nat)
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
    (hMatched : carry e i=carry e (E-(i-1)))
    (hEight : u i=8)
    (hFirst : u 0=1)
    (hStart : start≤i) (hBetween : i≤selected) (hSelectedL : selected<L)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    SevenElevenSelectedProgress e u E L start i selected := by
  have hParent := selected_eight_three_seven_fifteen_following e u E L start i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hMatched hEight hFirst hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro hkBefore hSeven hTen hsBefore hEleven
  have hBranch := hParent.2 hkBefore hSeven hTen hsBefore
  have hStartAt := start_after_six start i hStart
  have hElevenAt : u ((i+6)+1)=11 := by
    rw [after_six i]
    exact hEleven
  have hWithCarry : carry (nextColumns u L) 2=1 →
      SevenElevenReturnProfile e u E L start (i+6) selected := by
    intro hTTwo
    have hFollowing := hBranch.2.1 hTTwo
    obtain ⟨_hSelected,_hExit,_hPrefix,_hqE,hNextE,_hqBefore,_hRank,hFull,_hNotTwelve,_hPosition⟩ := hFollowing
    exact (physical_seven_eleven_return e u E L start (i+6) selected
      he hu hEL heg heu hU0 hT0 hR0 hTTwo hStartAt hsBefore hExit hPrefix hNextE hFull).2.2 hElevenAt
  have hOriginal : u 1=7 → SevenElevenOriginalResult e u E L start (i+6) selected := by
    intro hSecond
    have hPoint := hBranch.1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hOriginalGuards⟩ := hPoint
    have hTTwo := (hOriginalGuards hSecond).2.1
    have hResult := hWithCarry hTTwo
    exact ⟨hResult,hResult.2 hSecond⟩
  exact ⟨hWithCarry,hOriginal⟩


end P196.Direct196Nongrowth.OneLowTwoBackSevenElevenReturn
