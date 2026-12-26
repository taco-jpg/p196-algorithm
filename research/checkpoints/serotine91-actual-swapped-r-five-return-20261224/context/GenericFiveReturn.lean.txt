import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
import P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun

/-! Conditional return after the modified-R five exit.
The complete preceding profile is retained. Q=9 returns the SAME A/E/U
rows to the original phase-4 NineRunState strictly before the center.
The Q=2/4 alternatives and the separate odd U4/Q1 terminal family are not removed. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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
private theorem middle_phase_of_nine (x k l b c : Nat)
    (hk : k = 4 ∨ k = 5) (hb : b ≤ 1) (hc : c ≤ 1)
    (hback : b = (x+c)/10)
    (hbalance : x+b = (9-k)+10*l) :
    l = b ∧ x = (9-k)+9*b := by
  have hkBounds : 4 ≤ 9-k ∧ 9-k ≤ 5 := by
    rcases hk with h4 | h5 <;> omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with hb0 | hb1
  · rw [hb0] at hback hbalance ⊢
    have hx : x ≤ 9 := by omega
    have hl : l = 0 := by omega
    exact ⟨hl,by omega⟩
  · rw [hb1] at hback hbalance ⊢
    have hx : 9 ≤ x ∧ x ≤ 19 := by omega
    have hl : l = 1 := by omega
    exact ⟨hl,by omega⟩
private theorem three_back_one_scalar
    (x t r q eta theta phi : Nat)
    (hx : x≤14) (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hxBack : 1=(x+eta)/10)
    (htBack : 1=(t+theta)/10)
    (hrBack : 1=(r+phi)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hR : r=t%10+(t+theta)%10)
    (hQ : q=r%10+(r+phi)%10) :
    x=14 ∧ eta=0 ∧ t=9 ∧ theta=1 ∧ r=9 ∧ phi=1 ∧ q=9 := by
  have hxNine : 9≤x := by omega
  have htNine : 9≤t := by omega
  have hrNine : 9≤r := by omega
  have hxTen : 10≤x := by
    by_cases h9 : x=9
    · have heOne : eta=1 := by omega
      rw [h9,heOne] at hT
      omega
    · omega
  have hTBalance : t+20=2*x+1+eta := by omega
  have hxFourteen : x=14 := by omega
  have heZero : eta=0 := by
    by_cases hz : eta=0
    · exact hz
    · have heOne : eta=1 := by omega
      have htTen : t=10 := by omega
      rw [htTen] at hR
      have hrSmall : r≤1 := by omega
      omega
  have htNineEq : t=9 := by omega
  have htOne : theta=1 := by omega
  have hrNineEq : r=9 := by
    rw [htNineEq,htOne] at hR
    exact hR
  have hpOne : phi=1 := by omega
  have hqNine : q=9 := by
    rw [hrNineEq,hpOne] at hQ
    exact hQ
  exact ⟨hxFourteen,heZero,htNineEq,htOne,hrNineEq,hpOne,hqNine⟩

private theorem physical_three_back_one_return
    (u : Nat → Nat) (L m : Nat) (hu : Admissible L u) (hm : m<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u m=1) (hUB : carry u (L-m)=1)
    (hTL : carry (nextColumns u L) m=0)
    (hTB : carry (nextColumns u L) (L-m)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) m=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-m)=1)
    (hBound : u m≤14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u m=14 ∧ T m=9 ∧ R m=9 ∧ Q m=9 ∧
    carry u (m+1)=1 ∧ carry u (L-(m+1))=0 ∧
    carry T (m+1)=0 ∧ carry T (L-(m+1))=1 ∧
    carry R (m+1)=0 ∧ carry R (L-(m+1))=1 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T m=0 at hTL
  change carry T (L-m)=1 at hTB
  change carry R m=0 at hRL
  change carry R (L-m)=1 at hRB
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hEta := carry_bounded u L hu.2.2.1 (L-(m+1)) (Nat.sub_le L (m+1))
  have hTheta := carry_bounded T L hT.2.2.1 (L-(m+1)) (Nat.sub_le L (m+1))
  have hPhi := carry_bounded R L hR.2.2.1 (L-(m+1)) (Nat.sub_le L (m+1))
  have hUBack := back_equation u L m hu hm
  have hTBack := back_equation T L m hT hm
  have hRBack := back_equation R L m hR hm
  rw [hUB] at hUBack
  rw [hTB] at hTBack
  rw [hRB] at hRBack
  have hIndex : L-1-m=L-(m+1) := by omega
  have hEmitU := folded_emission_no_overflow u L m hm hu.2.2.2.1 hU0
  have hEmitT := folded_emission_no_overflow T L m hm hT.2.2.2.1 hT0
  have hEmitR := folded_emission_no_overflow R L m hm hR.2.2.2.1 hR0
  rw [hIndex] at hEmitU hEmitT hEmitR
  change T m=(u m+carry u m)%10+(u m+carry u (L-(m+1)))%10 at hEmitU
  change R m=(T m+carry T m)%10+(T m+carry T (L-(m+1)))%10 at hEmitT
  change Q m=(R m+carry R m)%10+(R m+carry R (L-(m+1)))%10 at hEmitR
  rw [hUL] at hEmitU
  simp only [hTL,Nat.add_zero] at hEmitT
  simp only [hRL,Nat.add_zero] at hEmitR
  obtain ⟨hU14,hEtaZero,hT9,hThetaOne,hR9,hPhiOne,hQ9⟩ :=
    three_back_one_scalar (u m) (T m) (R m) (Q m)
      (carry u (L-(m+1))) (carry T (L-(m+1))) (carry R (L-(m+1)))
      hBound hEta hTheta hPhi hUBack hTBack hRBack hEmitU hEmitT hEmitR
  have hULNext : carry u (m+1)=1 := by
    change (u m+carry u m)/10=1
    rw [hU14,hUL]
  have hTLNext : carry T (m+1)=0 := by
    change (T m+carry T m)/10=0
    rw [hT9,hTL]
  have hRLNext : carry R (m+1)=0 := by
    change (R m+carry R m)/10=0
    rw [hR9,hRL]
  exact ⟨hU14,hT9,hR9,hQ9,hULNext,hEtaZero,hTLNext,hThetaOne,hRLNext,hPhiOne⟩

private theorem same_rows_return_state
    (a e u : Nat → Nat) (A E L j : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ m, m<E → nextColumns a A m=e m)
    (heu : ∀ m, m<L → nextColumns e E m=u m)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : j+1<A)
    (hA14 : a j=14) (hAB : carry a (A-j)=1) (hALNext : carry a (j+1)=1)
    (hE4 : e j=4) (hEB : carry e (E-j)=0) (hELNext : carry e (j+1)=0)
    (hUL : carry u (j+1)=1) (hUB : carry u (L-(j+1))=1)
    (hTL : carry (nextColumns u L) (j+1)=0)
    (hTB : carry (nextColumns u L) (L-(j+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (j+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(j+1))=1) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u (j+1)=14 ∧ T (j+1)=9 ∧ R (j+1)=9 ∧ Q (j+1)=9 ∧
    NineRunState a e u A E L (j+1) 4 := by
  have hRoomE : j+1<E := by omega
  have hRoomL : j+1<L := by omega
  have hPrevious : (j+1)-1=j := by omega
  have hEGrowth := growth_identity e E (j+1) he heg (by omega) hRoomE
  rw [hPrevious,heu (j+1) hRoomL,hE4,hEB] at hEGrowth
  have hEBit := carry_bounded e E he.2.2.1 (E-(j+1)) (Nat.sub_le E (j+1))
  have hEOutput := output_bounded e (j+1)
  have hUBound : u (j+1)≤14 := by omega
  obtain ⟨hU14,hT9,hR9,hQ9,hULN,hUBN,hTLN,hTBN,hRLN,hRBN⟩ :=
    physical_three_back_one_return u L (j+1) hu hRoomL hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB hUBound
  have hEOutEq : output e (j+1)=e (j+1)%10 := by
    simp only [output,hELNext,Nat.add_zero]
  have hEBound := he.2.2.1 (j+1) hRoomE
  have hENine : e (j+1)=9 := by omega
  have hEBOne : carry e (E-(j+1))=1 := by omega
  have hEBackEq := back_equation e E (j+1) he hRoomE
  have hENextBit := carry_bounded e E he.2.2.1 (E-((j+1)+1)) (Nat.sub_le E ((j+1)+1))
  have hEBNextOne : carry e (E-((j+1)+1))=1 := by omega
  have hELN : carry e ((j+1)+1)=0 := by
    change (e (j+1)+carry e (j+1))/10=0
    rw [hENine,hELNext]
  have hAGrowth := growth_identity a A (j+1) ha hag (by omega) hRoom
  rw [hPrevious,hae (j+1) hRoomE,hA14,hAB,hENine] at hAGrowth
  have hAColumn := column_equation a (j+1)
  rw [hALNext] at hAColumn
  have hABit := carry_bounded a A ha.2.2.1 (A-(j+1)) (Nat.sub_le A (j+1))
  have hANextBit := carry_bounded a A ha.2.2.1 (A-((j+1)+1)) (Nat.sub_le A ((j+1)+1))
  have hABackEq := back_equation a A (j+1) ha hRoom
  have hABalance : a (j+1)+carry a (A-(j+1))=4+10*carry a ((j+1)+1) := by omega
  obtain ⟨hALN,hAState⟩ := middle_phase_of_nine
    (a (j+1)) 5 (carry a ((j+1)+1)) (carry a (A-(j+1)))
    (carry a (A-((j+1)+1))) (Or.inr rfl) hABit hANextBit hABackEq hABalance
  refine ⟨hU14,hT9,hR9,hQ9,?_⟩
  exact ⟨Or.inl rfl,hAState,hALN,hENine,hELN,hEBOne,hEBNextOne,
    hULN,hUBN,hTLN,hTBN,hRLN,hRBN⟩

private theorem return_room
    (A i : Nat) (hBefore : i+1<A/2) :
    ((i+1)+1)+1<A ∧ (i+1)+1≤A/2 := by omega

private theorem following_index_before_center
    (a e : Nat → Nat) (A E j : Nat)
    (he : Admissible E e) (hAE : E=A+1)
    (hAtMost : j≤A/2)
    (hAL : carry a j=0) (hAB : carry a (A-j)=1)
    (hE4 : e j=4) (hENine : e (j+1)=9) :
    j<A/2 := by
  by_cases hBefore : j<A/2
  · exact hBefore
  · have hAt : j=A/2 := by omega
    have hParity : A=2*j ∨ A=2*j+1 := by omega
    rcases hParity with hEven | hOdd
    · have hIndex : A-j=j := by omega
      rw [hIndex] at hAB
      omega
    · have hjE : j<E := by omega
      have hReflect := he.2.2.2.1 j hjE
      have hIndex : E-1-j=j+1 := by omega
      rw [hIndex,hE4,hENine] at hReflect
      omega

private theorem original_state_not_at_center
    (a e u : Nat → Nat) (A E L m k : Nat)
    (hAE : E=A+1) (hEL : L=E+1)
    (hState : NineRunState a e u A E L m k) :
    m≠A/2 := by
  intro hAt
  obtain ⟨_hk,_ha,_hAL,_he,hELow,_hEBack,hEBackNext,
    _hUL,_hUB,_hTL,_hTB,hRL,hRB⟩ := hState
  have hParity : A=2*m ∨ A=2*m+1 := by omega
  rcases hParity with hEven | hOdd
  · have hIndex : L-(m+1)=m+1 := by omega
    rw [hIndex] at hRB
    omega
  · have hIndex : E-(m+1)=m+1 := by omega
    rw [hIndex] at hEBackNext
    omega

def FiveNineReturnProfile (a e u : Nat → Nat) (A E L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let m := ((i+1)+1)+1
  m<A/2 ∧ u m=14 ∧ T m=9 ∧ R m=9 ∧ Q m=9 ∧
  NineRunState a e u A E L m 4 ∧
  OrdinaryNinePorts Q L m ∧ OrdinaryNineStepProfile Q L m

theorem same_rows_five_nine_returns_original_state
    (a e u : Nat → Nat) (A E L i : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ m, m<E → nextColumns a A m=e m)
    (heu : ∀ m, m<L → nextColumns e E m=u m)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      ∀ m, m<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) m≤9)
    (hBefore : i+1<A/2)
    (hProfile : FiveFollowingProfile a e u A E L i) :
    FiveFollowingProfile a e u A E L i ∧
    (nextColumns (nextColumns (nextColumns u L) L) L ((i+1)+1)=9 →
      FiveNineReturnProfile a e u A E L i) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := (i+1)+1
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry Q L=1 at hQg
  change carry (nextColumns Q L) (L+1)=0 at hS0
  change carry (nextColumns (nextColumns Q L) (L+1)) (L+1)=0 at hZ0
  change (∀ m, m<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) m≤9) at hSmall
  refine ⟨hProfile,?_⟩
  intro hQNine
  change Q j=9 at hQNine
  obtain ⟨hA14,hE4,_hU10,hAL,hAB,hALNext,hELNext,hEB,
    hPorts,_hOrdinary,_hCover,hUL,hTL,hRL,hOutputs⟩ := hProfile
  have hBacks : carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧
      carry R (L-(j+1))=1 := by
    rcases hOutputs with hSmallArm | hNineArm
    · obtain ⟨_heta,_hT,_hphi,_hR,_hBalance,hBad⟩ := hSmallArm
      change Q j=2 ∨ Q j=4 at hBad
      omega
    · obtain ⟨hEta,hTheta,hPhi,_hT,_hR,_hQ⟩ := hNineArm
      exact ⟨hEta,hTheta,hPhi⟩
  obtain ⟨hRoom,hAtMost⟩ := return_room A i hBefore
  have hRoomAt : j+1<A := hRoom
  obtain ⟨hU14,hT9,hR9,hQ9,hState⟩ := same_rows_return_state a e u A E L j
    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoomAt
    hA14 hAB hALNext hE4 hEB hELNext hUL hBacks.1 hTL hBacks.2.1 hRL hBacks.2.2
  have hENine : e (j+1)=9 := hState.2.2.2.1
  have hJBefore : j<A/2 := following_index_before_center a e A E j he hAE
    hAtMost hAL hAB hE4 hENine
  have hMAtMost : j+1≤A/2 := by omega
  have hMNot := original_state_not_at_center a e u A E L (j+1) 4 hAE hEL hState
  have hMBefore : j+1<A/2 := by omega
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have wR : nextWidth R L=L := by simp [nextWidth,hR0]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hj0 : 1≤j := by dsimp [j]; omega
  have hML : j+1<L := by omega
  have hNext := ordinary_nine_prefix_boundary Q L j hQAdm hj0 hQg hS0 hZ0
    hSmall hPorts 1 hML (by
      intro n hLow hHigh
      have hEq : n=j := by omega
      subst n
      exact hQNine)
  exact ⟨hMBefore,hU14,hT9,hR9,hQ9,hState,hNext.1,hNext.2⟩

#print axioms same_rows_five_nine_returns_original_state

end P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
