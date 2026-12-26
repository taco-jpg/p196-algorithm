import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore

/-!
A strict next-center gap on the selected Q_m = 5 row.
All rows, forward carries and reflected carries are the supplied physical ones.
The outgoing clock is 000100. No complete-word realization or branch exclusion
is asserted. This source is a candidate until its own native verification.
-/
namespace P196.Direct196Nongrowth.ElevenFiveFourFiveCenterGap
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

private theorem nongrowing_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) (h0 : carry q N=0) :
    nextColumns q N i =
      (q i+carry q i)%10+(q i+carry q (N-(i+1)))%10 := by
  have h := folded_emission_no_overflow q N i hi hq.2.2.2.1 h0
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [hIndex] using h

private theorem even_width_boundary_impossible
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u)
    (hk0 : 0<k) (hWidth : L=2*k+2)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hCases : u k=2 ∨ u k=4)
    (hUL : carry u k=0)
    (hTL : carry (nextColumns u L) k=1)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hQL : carry (nextColumns (nextColumns (nextColumns u L) L) L) k=0)
    (hQPrevious : nextColumns (nextColumns (nextColumns u L) L) L (k-1)=5)
    (hQPreviousBack : carry (nextColumns (nextColumns (nextColumns u L) L) L) (L-(k-1))=0)
    (hSL : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) k=1)
    (hZL : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) k=0)
    (hSmall : let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      nextColumns Z (L+1) (k+1)≤9) : False := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry Q L=1 at hQg
  change carry S (L+1)=0 at hS0
  change carry Z (L+1)=0 at hZ0
  change carry T k=1 at hTL
  change carry R k=0 at hRL
  change carry R (L-k)=1 at hRB
  change carry Q k=0 at hQL
  change Q (k-1)=5 at hQPrevious
  change carry Q (L-(k-1))=0 at hQPreviousBack
  change carry S k=1 at hSL
  change carry Z k=0 at hZL
  change W (k+1)≤9 at hSmall
  have hkL : k<L := by omega
  have hNextL : k+1<L := by omega
  have hNextS : k+1<L+1 := by omega
  have hInner : L-(k+1)=k+1 := by omega
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have wR : nextWidth R L=L := by simp [nextWidth,hR0]
  have wQ : nextWidth Q L=L+1 := by simp [nextWidth,hQg]
  have wS : nextWidth S (L+1)=L+1 := by simp [nextWidth,hS0]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hSAdm : Admissible (L+1) S := by
    simpa only [wQ] using NormalizationBridge.admissible_next Q L hQAdm
  have hZAdm : Admissible (L+1) Z := by
    simpa only [wS] using NormalizationBridge.admissible_next S (L+1) hSAdm
  have hUCarry : carry u (k+1)=0 := by
    change (u k+carry u k)/10=0
    rw [hUL]
    rcases hCases with h2 | h4 <;> omega
  have hTValue : T k=2*u k := by
    have h := nongrowing_identity u L k hu hkL hU0
    change T k=(u k+carry u k)%10+(u k+carry u (L-(k+1)))%10 at h
    rw [hInner,hUL,hUCarry] at h
    rcases hCases with h2 | h4 <;> omega
  have hTCarry : carry T (k+1)=0 := by
    change (T k+carry T k)/10=0
    rw [hTL]
    rcases hCases with h2 | h4 <;> omega
  have hRValue : R k=4*u k+1 := by
    have h := nongrowing_identity T L k hTAdm hkL hT0
    change R k=(T k+carry T k)%10+(T k+carry T (L-(k+1)))%10 at h
    rw [hInner,hTL,hTCarry] at h
    rcases hCases with h2 | h4 <;> omega
  have hRCarry : carry R (k+1)=R k/10 := by
    change (R k+carry R k)/10=R k/10
    rw [hRL,Nat.add_zero]
  have hRBack : 1=(R k+carry R (k+1))/10 := by
    have h := back_equation R L k hRAdm hkL
    rw [hRB,hInner] at h
    exact h
  rcases hCases with hTwo | hFour
  · have hR9 : R k=9 := by omega
    omega
  · have hR17 : R k=17 := by omega
    have hRCarryOne : carry R (k+1)=1 := by omega
    have hQ15 : Q k=15 := by
      have h := nongrowing_identity R L k hRAdm hkL hR0
      change Q k=(R k+carry R k)%10+(R k+carry R (L-(k+1)))%10 at h
      rw [hInner,hR17,hRL,hRCarryOne] at h
      omega
    have hQCarry : carry Q (k+1)=1 := by
      change (Q k+carry Q k)/10=1
      rw [hQ15,hQL]
    have hQNext : Q (k+1)=15 := by
      have h := hQAdm.2.2.2.1 k hkL
      have hMirror : L-1-k=k+1 := by omega
      rw [hMirror,hQ15] at h
      exact h.symm
    have hQBack : carry Q (L-k)=1 := by
      have h := back_equation Q L k hQAdm hkL
      rw [hInner,hQ15,hQCarry] at h
      omega
    have hS11 : S k=11 := by
      have h := growth_identity Q L k hQAdm hQg hk0 hkL
      change S k+10*carry Q (L-(k-1))=
        (Q k+carry Q k)%10+Q (k-1)+carry Q (L-k) at h
      rw [hQPreviousBack,hQPrevious,hQBack,hQ15,hQL] at h
      omega
    have hS12 : S (k+1)=12 := by
      have h := growth_identity Q L (k+1) hQAdm hQg (by omega) hNextL
      change S (k+1)+10*carry Q (L-((k+1)-1))=
        (Q (k+1)+carry Q (k+1))%10+Q ((k+1)-1)+carry Q (L-(k+1)) at h
      have hPrevious : (k+1)-1=k := by omega
      rw [hPrevious,hInner,hQBack,hQNext,hQ15,hQCarry] at h
      omega
    have hSCarry : carry S (k+1)=1 := by
      change (S k+carry S k)/10=1
      rw [hS11,hSL]
    have hSInnerCarry : carry S (k+2)=1 := by
      change (S (k+1)+carry S (k+1))/10=1
      rw [hS12,hSCarry]
    have hSInner : L+1-(k+1)=k+2 := by omega
    have hSCenter : L+1-((k+1)+1)=k+1 := by omega
    have hZ4 : Z k=4 := by
      have h := nongrowing_identity S (L+1) k hSAdm (by omega) hS0
      change Z k=(S k+carry S k)%10+(S k+carry S (L+1-(k+1)))%10 at h
      rw [hSInner,hS11,hSL,hSInnerCarry] at h
      omega
    have hZ6 : Z (k+1)=6 := by
      have h := nongrowing_identity S (L+1) (k+1) hSAdm hNextS hS0
      change Z (k+1)=(S (k+1)+carry S (k+1))%10+
        (S (k+1)+carry S (L+1-((k+1)+1)))%10 at h
      rw [hSCenter,hS12,hSCarry] at h
      omega
    have hZCarry : carry Z (k+1)=0 := by
      change (Z k+carry Z k)/10=0
      rw [hZ4,hZL]
    have hW12 : W (k+1)=12 := by
      have h := nongrowing_identity Z (L+1) (k+1) hZAdm hNextS hZ0
      change W (k+1)=(Z (k+1)+carry Z (k+1))%10+
        (Z (k+1)+carry Z (L+1-((k+1)+1)))%10 at h
      rw [hSCenter,hZ6,hZCarry] at h
      omega
    omega

private theorem odd_width_boundary_impossible
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u)
    (hk0 : 0<k) (hWidth : L=2*k+3)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hCases : u k=2 ∨ u k=3 ∨ u k=4)
    (hCenterValue : u (k+1)+2=2*u k)
    (hUL : carry u k=0)
    (hTL : carry (nextColumns u L) k=1)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hQL : carry (nextColumns (nextColumns (nextColumns u L) L) L) k=0)
    (hQPrevious : nextColumns (nextColumns (nextColumns u L) L) L (k-1)=5)
    (hQPreviousBack : carry (nextColumns (nextColumns (nextColumns u L) L) L) (L-(k-1))=0)
    (hSL : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) k=1)
    (hZL : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) k=0)
    (hSmall : let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      nextColumns Z (L+1) k≤9) : False := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry Q L=1 at hQg
  change carry S (L+1)=0 at hS0
  change carry Z (L+1)=0 at hZ0
  change carry T k=1 at hTL
  change carry R k=0 at hRL
  change carry R (L-k)=1 at hRB
  change carry Q k=0 at hQL
  change Q (k-1)=5 at hQPrevious
  change carry Q (L-(k-1))=0 at hQPreviousBack
  change carry S k=1 at hSL
  change carry Z k=0 at hZL
  change W k≤9 at hSmall
  have hkL : k<L := by omega
  have hNextL : k+1<L := by omega
  have hInner : L-(k+1)=k+2 := by omega
  have hCenter : L-((k+1)+1)=k+1 := by omega
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have wR : nextWidth R L=L := by simp [nextWidth,hR0]
  have wQ : nextWidth Q L=L+1 := by simp [nextWidth,hQg]
  have wS : nextWidth S (L+1)=L+1 := by simp [nextWidth,hS0]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hSAdm : Admissible (L+1) S := by
    simpa only [wQ] using NormalizationBridge.admissible_next Q L hQAdm
  have hZAdm : Admissible (L+1) Z := by
    simpa only [wS] using NormalizationBridge.admissible_next S (L+1) hSAdm
  have hUCarry : carry u (k+1)=0 := by
    change (u k+carry u k)/10=0
    rw [hUL]
    rcases hCases with h2 | h3 | h4 <;> omega
  have hUInnerCarry : carry u (k+2)=0 := by
    change (u (k+1)+carry u (k+1))/10=0
    rw [hUCarry]
    rcases hCases with h2 | h3 | h4 <;> omega
  have hTValue : T k=2*u k := by
    have h := nongrowing_identity u L k hu hkL hU0
    change T k=(u k+carry u k)%10+(u k+carry u (L-(k+1)))%10 at h
    rw [hInner,hUL,hUInnerCarry] at h
    rcases hCases with h2 | h3 | h4 <;> omega
  have hTCarry : carry T (k+1)=0 := by
    change (T k+carry T k)/10=0
    rw [hTL]
    rcases hCases with h2 | h3 | h4 <;> omega
  have hTCenter : T (k+1)=2*u (k+1) := by
    have h := nongrowing_identity u L (k+1) hu hNextL hU0
    change T (k+1)=(u (k+1)+carry u (k+1))%10+
      (u (k+1)+carry u (L-((k+1)+1)))%10 at h
    rw [hCenter,hUCarry] at h
    rcases hCases with h2 | h3 | h4 <;> omega
  have hTInnerCarry : carry T (k+2)=T (k+1)/10 := by
    change (T (k+1)+carry T (k+1))/10=T (k+1)/10
    rw [hTCarry,Nat.add_zero]
  have hRSide : R k=(T k+1)%10+(T k+carry T (k+2))%10 := by
    have h := nongrowing_identity T L k hTAdm hkL hT0
    change R k=(T k+carry T k)%10+(T k+carry T (L-(k+1)))%10 at h
    rw [hInner,hTL] at h
    exact h
  have hRCenter : R (k+1)=2*(T (k+1)%10) := by
    have h := nongrowing_identity T L (k+1) hTAdm hNextL hT0
    change R (k+1)=(T (k+1)+carry T (k+1))%10+
      (T (k+1)+carry T (L-((k+1)+1)))%10 at h
    rw [hCenter,hTCarry,Nat.add_zero] at h
    omega
  have hRCarry : carry R (k+1)=R k/10 := by
    change (R k+carry R k)/10=R k/10
    rw [hRL,Nat.add_zero]
  have hRInnerCarry : carry R (k+2)=
      (R (k+1)+carry R (k+1))/10 := rfl
  have hRBack : 1=(R k+carry R (k+2))/10 := by
    have h := back_equation R L k hRAdm hkL
    rw [hRB,hInner] at h
    exact h
  have hQSide : Q k=R k%10+(R k+carry R (k+2))%10 := by
    have h := nongrowing_identity R L k hRAdm hkL hR0
    change Q k=(R k+carry R k)%10+(R k+carry R (L-(k+1)))%10 at h
    rw [hInner,hRL,Nat.add_zero] at h
    exact h
  have hQInnerBound : carry Q (L-(k+1))≤1 :=
    carry_bounded Q L hQAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hQBack := back_equation Q L k hQAdm hkL
  have hQRows :
      (Q k=7 ∧ carry Q (L-k)=0) ∨ (Q k=16 ∧ carry Q (L-k)=1) := by
    rcases hCases with hTwo | hThree | hFour
    · have hUCenter2 : u (k+1)=2 := by omega
      have hT4 : T k=4 := by omega
      have hTCenter4 : T (k+1)=4 := by omega
      have hTInner0 : carry T (k+2)=0 := by omega
      have hR9 : R k=9 := by omega
      have hRCenter8 : R (k+1)=8 := by omega
      have hRCarry0 : carry R (k+1)=0 := by omega
      have hRInner0 : carry R (k+2)=0 := by omega
      exact False.elim (by omega)
    · have hUCenter4 : u (k+1)=4 := by omega
      have hT6 : T k=6 := by omega
      have hTCenter8 : T (k+1)=8 := by omega
      have hTInner0 : carry T (k+2)=0 := by omega
      have hR13 : R k=13 := by omega
      have hRCenter16 : R (k+1)=16 := by omega
      have hRCarry1 : carry R (k+1)=1 := by omega
      have hRInner1 : carry R (k+2)=1 := by omega
      have hQ7 : Q k=7 := by omega
      have hQBack0 : carry Q (L-k)=0 := by omega
      exact Or.inl ⟨hQ7,hQBack0⟩
    · have hUCenter6 : u (k+1)=6 := by omega
      have hT8 : T k=8 := by omega
      have hTCenter12 : T (k+1)=12 := by omega
      have hTInner1 : carry T (k+2)=1 := by omega
      have hR18 : R k=18 := by omega
      have hRCenter4 : R (k+1)=4 := by omega
      have hRCarry1 : carry R (k+1)=1 := by omega
      have hRInner0 : carry R (k+2)=0 := by omega
      have hQ16 : Q k=16 := by omega
      have hQBack1 : carry Q (L-k)=1 := by omega
      exact Or.inr ⟨hQ16,hQBack1⟩
  have hS12 : S k=12 := by
    have h := growth_identity Q L k hQAdm hQg hk0 hkL
    change S k+10*carry Q (L-(k-1))=
      (Q k+carry Q k)%10+Q (k-1)+carry Q (L-k) at h
    rw [hQPreviousBack,hQPrevious,hQL] at h
    rcases hQRows with h7 | h16 <;> omega
  have hSInnerBound : carry S (L+1-(k+1))≤1 :=
    carry_bounded S (L+1) hSAdm.2.2.1 (L+1-(k+1)) (Nat.sub_le _ _)
  have hZInnerBound : carry Z (L+1-(k+1))≤1 :=
    carry_bounded Z (L+1) hZAdm.2.2.1 (L+1-(k+1)) (Nat.sub_le _ _)
  have hZValue : Z k=5+carry S (L+1-(k+1)) := by
    have h := nongrowing_identity S (L+1) k hSAdm (by omega) hS0
    change Z k=(S k+carry S k)%10+(S k+carry S (L+1-(k+1)))%10 at h
    rw [hS12,hSL] at h
    omega
  have hWLower : 10≤W k := by
    have h := nongrowing_identity Z (L+1) k hZAdm (by omega) hZ0
    change W k=(Z k+carry Z k)%10+(Z k+carry Z (L+1-(k+1)))%10 at h
    rw [hZL,Nat.add_zero] at h
    omega
  omega

theorem same_rows_five_tail_next_center_gap
    (a e u : Nat → Nat) (A E L m : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (heu : ∀ p, p<L → nextColumns e E p=u p)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall :
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      let W := nextColumns Z (L+1)
      ∀ p, p<L+1 → W p≤9)
    (hBefore : m<A/2)
    (hSelected :
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      let W := nextColumns Z (L+1)
      u m=5 ∧ T m=11 ∧ R m=2 ∧ Q m=5 ∧
      S m=9 ∧ Z m=0 ∧ W m=1+carry Z (L+1-(m+1)))
    (hEPrevious : e m=10)
    (hEPreviousBack : carry e (E-m)=1)
    (hELow : carry e (m+1)=1)
    (hAPrevious : a m=5+9*carry a (A-m))
    (hALow : carry a (m+1)=carry a (A-m))
    (hCuts :
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      carry u (m+1)=0 ∧ carry u (L-(m+1))=0 ∧
      carry T (m+1)=1 ∧ carry T (L-(m+1))=0 ∧
      carry R (L-(m+1))=1 ∧ carry Q (L-m)=0 ∧
      carry S (m+1)=1 ∧ carry S (L+1-(m+1))=1 ∧ carry Z (m+1)=0) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    (u m=5 ∧ T m=11 ∧ R m=2 ∧ Q m=5 ∧
      S m=9 ∧ Z m=0 ∧ W m=1+carry Z (L+1-(m+1))) ∧
    (carry u (m+1)=0 ∧ carry u (L-(m+1))=0 ∧
      carry T (m+1)=1 ∧ carry T (L-(m+1))=0 ∧
      carry R (L-(m+1))=1 ∧ carry Q (L-m)=0 ∧
      carry S (m+1)=1 ∧ carry S (L+1-(m+1))=1 ∧ carry Z (m+1)=0) ∧
    carry R k=0 ∧ carry Q k=0 ∧
    ((u k=2 ∨ u k=3 ∨ u k=4) ∧
    e k=u k+8 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
    a k=u k+3+9*carry a (A-k) ∧ carry a (k+1)=carry a (A-k) ∧
    carry a (A-k)≤1 ∧ carry a k=carry a (A-m) ∧ carry e k=1 ∧
    (a m=5 ∨ a m=14) ∧ carry a (A-m)≤1) ∧
    k<A/2 := by
  let k := m+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry Q L=1 at hQg
  change carry S (L+1)=0 at hS0
  change carry Z (L+1)=0 at hZ0
  change (∀ p, p<L+1 → W p≤9) at hSmall
  change u m=5 ∧ T m=11 ∧ R m=2 ∧ Q m=5 ∧
    S m=9 ∧ Z m=0 ∧ W m=1+carry Z (L+1-(m+1)) at hSelected
  change carry u k=0 ∧ carry u (L-k)=0 ∧
    carry T k=1 ∧ carry T (L-k)=0 ∧
    carry R (L-k)=1 ∧ carry Q (L-m)=0 ∧
    carry S k=1 ∧ carry S (L+1-k)=1 ∧ carry Z k=0 at hCuts
  obtain ⟨hUm,hTm,hRm,hQm,hSm,hZm,hWm⟩ := hSelected
  obtain ⟨hUL,hUB,hTL,hTB,hRB,hQmBack,hSL,hSB,hZL⟩ := hCuts
  have hk0 : 0<k := Nat.zero_lt_succ m
  have hRoom : m+1<A := by omega
  have hkA : k<A := hRoom
  have hkE : k<E := by dsimp [k]; omega
  have hkL : k<L := by dsimp [k]; omega
  have hPrevious : k-1=m := Nat.add_sub_cancel m 1
  have hIncoming :=
    ElevenFiveFourFiveIncomingCore.physical_five_tail_incoming_profile
      a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hRoom
      hEPrevious hEPreviousBack hELow hAPrevious hALow hUL hUB hTL hTB hRB
  change (u k=2 ∨ u k=3 ∨ u k=4) ∧
    e k=u k+8 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
    a k=u k+3+9*carry a (A-k) ∧ carry a (k+1)=carry a (A-k) ∧
    carry a (A-k)≤1 ∧ carry a k=carry a (A-m) ∧ carry e k=1 ∧
    (a m=5 ∨ a m=14) ∧ carry a (A-m)≤1 at hIncoming
  obtain ⟨hUCases,hEValue,hEBackOne,hELowOne,hAValue,hALowOne,
    hABound,hALowAt,hELowAt,hAPrevCases,hADelta⟩ := hIncoming
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have wR : nextWidth R L=L := by simp [nextWidth,hR0]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hRLowBound : carry R m≤1 :=
    carry_bounded R L hRAdm.2.2.1 m (by dsimp [k] at hkL; omega)
  have hQLowBound : carry Q m≤1 :=
    carry_bounded Q L hQAdm.2.2.1 m (by dsimp [k] at hkL; omega)
  have hRL : carry R k=0 := by
    change (R m+carry R m)/10=0
    rw [hRm]
    omega
  have hQL : carry Q k=0 := by
    change (Q m+carry Q m)/10=0
    rw [hQm]
    omega
  have hQPrevious : Q (k-1)=5 := by
    simpa only [hPrevious] using hQm
  have hQPreviousBack : carry Q (L-(k-1))=0 := by
    simpa only [hPrevious] using hQmBack
  have hGap : k<A/2 := by
    have hkLe : k≤A/2 := by dsimp [k]; omega
    apply Classical.byContradiction
    intro hNotGap
    have hEqual : k=A/2 := by omega
    have hBoundary : A=2*k ∨ A=2*k+1 := by omega
    rcases hBoundary with hEven | hOdd
    · have hECenterEven : e k%2=0 :=
        he.2.2.2.2 k hkE (by omega)
      have hEvenCases : u k=2 ∨ u k=4 := by
        rcases hUCases with hTwo | hThree | hFour
        · exact Or.inl hTwo
        · omega
        · exact Or.inr hFour
      have hCurrentWidth : L=2*k+2 := by omega
      exact even_width_boundary_impossible u L k hu hk0 hCurrentWidth
        hU0 hT0 hR0 hQg hS0 hZ0 hEvenCases
        hUL hTL hRL hRB hQL hQPrevious hQPreviousBack hSL hZL
        (hSmall (k+1) (by omega))
    · have hCurrentWidth : L=2*k+3 := by omega
      have hNextE : k+1<E := by omega
      have hNextL : k+1<L := by omega
      have hEReflection : e (k+1)=e k := by
        have h := he.2.2.2.1 k hkE
        have hMirror : E-1-k=k+1 := by omega
        rw [hMirror] at h
        exact h.symm
      have hECenter : E-(k+1)=k+1 := by omega
      have hEmit := folded_emission_overflow e E (k+1) hNextE heg
      rw [heu (k+1) hNextL,hECenter] at hEmit
      have hExt : extended e E (k+1)=(e (k+1)+carry e (k+1))%10 := by
        simp only [extended,if_pos hNextE,output]
      rw [hExt,hELowOne,hEReflection,hEValue] at hEmit
      have hCenterValue : u (k+1)+2=2*u k := by
        rcases hUCases with hTwo | hThree | hFour <;> omega
      exact odd_width_boundary_impossible u L k hu hk0 hCurrentWidth
        hU0 hT0 hR0 hQg hS0 hZ0 hUCases hCenterValue
        hUL hTL hRL hRB hQL hQPrevious hQPreviousBack hSL hZL
        (hSmall k (by omega))
  exact ⟨⟨hUm,hTm,hRm,hQm,hSm,hZm,hWm⟩,
    ⟨hUL,hUB,hTL,hTB,hRB,hQmBack,hSL,hSB,hZL⟩,hRL,hQL,
    ⟨hUCases,hEValue,hEBackOne,hELowOne,hAValue,hALowOne,
      hABound,hALowAt,hELowAt,hAPrevCases,hADelta⟩,hGap⟩

#print axioms same_rows_five_tail_next_center_gap
end P196.Direct196Nongrowth.ElevenFiveFourFiveCenterGap
