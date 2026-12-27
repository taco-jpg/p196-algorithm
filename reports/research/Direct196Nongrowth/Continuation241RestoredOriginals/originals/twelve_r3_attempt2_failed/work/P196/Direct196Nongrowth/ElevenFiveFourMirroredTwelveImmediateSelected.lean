import P196.Foundations.LychrelDigitSums

/-! The E4/E13 aliases and the covered next column force the SAME selected exit. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveImmediateSelected
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def TwelveSuccessorRows (x t r z eta theta phi : Nat) : Prop :=
  (x=1 ∧ t=4 ∧ r=9 ∧ z=9 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=3 ∧ t=7 ∧ r=14 ∧ z=9 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=3 ∧ t=7 ∧ r=15 ∧ z=10 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=3 ∧ t=7 ∧ r=15 ∧ z=11 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=3 ∧ t=8 ∧ r=17 ∧ z=14 ∧ eta=1 ∧ theta=1 ∧ phi=0)

def AfterTwelvePoint (u : Nat → Nat) (L q : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  TwelveSuccessorRows (u q) (T q) (R q) (Q q)
    (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1))) ∧
  carry u (q+1)=0 ∧ carry T (q+1)=0 ∧ carry R (q+1)=R q/10

def TwelveSelectedRows (t r z eta theta phi : Nat) : Prop :=
  (t=7 ∧ r=15 ∧ z=10 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (t=7 ∧ r=15 ∧ z=11 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (t=8 ∧ r=17 ∧ z=14 ∧ eta=1 ∧ theta=1 ∧ phi=0)

private theorem nongrowth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hg : carry q L = 0) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-i)) =
      2*q i+carry q i+carry q (L-(i+1)) := by
  have he := next_column_no_overflow q L i hi hq.2.2.2.1 hg
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem growth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hg : carry q L = 1) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-(i-1))) =
      q i+q (i-1)+carry q i+carry q (L-i) := by
  have he := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg
  have hind : L-i+1 = L-(i-1) := by omega
  simpa only [hind] using he

private theorem growth_digit_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0<i) (hi : i<L)
    (hg : carry q L=1) :
    nextColumns q L i+10*carry q (L-(i-1)) =
      output q i+q (i-1)+carry q (L-i) := by
  have he := growth_equation q L i hq hi0 hi hg
  have hm : output q i+10*carry q (i+1)=q i+carry q i := by
    change (q i+carry q i)%10+10*((q i+carry q i)/10)=q i+carry q i
    omega
  omega

private theorem reflected_carry (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i<L) :
    carry q (L-i)=(q i+carry q (L-(i+1)))/10 := by
  have hIndex : L-i=L-(i+1)+1 := by omega
  have hMirrorIndex : L-1-i=L-(i+1) := by omega
  have hMirror := hq.2.2.2.1 i hi
  rw [hMirrorIndex] at hMirror
  rw [hIndex]
  change (q (L-(i+1))+carry q (L-(i+1)))/10 =
    (q i+carry q (L-(i+1)))/10
  rw [hMirror]

private theorem bounded_after_twelve_covered
    (x t r z eta theta phi : Nat)
    (hx : x≤18) (ht : t≤18) (hr : r≤18)
    (heta : eta≤1) (htheta : theta≤1) (hphi : phi≤1)
    (hub : 0=(x+eta)/10) (htb : 0=(t+theta)/10)
    (hrb : 1=(r+phi)/10)
    (htEq : t+10*((x+1)/10)=2*x+1+eta)
    (hrEq : r+10*(t/10)=2*t+theta)
    (hzEq : z+10*(r/10+1)=2*r+phi)
    (hz : z=9 ∨ z=10 ∨ z=11 ∨ z=14) :
    TwelveSuccessorRows x t r z eta theta phi := by
  have hxNine : x≤9 := by omega
  have htNine : t≤9 := by omega
  have htDiv : t/10=0 := by omega
  have hrLinear : r=2*t+theta := by omega
  have hxNotNine : x≠9 := by
    intro hxEq
    have hEtaZero : eta=0 := by omega
    have htEqNine : t=9 := by omega
    have hThetaZero : theta=0 := by omega
    have hrEighteen : r=18 := by omega
    have hrDiv : r/10=1 := by omega
    rcases hz with hz | hz | hz | hz <;> omega
  have hxEight : x≤8 := by omega
  have hxDiv : (x+1)/10=0 := by omega
  have htLinear : t=2*x+1+eta := by omega
  dsimp only [TwelveSuccessorRows]
  by_cases hrSmall : r≤9
  · have hrNine : r=9 := by omega
    have hPhiOne : phi=1 := by omega
    have hrDiv : r/10=0 := by omega
    apply Or.inl
    omega
  · have hrDiv : r/10=1 := by omega
    have hzLinear : z+20=2*r+phi := by omega
    rcases hz with hz9 | hz10 | hz11 | hz14
    · apply Or.inr
      apply Or.inl
      omega
    · apply Or.inr
      apply Or.inr
      apply Or.inl
      omega
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      omega
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      omega

theorem physical_after_twelve_covered_point
    (u : Nat → Nat) (L q : Nat) (hu : Admissible L u) (hq : q<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u q=1) (hUB : carry u (L-q)=0)
    (hTL : carry (nextColumns u L) q=0)
    (hTB : carry (nextColumns u L) (L-q)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) q=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-q)=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L q=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L q=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L q=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L q=14) :
    AfterTwelvePoint u L q := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(q+1))
  let theta := carry T (L-(q+1))
  let phi := carry R (L-(q+1))
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T q=0 at hTL
  change carry T (L-q)=0 at hTB
  change carry R q=0 at hRL
  change carry R (L-q)=1 at hRB
  change Q q=9 ∨ Q q=10 ∨ Q q=11 ∨ Q q=14 at hCover
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have adT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have adR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L adT
  have he : eta≤1 := carry_bounded u L hu.2.2.1 (L-(q+1)) (Nat.sub_le _ _)
  have ht : theta≤1 := carry_bounded T L adT.2.2.1 (L-(q+1)) (Nat.sub_le _ _)
  have hf : phi≤1 := carry_bounded R L adR.2.2.1 (L-(q+1)) (Nat.sub_le _ _)
  have uBack := reflected_carry u L q hu hq
  have tBack := reflected_carry T L q adT hq
  have rBack := reflected_carry R L q adR hq
  rw [hUB] at uBack
  rw [hTB] at tBack
  rw [hRB] at rBack
  have uLow : carry u (q+1)=(u q+1)/10 := by
    change (u q+carry u q)/10=(u q+1)/10
    rw [hUL]
  have tLow : carry T (q+1)=T q/10 := by
    change (T q+carry T q)/10=T q/10
    rw [hTL,Nat.add_zero]
  have rLow : carry R (q+1)=R q/10 := by
    change (R q+carry R q)/10=R q/10
    rw [hRL,Nat.add_zero]
  have uEq := nongrowth_equation u L q hu hq hU0
  have tEq := nongrowth_equation T L q adT hq hT0
  have rEq := nongrowth_equation R L q adR hq hR0
  rw [hUB,hUL,uLow,Nat.add_zero] at uEq
  rw [hTB,hTL,tLow,Nat.add_zero] at tEq
  rw [hRB,hRL,rLow,Nat.add_zero] at rEq
  have rows := bounded_after_twelve_covered (u q) (T q) (R q) (Q q) eta theta phi
    (hu.2.2.1 q hq) (adT.2.2.1 q hq) (adR.2.2.1 q hq)
    he ht hf uBack tBack rBack uEq tEq rEq hCover
  have uSmall : u q≤3 := by
    rcases rows with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  have tSmall : T q≤8 := by
    rcases rows with ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> omega
  change TwelveSuccessorRows (u q) (T q) (R q) (Q q) eta theta phi ∧
    carry u (q+1)=0 ∧ carry T (q+1)=0 ∧ carry R (q+1)=R q/10
  exact ⟨rows,by omega,by omega,rLow⟩

theorem physical_twelve_alias_selected_exit
    (e u : Nat → Nat) (E L p selected : Nat)
    (he : Admissible E e) (hu : Admissible L u) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ r, r<L → nextColumns e E r=u r)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+2<E)
    (hEAliases : (e p=4 ∧ carry e (E-p)=0) ∨
      (e p=13 ∧ carry e (E-p)=1))
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=0)
    (hTL : carry (nextColumns u L) (p+1)=0)
    (hTB : carry (nextColumns u L) (L-(p+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hBefore : p<selected)
    (hNine : ∀ r, p<r → r<selected →
      nextColumns (nextColumns (nextColumns u L) L) L r=9)
    (hExit : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14) :
    let q := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    selected=q ∧ e p=13 ∧ carry e (E-p)=1 ∧ carry e q=1 ∧
    u q=3 ∧ e q=9 ∧ carry e (E-q)=0 ∧ carry e (q+1)=1 ∧
    output e q=0 ∧ carry e (E-(q+1))=0 ∧ AfterTwelvePoint u L q ∧
    TwelveSelectedRows (T q) (R q) (Q q)
      (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1))) := by
  let q := p+1
  let r := q+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hqE : q<E := by dsimp [q]; omega
  have hqL : q<L := by omega
  have hrE : r<E := by dsimp [r,q]; omega
  have hrL : r<L := by omega
  have hqBefore : q≤selected := by dsimp [q]; omega
  have hq0 : 0<q := Nat.zero_lt_succ p
  have hr0 : 0<r := Nat.zero_lt_succ q
  have indexQ : q-1=p := Nat.add_sub_cancel p 1
  have indexR : r-1=q := Nat.add_sub_cancel q 1
  change Q selected=10 ∨ Q selected=11 ∨ Q selected=14 at hExit
  have hCover : Q q=9 ∨ Q q=10 ∨ Q q=11 ∨ Q q=14 := by
    by_cases h : q<selected
    · exact Or.inl (hNine q (by dsimp [q]; omega) h)
    · have hEq : q=selected := by omega
      rw [hEq]
      exact Or.inr hExit
  have point := physical_after_twelve_covered_point u L q hu hqL hU0 hT0 hR0
    hUL hUB hTL hTB hRL hRB hCover
  have pointCopy := point
  change TwelveSuccessorRows (u q) (T q) (R q) (Q q)
      (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1))) ∧
    carry u (q+1)=0 ∧ carry T (q+1)=0 ∧ carry R (q+1)=R q/10 at pointCopy
  obtain ⟨rows,hULr,hTLr,hRLr⟩ := pointCopy
  have hUSmall : u q≤3 := by
    rcases rows with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  have hGrowQ := growth_digit_equation e E q he hq0 hqE heg
  rw [indexQ,heu q hqL] at hGrowQ
  have hEThirteen : e p=13 ∧ carry e (E-p)=1 := by
    rcases hEAliases with h4 | h13
    · rw [h4.1,h4.2] at hGrowQ
      omega
    · exact h13
  rw [hEThirteen.1,hEThirteen.2] at hGrowQ
  have hUThree : u q=3 := by omega
  have hOutput : output e q=0 := by omega
  have hEBack : carry e (E-q)=0 := by omega
  have hELowQ : carry e q=1 := by
    have hLowBit := carry_bounded e E he.2.2.1 p (by omega)
    change (e p+carry e p)/10=1
    rw [hEThirteen.1]
    omega
  have hMod : (e q+1)%10=0 := by
    have h := hOutput
    change (e q+carry e q)%10=0 at h
    simpa only [hELowQ] using h
  have hEBound := he.2.2.1 q hqE
  have hENine : e q=9 := by omega
  have hENext : carry e (q+1)=1 := by
    change (e q+carry e q)/10=1
    rw [hENine,hELowQ]
    decide
  have hEInnerEq := reflected_carry e E q he hqE
  rw [hEBack,hENine] at hEInnerEq
  have hEInnerBit := carry_bounded e E he.2.2.1 (E-(q+1)) (Nat.sub_le _ _)
  have hEInner : carry e (E-(q+1))=0 := by omega
  have hSelected : selected=q := by
    apply Classical.byContradiction
    intro hDifferent
    have hStrict : q<selected := by omega
    have hQNine : Q q=9 := hNine q (by dsimp [q]; omega) hStrict
    have hNextBack : carry u (L-r)=0 ∧ carry T (L-r)=0 := by
      dsimp only [r]
      rcases rows with ⟨hx,ht,hr,hz,he,htheta,hphi⟩ |
        ⟨hx,ht,hr,hz,he,htheta,hphi⟩ | ⟨hx,ht,hr,hz,he,htheta,hphi⟩ |
        ⟨hx,ht,hr,hz,he,htheta,hphi⟩ | ⟨hx,ht,hr,hz,he,htheta,hphi⟩ <;> omega
    have wU : nextWidth u L=L := by simp [nextWidth,hU0]
    have adT : Admissible L T := by
      simpa only [wU] using NormalizationBridge.admissible_next u L hu
    have uBack := reflected_carry u L r hu hrL
    have tBack := reflected_carry T L r adT hrL
    rw [hNextBack.1] at uBack
    rw [hNextBack.2] at tBack
    have hUrSmall : u r≤9 := by omega
    have hULowR : carry u r=0 := hULr
    have hULowNext : carry u (r+1)=0 := by
      change (u r+carry u r)/10=0
      rw [hULowR,Nat.add_zero]
      omega
    have hEmission := nongrowth_equation u L r hu hrL hU0
    rw [hNextBack.1,hULowR,hULowNext] at hEmission
    change T r+10*(0+0)=2*u r+0+carry u (L-(r+1)) at hEmission
    have hUrFour : u r≤4 := by omega
    have hGrowR := growth_digit_equation e E r he hr0 hrE heg
    rw [indexR,heu r hrL,hENine,hEBack] at hGrowR
    omega
  have hSelectedRows : TwelveSelectedRows (T q) (R q) (Q q)
      (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1))) := by
    have hExitQ : Q q=10 ∨ Q q=11 ∨ Q q=14 := by
      simpa only [hSelected] using hExit
    dsimp only [TwelveSelectedRows]
    rcases rows with ⟨hx,ht,hr,hz,he,htheta,hphi⟩ |
      ⟨hx,ht,hr,hz,he,htheta,hphi⟩ | ⟨hx,ht,hr,hz,he,htheta,hphi⟩ |
      ⟨hx,ht,hr,hz,he,htheta,hphi⟩ | ⟨hx,ht,hr,hz,he,htheta,hphi⟩ <;> omega
  exact ⟨hSelected,hEThirteen.1,hEThirteen.2,hELowQ,hUThree,hENine,hEBack,
    hENext,hOutput,hEInner,point,hSelectedRows⟩

#print axioms physical_after_twelve_covered_point
#print axioms physical_twelve_alias_selected_exit

end P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveImmediateSelected
