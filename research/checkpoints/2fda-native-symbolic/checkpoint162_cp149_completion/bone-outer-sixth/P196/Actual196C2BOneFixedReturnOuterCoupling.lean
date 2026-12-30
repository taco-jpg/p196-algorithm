import P196.Actual196C2BOneFixedReturnLowerMode
import P196.Actual196C2BOneSixthCoupling

/-!
The retained fixed low return is coupled forward to the original outer bit.
The same growing map and three nongrowing maps preserve every original witness.
The private emission and reverse-frame utilities are exact attributed copies
from source2a829095ca3852f2bb12e514ecc22df22276bcac, with zero separate credit.
No native verification has started.
-/
namespace Actual196C2BOneFixedReturnOuterCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneSixthCoupling Actual196C2BOneNongrowingLowFourth
open Actual196C2BOneNongrowingFixedReturn Actual196C2BOneFixedReturnLowerMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

/- Exact private utility from P196.Actual196C2BOneNongrowingFixedReturn, source 3e19d4c4500f78277cd04f4281269afdbcd064f0; zero separate helper credit. -/

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

/- Exact private utility from P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFixedSAncestry, source a24da0a41fadc48144365219293339eb771ce687; zero separate helper credit. -/

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

def OuterReturnSixthCases (j n f : Nat) : Prop :=
  n=0 ∧ 1≤f ∧ f≤5 ∧
    ((j=0 ∧ f≤3) ∨ (j=1 ∧ 4≤f))

private theorem outer_return_sixth_scalar
    (f x y z v d r a b c j : Nat)
    (hf : f≤6) (hd : d<2) (ha : a<2) (hb : b<2) (hc : c<2)
    (hfr : SevenColumn.carry f d=r)
    (hx : x=SevenColumn.lowDigit f 0+SevenColumn.lowDigit 4 r)
    (hxr : SevenColumn.carry x a=0)
    (hy : y=SevenColumn.lowDigit x 0+SevenColumn.lowDigit x a)
    (hyr : SevenColumn.carry y b=1)
    (hz : z=SevenColumn.lowDigit y 1+SevenColumn.lowDigit y b)
    (hzr : SevenColumn.carry z c=j)
    (hv : v=SevenColumn.lowDigit z 1+SevenColumn.lowDigit z c)
    (hraw : BOneSixthRawCases j 0 v) :
    1≤f ∧ f≤5 ∧ ((j=0 ∧ f≤3) ∨ (j=1 ∧ 4≤f)) := by
  change (f+d)/10=r at hfr
  have hr0 : r=0 := by omega
  have hflt : f<10 := by omega
  change x=(f+0)%10+(4+r)%10 at hx
  rw [hr0,Nat.add_zero,Nat.mod_eq_of_lt hflt] at hx
  change x=f+4 at hx
  change (x+a)/10=0 at hxr
  have hxa : x+a<10 := by omega
  have hxlt : x<10 := by omega
  change y=(x+0)%10+(x+a)%10 at hy
  rw [Nat.add_zero,Nat.mod_eq_of_lt hxlt,Nat.mod_eq_of_lt hxa] at hy
  change (y+b)/10=1 at hyr
  have hymin : 9≤y := by omega
  have hymax : y≤18 := by omega
  have hyl : (y+1)%10=y+1-10 := by omega
  have hyrm : (y+b)%10=y+b-10 := by omega
  change z=(y+1)%10+(y+b)%10 at hz
  rw [hyl,hyrm] at hz
  have hzlinear : z+20=2*y+1+b := by omega
  change (z+c)/10=j at hzr
  change v=(z+1)%10+(z+c)%10 at hv
  have hvmin : 7≤v := by
    unfold BOneSixthRawCases at hraw
    omega
  have hjbit : j<2 := by
    unfold BOneSixthRawCases at hraw
    omega
  have hfpositive : 1≤f := by
    by_cases hfzero : f=0
    · have hy9 : y=9 := by omega
      have hb1 : b=1 := by omega
      have hz0 : z=0 := by omega
      have hsmall : c<10 := by omega
      have hvzero : v=1+c := by
        simpa only [hz0,Nat.zero_add,Nat.reduceMod,
          Nat.mod_eq_of_lt hsmall] using hv
      omega
    · omega
  have hfupper : f≤5 := by omega
  refine ⟨hfpositive,hfupper,?_⟩
  by_cases hj0 : j=0
  · exact Or.inl ⟨hj0,by omega⟩
  · have hj1 : j=1 := by omega
    refine Or.inr ⟨hj1,?_⟩
    by_cases hflarge : 4≤f
    · exact hflarge
    · have hzmax : z≤12 := by omega
      have hzmin : 9≤z := by omega
      have hzl : (z+1)%10=z+1-10 := by omega
      have hzrmod : (z+c)%10=z+c-10 := by omega
      rw [hzl,hzrmod] at hv
      have hvsmall : v≤6 := by omega
      have hvlarge : 8≤v := by
        unfold BOneSixthRawCases at hraw
        omega
      omega

private theorem outer_return_sixths_from_maps
    (K L j : Nat) (F A E D S : Nat → Nat)
    (hK : 6≤K) (hL : 6≤L)
    (hF : Admissible K F) (hA : Admissible L A)
    (hE : Admissible L E) (hD : Admissible L D)
    (hgF : DecimalDigits.carry F K=1)
    (hnA : DecimalDigits.carry A L=0)
    (hnE : DecimalDigits.carry E L=0)
    (hnD : DecimalDigits.carry D L=0)
    (hFA : ∀ i, i<L → nextColumns F K i=A i)
    (hAE : ∀ i, i<L → nextColumns A L i=E i)
    (hED : ∀ i, i<L → nextColumns E L i=D i)
    (hDS : ∀ i, i<L → nextColumns D L i=S i)
    (hF4 : F 4=4)
    (hFl : DecimalDigits.carry F 5=0)
    (hAl : DecimalDigits.carry A 5=0)
    (hAr : DecimalDigits.carry A (L-5)=0)
    (hEl : DecimalDigits.carry E 5=1)
    (hEr : DecimalDigits.carry E (L-5)=1)
    (hDl : DecimalDigits.carry D 5=1)
    (hDr : DecimalDigits.carry D (L-5)=j)
    (hsmall : F 5≤6)
    (hraw : BOneSixthRawCases j 0 (S 5)) :
    1≤F 5 ∧ F 5≤5 ∧ ((j=0 ∧ F 5≤3) ∨ (j=1 ∧ 4≤F 5)) := by
  have hd := DecimalDigits.carry_bounded F K hF.2.2.1 (K-6) (by omega)
  have ha := DecimalDigits.carry_bounded A L hA.2.2.1 (L-6) (by omega)
  have hb := DecimalDigits.carry_bounded E L hE.2.2.1 (L-6) (by omega)
  have hc := DecimalDigits.carry_bounded D L hD.2.2.1 (L-6) (by omega)
  have hfr := reverse_frame F K 5 hF (by omega)
  have hxr := reverse_frame A L 5 hA (by omega)
  rw [hAr] at hxr
  have hyr := reverse_frame E L 5 hE (by omega)
  rw [hEr] at hyr
  have hzr := reverse_frame D L 5 hD (by omega)
  rw [hDr] at hzr
  have hx := growing_emission F K 5 hF (by omega) (by decide) hgF
  rw [hFA 5 (by omega),hFl,hF4] at hx
  have hy := nongrowing_emission A L 5 hA (by omega) hnA
  rw [hAE 5 (by omega),hAl] at hy
  have hz := nongrowing_emission E L 5 hE (by omega) hnE
  rw [hED 5 (by omega),hEl] at hz
  have hv := nongrowing_emission D L 5 hD (by omega) hnD
  rw [hDS 5 (by omega),hDl] at hv
  exact outer_return_sixth_scalar
    (F 5) (A 5) (E 5) (D 5) (S 5)
    (DecimalDigits.carry F (K-6)) (DecimalDigits.carry F (K-5))
    (DecimalDigits.carry A (L-6)) (DecimalDigits.carry E (L-6))
    (DecimalDigits.carry D (L-6)) j
    hsmall (by omega) (by omega) (by omega) (by omega)
    hfr hx hxr hy hyr hz hzr hv hraw

def FixedLowOuterCoupledGrowingSource
    (t L j n : Nat) (d p q u : Nat → Nat) : Prop :=
  ∃ e K a b, Canonical (orbit 196 (t-1-1-1-1)) e K ∧
    9≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum u L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ a=0 ∧
    wordPrefix (columnSum e K) 5=[10,4+9*a,7+9*b,7,9] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=0 ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=0 ∧
    DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
    (b=0 →
      FixedLowerGrowingIncoming (t-1-1-1-1) K e ∧
      FixedLowerSixthCases
        (columnSum e K 5) (DecimalDigits.carry (columnSum e K) (K-6))
        (columnSum u L 5) (DecimalDigits.carry (columnSum u L) (L-6))
        (columnSum q L 5) (DecimalDigits.carry (columnSum q L) (L-6))
        (columnSum p L 5) (DecimalDigits.carry (columnSum p L) (L-6))
        n (columnSum d L 5) ∧
      OuterReturnSixthCases j n (columnSum d L 5) ∧
      (columnSum e K 5=9 → j=0) ∧
      (j=1 → columnSum e K 5=14 ∧
        DecimalDigits.carry (columnSum u L) (L-6)=1))

def FixedLowReturnOuterHistory (t L j n : Nat) (d : Nat → Nat) : Prop :=
  FixedLowReturnLowerHistory t L n d ∧
  Canonical (orbit 196 t) d L ∧ 6≤L ∧ n<2 ∧
  wordPrefix (columnSum d L) 5=[10,4,16,3,4+n] ∧
  4≤t ∧ ∃ p q u,
    SameNongrowingFourStep t L d p L [10,4,16,3] [5,2,8,1] ∧
    SameNongrowingFourStep (t-1) L p q L [5,2,8,1] [2,11,3,10] ∧
    SameNongrowingFourStep (t-1-1) L q u L [2,11,3,10] [1,5,11,14] ∧
    columnSum p L 4=12 ∧
    DecimalDigits.carry (columnSum p L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum p L) (L-5)=n ∧
    columnSum q L 4=15 ∧
    DecimalDigits.carry (columnSum q L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum q L) (L-5)=1 ∧
    columnSum u L 4=17 ∧
    DecimalDigits.carry (columnSum u L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum u L) (L-5)=0 ∧
    FixedLowOuterCoupledGrowingSource t L j n d p q u

private theorem refine_fixed_low_return_outer_history
    (t L j n : Nat) (d : Nat → Nat)
    (old : FixedLowReturnLowerHistory t L n d)
    (houter : n=0 → columnSum d L 5≤6 →
      1≤columnSum d L 5 ∧ columnSum d L 5≤5 ∧
        ((j=0 ∧ columnSum d L 5≤3) ∨ (j=1 ∧ 4≤columnSum d L 5))) :
    FixedLowReturnOuterHistory t L j n d := by
  have hSaved := old
  obtain ⟨hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,hGrowing⟩ := old
  obtain ⟨e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcoupled⟩ := hGrowing
  refine ⟨hSaved,hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,
    e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,?_⟩
  intro hb0
  obtain ⟨hIncoming,hcases⟩ := hcoupled hb0
  have hCasesSaved := hcases
  obtain ⟨hh,haa,hbb,hkk,hn0,hcase⟩ := hcases
  have hsmall : columnSum d L 5≤6 := by
    rcases hcase with h1 | h2 | h3 | h4 <;> omega
  have hcut := houter hn0 hsmall
  have hzero : columnSum e K 5=9 → j=0 := by
    intro hw9
    rcases hcut.2.2 with ⟨hj0,_hf3⟩ | ⟨_hj1,hf4⟩
    · exact hj0
    · rcases hcase with h1 | h2 | h3 | h4 <;> omega
  have hone : j=1 → columnSum e K 5=14 ∧
      DecimalDigits.carry (columnSum u L) (L-6)=1 := by
    intro hj1
    have hf4 : 4≤columnSum d L 5 := by
      rcases hcut.2.2 with ⟨hj0,_hf3⟩ | ⟨_hj1,hf4⟩
      · omega
      · exact hf4
    rcases hcase with h1 | h2 | h3 | h4 <;> constructor <;> omega
  exact ⟨hIncoming,hCasesSaved,⟨hn0,hcut⟩,hzero,hone⟩

theorem fixed_low_return_outer_preserves_history
    (t L j n : Nat) (d : Nat → Nat)
    (h : FixedLowReturnOuterHistory t L j n d) :
    FixedLowReturnLowerHistory t L n d :=
  h.1


def BOneNongrowingUpperFixedReturnOuter
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingUpperFixedReturnLower t L j c n d ∧
  ∃ e K a b r s z,
    Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ r<2 ∧ s<2 ∧ z<2 ∧
    wordPrefix (columnSum e K) 5=
      [10,4+9*a,7+9*b,3+c+9*r,4+c+n+c*j*n+9*s] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=r ∧
    DecimalDigits.carry (columnSum e K) 5=s ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=r ∧
    DecimalDigits.carry (columnSum e K) (K-4)=s ∧
    DecimalDigits.carry (columnSum e K) (K-5)=z ∧
    SevenColumn.carry (columnSum e K 4) z=s ∧ a=0 ∧ b+r≤1 ∧ (b=1 → c=0 ∧ s=0) ∧
    (b=1 → FixedLowReturnHistory (t-1) K n e) ∧
    (b=1 → FixedLowReturnLowerHistory (t-1) K n e) ∧
    (b=1 → FixedLowReturnOuterHistory (t-1) K j n e)

def BOneNongrowingFixedReturnOuterEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingFixedReturnLowerEarlierHistory t L j c n d ∧
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ c<2 ∧ n<2 ∧
  wordPrefix (columnSum d L) 4=[5,2,7,3+5*c] ∧
  BOneNongrowingFifthFrame j c n L (columnSum d L) ∧
  3≤t ∧ ∃ e f,
    SameNongrowingFourStep t L d e L
      [5,2,7,3+5*c] [2,11,3,1+3*c] ∧
    SameNongrowingFourStep (t-1) L e f L
      [2,11,3,1+3*c] [1,5,11,10+c] ∧
    columnSum e L 4+15*c=15+2*n+j*n ∧
    DecimalDigits.carry (columnSum e L) 5+c=1 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j*n=1 ∧
    columnSum f L 4=7+2*c+n+c*j*n ∧
    DecimalDigits.carry (columnSum f L) 5=c ∧
    DecimalDigits.carry (columnSum f L) (L-5)+2*c*j*n=c+j*n ∧
    BOneNongrowingUpperFixedReturn (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnLower (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnOuter (t-2) L j c n f

private theorem refine_nongrowing_fixed_return_outer_earlier
    (t L j c n : Nat) (d : Nat → Nat) (S : Nat → Nat)
    (old : BOneNongrowingFixedReturnLowerEarlierHistory t L j c n d)
    (hngD : DecimalDigits.carry (columnSum d L) L=0)
    (hmapD : ∀ i, i<L → nextColumns (columnSum d L) L i=S i)
    (hraw : BOneSixthRawCases j n (S 5)) :
    BOneNongrowingFixedReturnOuterEarlierHistory t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpper⟩ := old
  have hUpperSaved := hUpper
  obtain ⟨_hpreviousUpper,F,K,a,b,r,s,z,hF,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower⟩ := hUpper
  refine ⟨hSaved,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpperSaved,
    hUpperSaved,F,K,a,b,r,s,z,hF,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower,?_⟩
  intro hb1
  obtain ⟨hc0,hs0⟩ := hbit hb1
  apply refine_fixed_low_return_outer_history (t-2-1) K j n F (hLower hb1)
  intro hn0 hsmall
  have hF4 : columnSum F K 4=4 := by
    have hh := congrArg (fun xs : List Nat => xs.getD 4 0) hpre
    change columnSum F K 4=4+c+n+c*j*n+9*s at hh
    simpa only [hc0,hn0,hs0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using hh
  have hFl0 : DecimalDigits.carry (columnSum F K) 5=0 := by
    simpa only [hs0] using hl5
  have hAl0 : DecimalDigits.carry (columnSum f L) 5=0 := by
    simpa only [hc0] using hAl
  have hAr0 : DecimalDigits.carry (columnSum f L) (L-5)=0 := by
    simpa only [hc0,hn0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using hAr
  have hEl1 : DecimalDigits.carry (columnSum e L) 5=1 := by
    simpa only [hc0,Nat.add_zero] using hEl
  have hEr1 : DecimalDigits.carry (columnSum e L) (L-5)=1 := by
    simpa only [hn0,Nat.mul_zero,Nat.add_zero] using hEr
  have hDl1 : DecimalDigits.carry (columnSum d L) 5=1 := by
    simpa only [hc0,Nat.add_zero] using hFrame.2.2.1
  have hDrj : DecimalDigits.carry (columnSum d L) (L-5)=j := by
    simpa only [hn0,Nat.mul_zero,Nat.add_zero] using hFrame.2.2.2
  have hraw0 : BOneSixthRawCases j 0 (S 5) := by
    simpa only [hn0] using hraw
  exact outer_return_sixths_from_maps K L j
    (columnSum F K) (columnSum f L) (columnSum e L) (columnSum d L) S
    hK (by omega)
    (canonical_admissible _ _ _ hF)
    (canonical_admissible _ _ _ hA.1)
    (canonical_admissible _ _ _ hE.1)
    (canonical_admissible _ _ _ hd)
    hg hA.2.2.2.2.1 hE.2.2.2.2.1 hngD
    hcols hA.2.2.2.1 hE.2.2.2.1 hmapD
    hF4 hFl0 hAl0 hAr0 hEl1 hEr1 hDl1 hDrj hsmall hraw0


def BOneFixedReturnOuterHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneFixedReturnLowerHistory t L j c n d ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K) ∧
      BOneNongrowingFixedReturnEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnLowerEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnOuterEarlierHistory (t-1) K j c n e) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

theorem refine_bone_fixed_return_outer_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneFixedReturnLowerHistory t L j c n d)
    (hSixth : BOneSixthCases j c n (columnSum d L 5)) :
    BOneFixedReturnOuterHistory t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,e,K,he,hK,ht,hw,hcols,hmodes⟩ := old
  refine ⟨hSaved,e,K,he,hK,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe,hearlier,hlower⟩ | hg
  · refine Or.inl ⟨hng,hKL,hp,hframe,hearlier,hlower,?_⟩
    apply refine_nongrowing_fixed_return_outer_earlier
      (t-1) K j c n e (columnSum d L) hlower hng
    · intro i hi
      exact hcols i (by omega)
    · exact hSixth.1
  · exact Or.inr hg

theorem bone_fixed_return_outer_preserves_history
    (t L j c n : Nat) (d : Nat → Nat)
    (h : BOneFixedReturnOuterHistory t L j c n d) :
    BOneFixedReturnLowerHistory t L j c n d :=
  h.1

#print axioms fixed_low_return_outer_preserves_history
#print axioms refine_bone_fixed_return_outer_history
#print axioms bone_fixed_return_outer_preserves_history

end Actual196C2BOneFixedReturnOuterCoupling

