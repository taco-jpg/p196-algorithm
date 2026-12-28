import P196.UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix
import P196.UniformSixRelaxationProbe.Query22C0OneOneSeamProjection
import P196.UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile

/-! A minimal generic M14 ancestor on the SAME physical arrays.
Both row12 modes and both depth-twelve prefix fibres remain attached.
The old low-specific sources are unchanged. Their temporal and middle
numerical bodies are reused with a smaller retained prefix, whose only
row12 classification is the existing public shared PrefixProfile.
No row12 low-inlet premise is introduced or selected. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0TwelveDepthTwelve
open Query22C0GenericDepthTwelvePrefix Query22C0LaterTailPropagation
open Query22C0OneOneSeamProjection Query22C0SurvivorSeamIntersection
open Query22C0NineTailModeIntersection Query22C0SeventeenOneLateTailProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure FourteenPrefixPorts (A L H : Nat → Nat → Nat) : Prop where
  «prefix» : PrefixProfile A L H
  later : LaterTailIntersection A L H
  coefficient1311 : A 13 11=7
  upper1312 : A 13 12≤10
  high1311 : H 13 11=0
  high1411 : H 14 11=1
  low_correlation : L 13 11+L 15 10=1

structure FourteenDepthTwelveProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenPrefixPorts A L H
  selected : A 14 11=14
  correlated : CorrelatedTuple A L H 14 14 1 9 5
  inlet1311 : L 13 11=0
  upper1312 : A 13 12≤9
  step1312 : A 14 12=2*A 13 12+L 13 12
  coefficient1510 : A 15 10=13
  inlet1510 : L 15 10=1
  coefficient1610 : A 16 10=7

private theorem fourteen_depth_twelve_core {A L H : Nat → Nat → Nat}
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (later : LaterTailIntersection A L H)
    (one : L 18 7=1) (second : L 18 8=1)
    (correlated : CorrelatedTuple A L H 14 14 1 9 5)
    («prefix» : PrefixProfile A L H) : FourteenDepthTwelveProfile A L H := by
  have selected : A 14 11=14 := correlated.1
  have ports := later.ports
  have modes : OneOneModes A L := by
    rcases later.modes with zz | zo | oz | oo
    · have zero : L 18 7=0 := zz.1
      omega
    · have zero : L 18 7=0 := zo.1
      omega
    · have zero : L 18 8=0 := oz.2.1
      omega
    · exact oo.2.2
  have carry : L 13 11+L 15 10=1 := by
    have value := «prefix».coefficient1311
    rcases modes with six | eight | seven
    · have other := six.1
      omega
    · have other := eight.1
      omega
    · exact seven.2.1
  have h1311 : H 13 11=0 := by
    simpa only [«prefix».coefficient1311,ports.high1310] using
      (extra.high11 13 (by decide))
  have h1411 : H 14 11=1 := by
    simpa only [selected,ports.high1410] using
      (extra.high11 14 (by decide))
  have z : FourteenPrefixPorts A L H :=
    ⟨«prefix»,later,«prefix».coefficient1311,«prefix».upper1312,h1311,h1411,carry⟩
  have l1311 : L 13 11=0 := by
    have step := ports.step13
    have a := z.coefficient1311
    omega
  have low13 : L 13 11=(A 13 12+L 13 12)/10 :=
    twelfth.low10 13 (by decide)
  have small : A 13 12+L 13 12<10 := by omega
  have aSmall : A 13 12<10 := by omega
  have odd13 : A 14 12=(A 13 12+L 13 12)%10+(A 13 12+H 13 11)%10 :=
    twelfth.odd11 13 (by decide) (by decide)
  rw [z.high1311,Nat.add_zero,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt aSmall] at odd13
  have step1312 : A 14 12=2*A 13 12+L 13 12 := by omega
  have a1510 : A 15 10=13 := by
    have step := ports.step14
    have first := one
    omega
  have l1510 : L 15 10=1 := by have sum := z.low_correlation; omega
  have a1610 : A 16 10=7 := by
    simpa only [a1510,l1510] using ports.step15
  exact ⟨z,selected,correlated,l1311,by omega,step1312,a1510,l1510,a1610⟩

/-- Full correlated families for the actual row15--18 coefficient/carry
ports. The middle family keeps both its low bits, and the last family
keeps the actual row16 next-depth carry. -/
def FourteenTemporalModes (a e z f k m u x : Nat) : Prop :=
  (a=10 ∧ e=1 ∧ z=2 ∧ k=0 ∧ m=9 ∧ u=1 ∧ x=0) ∨
  (11≤a ∧ a≤13 ∧ z+19=2*a+e ∧ k=0 ∧
    m+12=2*a+e ∧ x+43=4*a+2*e+u) ∨
  (a=14 ∧ e=0 ∧ z=9 ∧ k=f ∧ m=16+f ∧ x=13+2*f+u)

private theorem fourteen_temporal_modes
    (a e z f k m u x : Nat)
    (lower : 9≤a) (upper : a≤14)
    (be : e≤1) (bf : f≤1) (bk : k≤1) (bu : u≤1)
    (lowA : 1=(a+e)/10)
    (oddA : z=(a+e)%10+(a+1)%10)
    (lowZ : k=(z+f)/10)
    (evenZ : m=(7+k)%10+z%10)
    (lowM : 1=(m+u)/10)
    (oddM : x=(m+u)%10+(m+1)%10) :
    10≤a ∧ FourteenTemporalModes a e z f k m u x := by
  have notNine : a≠9 := by
    intro nine
    have eone : e=1 := by omega
    have zzero : z=0 := by simpa only [nine,eone] using oddA
    have kzero : k=0 := by omega
    have mseven : m=7 := by simpa only [kzero,zzero] using evenZ
    omega
  have lower10 : 10≤a := by omega
  have remLow : (a+e)%10+10=a+e := by omega
  have remHigh : (a+1)%10+10=a+1 := by omega
  have zform : z+19=2*a+e := by omega
  have remSeven : (7+k)%10=7+k := Nat.mod_eq_of_lt (by omega)
  rw [remSeven] at evenZ
  refine ⟨lower10,?_⟩
  unfold FourteenTemporalModes
  by_cases ten : a=10
  · have zsmall : z≤2 := by omega
    have kzero : k=0 := by omega
    have remZ : z%10=z := Nat.mod_eq_of_lt (by omega)
    rw [kzero,remZ] at evenZ
    have eone : e=1 := by omega
    have ztwo : z=2 := by omega
    have mnine : m=9 := by omega
    have uone : u=1 := by omega
    have xzero : x=0 := by simpa only [mnine,uone] using oddM
    exact Or.inl ⟨ten,eone,ztwo,kzero,mnine,uone,xzero⟩
  · by_cases fourteen : a=14
    · have ezero : e=0 := by
        by_cases zero : e=0
        · exact zero
        · have eone : e=1 := by omega
          have zten : z=10 := by omega
          have kone : k=1 := by omega
          have meight : m=8 := by simpa only [kone,zten] using evenZ
          omega
      have znine : z=9 := by omega
      have kf : k=f := by omega
      have mform : m=16+f := by
        rw [znine] at evenZ
        change m=7+k+9 at evenZ
        omega
      have remMLow : (m+u)%10+10=m+u := by omega
      have remMHigh : (m+1)%10+10=m+1 := by omega
      have xform : x=13+2*f+u := by omega
      exact Or.inr (Or.inr ⟨fourteen,ezero,znine,kf,mform,xform⟩)
    · have amid : 11≤a ∧ a≤13 := by constructor <;> omega
      have zsmall : z≤8 := by omega
      have kzero : k=0 := by omega
      have remZ : z%10=z := Nat.mod_eq_of_lt (by omega)
      rw [kzero,remZ] at evenZ
      have mrange : 10≤m ∧ m≤15 := by constructor <;> omega
      have remMLow : (m+u)%10+10=m+u := by omega
      have remMHigh : (m+1)%10+10=m+1 := by omega
      have mform : m+12=2*a+e := by omega
      have xform : x+43=4*a+2*e+u := by omega
      exact Or.inr (Or.inl ⟨amid.1,amid.2,zform,kzero,mform,xform⟩)

structure FourteenTemporalProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenDepthTwelveProfile A L H
  step1411 : A 15 11=4+L 14 11+(A 14 12+1)%10
  lower1511 : 10≤A 15 11
  upper1511 : A 15 11≤14
  high1510 : H 15 10=1
  high1610 : H 16 10=0
  modes : FourteenTemporalModes
    (A 15 11) (L 15 11) (A 16 11) (L 16 11)
    (L 16 10) (A 17 10) (L 17 10) (A 18 10)

private theorem fourteen_temporal_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (p : FourteenDepthTwelveProfile A L H) : FourteenTemporalProfile A L H := by
  have bit1411 := (r.bounds 14 (by decide) 11).2.1
  have even14 : A 15 11=(A 14 11+L 14 11)%10+(A 14 12+H 14 11)%10 :=
    extra.even11 14 (by decide) (by decide)
  have rem14 : (14+L 14 11)%10=4+L 14 11 := by omega
  have step14 : A 15 11=4+L 14 11+(A 14 12+1)%10 := by
    simpa only [p.selected,p.original.high1411,rem14] using even14
  have upper15 : A 15 11≤14 := by
    have rem : (A 14 12+1)%10<10 := Nat.mod_lt _ (by decide)
    omega
  have bit1511 := (r.bounds 15 (by decide) 11).2.1
  have low15 : L 15 10=(A 15 11+L 15 11)/10 :=
    extra.low10 15 (by decide)
  have one15 : 1=(A 15 11+L 15 11)/10 := by
    simpa only [p.inlet1510] using low15
  have lower15 : 9≤A 15 11 := by omega
  have ports := p.original.later.ports
  have high15 : H 15 10=(A 15 10+H 15 9)/10 :=
    r.high 15 (by decide) 10 (by decide) (by decide)
  have h1510 : H 15 10=1 := by
    simpa only [p.coefficient1510,ports.high159] using high15
  have high16 : H 16 10=(A 16 10+H 16 9)/10 :=
    r.high 16 (by decide) 10 (by decide) (by decide)
  have h1610 : H 16 10=0 := by
    have bit := (r.bounds 16 (by decide) 9).2.2
    have seven := p.coefficient1610
    omega
  have odd15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+H 15 10)%10 :=
    extra.odd11 15 (by decide) (by decide)
  have low16 : L 16 10=(A 16 11+L 16 11)/10 :=
    extra.low10 16 (by decide)
  have even16 : A 17 10=(A 16 10+L 16 10)%10+(A 16 11+H 16 10)%10 :=
    r.even 16 (by decide) (by decide) 10 (by decide) (by decide)
  have low17 : L 17 9=(A 17 10+L 17 10)/10 :=
    r.low 17 (by decide) 9 (by decide) (by decide)
  have one17 : 1=(A 17 10+L 17 10)/10 := by
    simpa only [p.correlated.2.2.2.2.2] using low17
  have odd17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+H 17 9)%10 :=
    r.odd 17 (by decide) (by decide) 10 (by decide) (by decide)
  have selected := fourteen_temporal_modes
    (A 15 11) (L 15 11) (A 16 11) (L 16 11)
    (L 16 10) (A 17 10) (L 17 10) (A 18 10)
    lower15 upper15 bit1511 (r.bounds 16 (by decide) 11).2.1
    (r.bounds 16 (by decide) 10).2.1 (r.bounds 17 (by decide) 10).2.1
    one15 (by simpa only [h1510] using odd15) low16
    (by simpa only [p.coefficient1610,h1610,Nat.add_zero] using even16)
    one17 (by simpa only [p.correlated.2.2.1] using odd17)
  exact ⟨p,step14,selected.1,upper15,h1510,h1610,selected.2⟩

structure FourteenMiddleProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenTemporalProfile A L H
  third : Query22ThirdLapPartialProfile.PartialProfile A L
  early : ShiftedEarlyProfile A L H
  inlet197 : L 19 7=0
  inlet196 : L 19 6=0
  high198 : H 19 8=0
  coefficient207 : A 20 7=9
  high207 : H 20 7=0
  coefficient208 : A 20 8=11+L 19 8
  inlet207 : L 20 7=1
  coefficient217 : A 21 7=1+L 19 8
  inlet217 : L 21 7=1
  high216 : H 21 6=1
  high217 : H 21 7=0
  coefficient227 : A 22 7=4+2*L 19 8
  inlet226 : L 22 6=0
  high226 : H 22 6=0
  high227 : H 22 7=0
  coefficient236 : A 23 6=6+2*L 19 8
  seam_bit : L 19 8=L 26 4
  range218 : 9≤A 21 8 ∧ A 21 8≤18

/-- The M14 middle seam forces the row21 low bit, but preserves both
values of the equal row19 and third-lap seam bits. -/
private theorem fourteen_middle_seam_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (early : ShiftedEarlyProfile A L H)
    (p : FourteenTemporalProfile A L H) : FourteenMiddleProfile A L H := by
  have a198 : A 19 8=5 := p.original.correlated.2.2.2.2.1
  have bit198 := (r.bounds 19 (by decide) 8).2.1
  have low197 : L 19 7=(A 19 8+L 19 8)/10 :=
    r.low 19 (by decide) 7 (by decide) (by decide)
  have l197 : L 19 7=0 := by omega
  have low196 : L 19 6=(A 19 7+L 19 7)/10 :=
    r.low 19 (by decide) 6 (by decide) (by decide)
  have l196 : L 19 6=0 := by
    simpa only [early.coefficient197,l197] using low196
  have high198 : H 19 8=(A 19 8+H 19 7)/10 :=
    r.high 19 (by decide) 8 (by decide) (by decide)
  have h198 : H 19 8=0 := by
    simpa only [a198,early.high197] using high198
  have odd196 : A 20 6=(A 19 6+L 19 6)%10+(A 19 6+H 19 5)%10 :=
    r.odd 19 (by decide) (by decide) 6 (by decide) (by decide)
  have small206 : A 20 6≤1 := by
    rw [early.coefficient196,l196] at odd196
    have bit := (r.bounds 19 (by decide) 5).2.2
    omega
  have high206 : H 20 6=(A 20 6+H 20 5)/10 :=
    r.high 20 (by decide) 6 (by decide) (by decide)
  have h206 : H 20 6=0 := by
    have bit := (r.bounds 20 (by decide) 5).2.2
    omega
  have odd197 : A 20 7=(A 19 7+L 19 7)%10+(A 19 7+H 19 6)%10 :=
    r.odd 19 (by decide) (by decide) 7 (by decide) (by decide)
  have a207 : A 20 7=9 := by
    simpa only [early.coefficient197,l197,early.high196] using odd197
  have high207 : H 20 7=(A 20 7+H 20 6)/10 :=
    r.high 20 (by decide) 7 (by decide) (by decide)
  have h207 : H 20 7=0 := by simpa only [a207,h206] using high207
  have odd198 : A 20 8=(A 19 8+L 19 8)%10+(A 19 8+H 19 7)%10 :=
    r.odd 19 (by decide) (by decide) 8 (by decide) (by decide)
  have rem198 : (5+L 19 8)%10=5+L 19 8 := Nat.mod_eq_of_lt (by omega)
  have form208 : A 20 8=11+L 19 8 := by
    rw [a198,early.high197,rem198] at odd198
    omega
  have bit208 := (r.bounds 20 (by decide) 8).2.1
  have low207 : L 20 7=(A 20 8+L 20 8)/10 :=
    r.low 20 (by decide) 7 (by decide) (by decide)
  have l207 : L 20 7=1 := by omega
  have even207 : A 21 7=(A 20 7+L 20 7)%10+(A 20 8+H 20 7)%10 :=
    r.even 20 (by decide) (by decide) 7 (by decide) (by decide)
  have nineOne : (9+1 : Nat)%10=0 := by decide
  simp only [a207,l207,h207,nineOne,Nat.zero_add,Nat.add_zero] at even207
  have rem208 : A 20 8%10+10=A 20 8 := by omega
  have form217 : A 21 7=1+L 19 8 := by omega
  have high216 : H 21 6=(A 21 6+H 21 5)/10 :=
    r.high 21 (by decide) 6 (by decide) (by decide)
  have h216 : H 21 6=1 := by
    have a := early.coefficient216
    have bit := (r.bounds 21 (by decide) 5).2.2
    omega
  have high217 : H 21 7=(A 21 7+H 21 6)/10 :=
    r.high 21 (by decide) 7 (by decide) (by decide)
  have h217 : H 21 7=0 := by omega
  have bit217 := (r.bounds 21 (by decide) 7).2.1
  have lowSmall : A 21 7+L 21 7<10 := by omega
  have highSmall : A 21 7+1<10 := by omega
  have odd217 : A 22 7=(A 21 7+L 21 7)%10+(A 21 7+H 21 6)%10 :=
    r.odd 21 (by decide) (by decide) 7 (by decide) (by decide)
  rw [h216,Nat.mod_eq_of_lt lowSmall,Nat.mod_eq_of_lt highSmall] at odd217
  have form227 : A 22 7=3+2*L 19 8+L 21 7 := by omega
  have bit227 := (r.bounds 22 (by decide) 7).2.1
  have low226 : L 22 6=(A 22 7+L 22 7)/10 :=
    r.low 22 (by decide) 6 (by decide) (by decide)
  have l226 : L 22 6=0 := by omega
  have high226 : H 22 6=(A 22 6+H 22 5)/10 :=
    r.high 22 (by decide) 6 (by decide) (by decide)
  have h226 : H 22 6=0 := by
    have a := early.coefficient226
    have bit := (r.bounds 22 (by decide) 5).2.2
    omega
  have high227 : H 22 7=(A 22 7+H 22 6)/10 :=
    r.high 22 (by decide) 7 (by decide) (by decide)
  have h227 : H 22 7=0 := by omega
  have even226 : A 23 6=(A 22 6+L 22 6)%10+(A 22 7+H 22 6)%10 :=
    r.even 22 (by decide) (by decide) 6 (by decide) (by decide)
  have small227 : A 22 7<10 := by omega
  simp only [early.coefficient226,l226,h226,Nat.add_zero,Nat.mod_eq_of_lt small227] at even226
  change A 23 6=2+A 22 7 at even226
  have seam : A 23 6=6+2*L 26 4 := third.left_seam.2.1
  have selection : L 21 7=1 ∧ L 19 8=L 26 4 := by
    constructor <;> omega
  have a227 : A 22 7=4+2*L 19 8 := by omega
  have a236 : A 23 6=6+2*L 19 8 := by omega
  have low217 : L 21 7=(A 21 8+L 21 8)/10 :=
    r.low 21 (by decide) 7 (by decide) (by decide)
  have range218 : 9≤A 21 8 ∧ A 21 8≤18 := by
    have bound := (r.bounds 21 (by decide) 8).1
    have bit := (r.bounds 21 (by decide) 8).2.1
    constructor <;> omega
  exact ⟨p,third,early,l197,l196,h198,a207,h207,form208,l207,form217,
    selection.1,h216,h217,a227,l226,h226,h227,a236,selection.2,range218⟩

/-- The complete later profile and shifted seam remain visible alongside
the generic middle profile. Its nested prefix retains both zero/nine
fibres and both row12 modes; the row16 next-depth inlet stays free. -/
structure RetainedFourteenMiddleProfile (A L H : Nat → Nat → Nat) : Prop where
  original_later : BothModeNinthProfile A L H
  original_seam : ShiftedBoundarySeam A L H
  first_bit : L 18 7=1
  second_bit : L 18 8=1
  middle : FourteenMiddleProfile A L H

theorem one_one_fourteen_middle_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (later : BothModeNinthProfile A L H) (full : ShiftedBoundarySeam A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (early : ShiftedEarlyProfile A L H)
    (one : L 18 7=1) (second : L 18 8=1) (selected : A 14 11=14) :
    RetainedFourteenMiddleProfile A L H := by
  have correlated : CorrelatedTuple A L H 14 14 1 9 5 := by
    have all := nine_tail_one_one_correlations later.intersection full one second
    rcases all with twelve | sixteen | fourteen | fifteen
    · have other := twelve.1
      omega
    · have other := sixteen.1
      omega
    · exact fourteen
    · have other := fifteen.1
      omega
  have modes : A 12 11=7 ∨ A 12 11=16 := by
    rcases later.modes with low | high
    · have eq := low.2
      exact Or.inl (by omega)
    · have eq := high.2
      exact Or.inr (by omega)
  have next : A 13 11=7 := by
    have step := later.intersection.ports.step13
    have bit := (r.bounds 13 (by decide) 11).2.1
    omega
  have «prefix» := row_twelve_prefix_core r extra twelfth modes next
  have base := fourteen_depth_twelve_core
    extra twelfth later.intersection one second correlated «prefix»
  have temporal := fourteen_temporal_core r extra base
  exact ⟨later,full,one,second,fourteen_middle_seam_core r third early temporal⟩

/-- The original observed35/+13 hypotheses with first seam bit one and
M14 give the generic profile without a row12 low-inlet premise.
All original observed and one-one survivor data are retained. -/
theorem first228_one_first_fourteen_middle
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (fourteen : normalizeCoefficient rotation
      (Fields.column (edge228 Q) (t+14) (c-11))=14) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedOneOneProfile A L H ∧ RetainedFourteenMiddleProfile A L H := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r : Rules A L H := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have extra : Query22ShiftedTenthBoundary.Boundary A L H :=
    Query22ShiftedTenthBoundary.fields_eleventh_boundary
      E laws rotation t c (Nat.le_refl _) hc heven
      (by intro u hu hv; have bound := ho u hu hv; omega)
  have twelfth : TwelfthBoundary A L H :=
    fields_twelfth_boundary E laws rotation t c (Nat.le_refl _) hc heven ho
  change L 18 7=1 at one
  change A 14 11=14 at fourteen
  have profiles := observed_one_one_profile r extra values inlets
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    RetainedOneOneProfile A L H ∧ RetainedFourteenMiddleProfile A L H
  rcases profiles.2.original.branches with nine | seven
  · have later := nine.original.later
    have full := profiles.2.original.seam
    by_cases zero : L 18 8=0
    · have coefficients := nine_tail_one_zero_coefficient r later.intersection full one zero
      rcases coefficients with twelve | thirteen | seventeen <;> omega
    · have second : L 18 8=1 := by
        have bit := (r.bounds 18 (by decide) 8).2.1
        omega
      have third :=
        Query22ThirdLapPartialProfile.third_lap_partial_profile r.base values inlets
      have early := shifted_early_profile r values inlets
      exact ⟨profiles.1,profiles.2,
        one_one_fourteen_middle_core r extra twelfth later full third early one second fourteen⟩
  · have zero : L 18 7=0 := seven.later.original.2.2.2.2.2.1
    omega

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam.one_one_fourteen_middle_core
#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam.first228_one_first_fourteen_middle
end UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam
