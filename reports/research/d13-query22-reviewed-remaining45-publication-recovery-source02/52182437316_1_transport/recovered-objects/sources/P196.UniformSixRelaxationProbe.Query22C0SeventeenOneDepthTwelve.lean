import P196.UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor
import P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroExcluded

/-! Necessary depth-twelve and third-lap restrictions on the same M17
physical branch. Every earlier successor profile is retained. The two
remaining tails are necessary conditions, not claimed realizations. -/
namespace UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0LowModeResidueProfile
open Query22C0LowModeSeventeenOneSuccessor Query22C0TwelveDepthTwelve
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def ThreeInitialFibres (A L : Nat → Nat → Nat) : Prop :=
  (A 15 11=9 ∧ L 15 11=1 ∧ A 16 11=0 ∧ L 16 10=0 ∧ A 17 10=4) ∨
  (A 15 11=11 ∧ L 15 11=0 ∧ A 16 11=3 ∧ L 16 10=0 ∧ A 17 10=7) ∨
  (A 15 11=11 ∧ L 15 11=1 ∧ A 16 11=4 ∧ L 16 10=0 ∧ A 17 10=8)

structure DepthTwelveProfile (A L H : Nat → Nat → Nat) : Prop where
  original : SeventeenOneSuccessorProfile A L H
  twelfth_pair : (L 12 11=0 ∧ A 12 12=1) ∨ (L 12 11=1 ∧ A 12 12=10)
  inlet1312 : L 13 12=1
  high1311 : H 13 11=0
  inlet1411 : L 14 11=0
  early_rows :
    (A 13 12=10 ∧ A 14 12=1 ∧ A 15 11=9) ∨
    (A 13 12=11 ∧ A 14 12=3 ∧ A 15 11=11)
  seven : SevenSeamSuccessor A L H
  initial : ThreeInitialFibres A L

private theorem early_depth_twelve_arithmetic
    (a b z m k n w : Nat)
    (ha : a≤11) (hb : b≤1) (hm : m≤1) (hw : w≤1)
    (hin : 1=(a+b)/10)
    (hz : z=(a+b)%10+a%10)
    (hk : k=(z+m)/10)
    (hn : n=(17+k)%10+(z+1)%10)
    (hout : 1=(n+w)/10) :
    (n=9 ∨ n=10 ∨ n=11) ∧
      ((n=9 ∨ n=11) → b=1 ∧ k=0 ∧
        ((a=10 ∧ z=1 ∧ n=9) ∨ (a=11 ∧ z=3 ∧ n=11))) := by
  have aCases : a=9 ∨ a=10 ∨ a=11 := by omega
  have bCases : b=0 ∨ b=1 := by omega
  constructor
  · rcases aCases with rfl | rfl | rfl <;>
      rcases bCases with rfl | rfl <;> omega
  · intro choice
    rcases aCases with rfl | rfl | rfl <;>
      rcases bCases with rfl | rfl <;>
      rcases choice with rfl | rfl <;> omega

/-- The actual extra depth removes the eight seam and all but three
initial fibres; no new carry selection is imposed on the caller. -/
theorem depth_twelve_seam_selection {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (p : SeventeenOneSuccessorProfile A L H) :
    DepthTwelveProfile A L H := by
  have early := p.original.one_zero p.anchors.second_bit
  have c1311 : A 13 11=8 := early.1
  have l1311 : L 13 11=1 := early.2.1
  have low12 : L 12 11=(A 12 12+L 12 12)/10 := twelfth.low10 12 (by decide)
  have bit1212 := (r.bounds 12 (by decide) 12).2.1
  have pair12 : (L 12 11=0 ∧ A 12 12=1) ∨ (L 12 11=1 ∧ A 12 12=10) := by
    have choice := early.2.2
    unfold UnitResidue at choice
    rcases choice with ⟨zero,one|eleven⟩ | ⟨one,zero|ten⟩
    · exact Or.inl ⟨zero,one⟩
    · omega
    · omega
    · exact Or.inr ⟨one,ten⟩
  have even12 : A 13 12=(A 12 12+L 12 12)%10+(A 12 13+H 12 12)%10 :=
    twelfth.even11 12 (by decide) (by decide)
  have bound1312 : A 13 12≤11 := by
    rcases pair12 with left | right
    · rw [left.2] at even12
      omega
    · rw [right.2] at even12
      omega
  have bit1310 := (r.bounds 13 (by decide) 10).2.2
  have high1311 : H 13 11=(A 13 11+H 13 10)/10 := extra.high11 13 (by decide)
  rw [c1311] at high1311
  have h1311 : H 13 11=0 := by omega
  have low13 : L 13 11=(A 13 12+L 13 12)/10 := twelfth.low10 13 (by decide)
  rw [l1311] at low13
  have bit1312 := (r.bounds 13 (by decide) 12).2.1
  have odd13 : A 14 12=(A 13 12+L 13 12)%10+(A 13 12+H 13 11)%10 :=
    twelfth.odd11 13 (by decide) (by decide)
  rw [h1311,Nat.add_zero] at odd13
  have low14 : L 14 11=(A 14 12+L 14 12)/10 := twelfth.low10 14 (by decide)
  have bit1412 := (r.bounds 14 (by decide) 12).2.1
  have even14 : A 15 11=(A 14 11+L 14 11)%10+(A 14 12+H 14 11)%10 :=
    extra.even11 14 (by decide) (by decide)
  rw [p.selected,p.anchors.high1411] at even14
  have low15 : L 15 10=(A 15 11+L 15 11)/10 := extra.low10 15 (by decide)
  rw [p.fifteenth_one] at low15
  have bit1511 := (r.bounds 15 (by decide) 11).2.1
  have arithmetic := early_depth_twelve_arithmetic
    (A 13 12) (L 13 12) (A 14 12) (L 14 12) (L 14 11) (A 15 11) (L 15 11)
    bound1312 bit1312 bit1412 bit1511 low13 odd13 low14 even14 low15
  have range : A 15 11=9 ∨ A 15 11=10 ∨ A 15 11=11 := arithmetic.1
  have seven : SevenSeamSuccessor A L H := by
    rcases p.branches with seven | eight
    · exact seven
    · have initial := eight.initial
      unfold EightInitialFibres at initial
      rcases initial with left | right <;> omega
  have initial : ThreeInitialFibres A L := by
    have old := seven.initial
    unfold SevenInitialFibres at old
    unfold ThreeInitialFibres
    rcases old with three | four | seven | eight | nine <;> omega
  have choices : A 15 11=9 ∨ A 15 11=11 := by
    rcases initial with first | second | third <;> omega
  have forced : L 13 12=1 ∧ L 14 11=0 ∧
      ((A 13 12=10 ∧ A 14 12=1 ∧ A 15 11=9) ∨
       (A 13 12=11 ∧ A 14 12=3 ∧ A 15 11=11)) := by
    exact arithmetic.2 choices
  exact ⟨p,pair12,forced.1,h1311,forced.2.1,forced.2.2,seven,initial⟩

/-- The q=11 seven-seam tail conflicts with the third observed lap.
This uses no depth-twelve law; its earlier outer coefficient is kept. -/
theorem eleven_tail_contradiction {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (p : SeventeenOneSuccessorProfile A L H)
    (seven : SevenSeamSuccessor A L H) (eleven : A 19 9=11) : False := by
  have tail : A 20 9=2+L 19 9 ∧ A 21 8=8+H 19 7+L 19 9 ∧
      H 19 7+L 19 9+L 21 8≤1 ∧
      ((A 18 10=9 ∧ L 18 10=0) ∨ A 18 10=18) := by
    rcases seven.tail with nine | ten | last
    · omega
    · omega
    · rcases last with ⟨_,next,_,coefficient,small,branches,at_nine⟩
      refine ⟨next,coefficient,small,?_⟩
      rcases branches with first | second | third
      · exact Or.inl ⟨first.2.2.1,at_nine first.2.2.1⟩
      · exact Or.inl ⟨second.2.2.1,at_nine second.2.2.1⟩
      · exact Or.inr third.2.2.1
  have c217 : A 21 7=6 := seven.seam.2.2.2.2
  have l217 := p.anchors.inlet217
  have b216 := (r.bounds 21 (by decide) 6).2.2
  have b226 := (r.bounds 22 (by decide) 6).2.2
  have b228 := (r.bounds 22 (by decide) 8).2.1
  have b235 := (r.bounds 23 (by decide) 5).2.2
  have b237 := (r.bounds 23 (by decide) 7).2.1
  have b245 := (r.bounds 24 (by decide) 5).2.2
  have b247 := (r.bounds 24 (by decide) 7).2.1
  have b254 := (r.bounds 25 (by decide) 4).2.2
  have b256 := (r.bounds 25 (by decide) 6).2.1
  have b264 := (r.bounds 26 (by decide) 4).2.2
  have b266 := (r.bounds 26 (by decide) 6).2.1
  have leftbit := third.left_bit_bounds.1
  have rightbit := third.left_bit_bounds.2
  have ordered := third.ordered_left_bits
  have c246 := third.left_seam.1
  have c236 := third.left_seam.2.1
  have l236 := third.left_seam.2.2
  have c255 := third.left_fifth.1
  have l255 := third.left_fifth.2.1
  have c265 := third.left_fifth.2.2.1
  have c275 := third.left_fifth.2.2.2.1
  have high21 : H 21 7=(A 21 7+H 21 6)/10 :=
    r.high 21 (by decide) 7 (by decide) (by decide)
  have h217 : H 21 7=0 := by rw [c217] at high21; omega
  have odd217 : A 22 7=(A 21 7+L 21 7)%10+(A 21 7+H 21 6)%10 :=
    r.odd 21 (by decide) (by decide) 7 (by decide) (by decide)
  have a227 : A 22 7=12+H 21 6 := by rw [c217,l217] at odd217; omega
  have odd218 : A 22 8=(A 21 8+L 21 8)%10+(A 21 8+H 21 7)%10 :=
    r.odd 21 (by decide) (by decide) 8 (by decide) (by decide)
  rw [h217] at odd218
  have a228 : A 22 8=2*A 21 8+L 21 8 := by omega
  have high22 : H 22 7=(A 22 7+H 22 6)/10 :=
    r.high 22 (by decide) 7 (by decide) (by decide)
  have h227 : H 22 7=1 := by omega
  have low22 : L 22 7=(A 22 8+L 22 8)/10 :=
    r.low 22 (by decide) 7 (by decide) (by decide)
  have l227 : L 22 7=1 := by omega
  have even22 : A 23 7=(A 22 7+L 22 7)%10+(A 22 8+H 22 7)%10 :=
    r.even 22 (by decide) (by decide) 7 (by decide) (by decide)
  rw [l227,h227] at even22
  have a237 : A 23 7+6=2*A 21 8+H 21 6+L 21 8 := by omega
  have range237 : 10≤A 23 7 ∧ A 23 7≤13 := by constructor <;> omega
  have low23 : L 23 6=(A 23 7+L 23 7)/10 :=
    r.low 23 (by decide) 6 (by decide) (by decide)
  have left_one : L 26 4=1 := by omega
  have right_one : L 28 4=1 := by omega
  have high23 : H 23 6=(A 23 6+H 23 5)/10 :=
    r.high 23 (by decide) 6 (by decide) (by decide)
  have h236 : H 23 6=0 := by omega
  have odd23 : A 24 7=(A 23 7+L 23 7)%10+(A 23 7+H 23 6)%10 :=
    r.odd 23 (by decide) (by decide) 7 (by decide) (by decide)
  rw [h236] at odd23
  have a247 : A 24 7+20=2*A 23 7+L 23 7 := by omega
  have bound247 : A 24 7≤7 := by omega
  have low24 : L 24 6=(A 24 7+L 24 7)/10 :=
    r.low 24 (by decide) 6 (by decide) (by decide)
  have l246 : L 24 6=0 := by omega
  have high24 : H 24 6=(A 24 6+H 24 5)/10 :=
    r.high 24 (by decide) 6 (by decide) (by decide)
  have h246 : H 24 6=1 := by omega
  have even24 : A 25 6=(A 24 6+L 24 6)%10+(A 24 7+H 24 6)%10 :=
    r.even 24 (by decide) (by decide) 6 (by decide) (by decide)
  rw [l246,h246] at even24
  have a256 : A 25 6=8+A 24 7 := by omega
  have low25 : L 25 5=(A 25 6+L 25 6)/10 :=
    r.low 25 (by decide) 5 (by decide) (by decide)
  have small25 : A 25 6+L 25 6≤9 := by omega
  have high25 : H 25 5=(A 25 5+H 25 4)/10 :=
    r.high 25 (by decide) 5 (by decide) (by decide)
  have h255 : H 25 5=0 := by omega
  have odd25 : A 26 6=(A 25 6+L 25 6)%10+(A 25 6+H 25 5)%10 :=
    r.odd 25 (by decide) (by decide) 6 (by decide) (by decide)
  rw [h255] at odd25
  have a266 : A 26 6=2*A 25 6+L 25 6 := by omega
  have low26 : L 26 5=(A 26 6+L 26 6)/10 :=
    r.low 26 (by decide) 5 (by decide) (by decide)
  have l265 : L 26 5=1 := by omega
  have high26 : H 26 5=(A 26 5+H 26 4)/10 :=
    r.high 26 (by decide) 5 (by decide) (by decide)
  have h265 : H 26 5=1 := by omega
  have even26 : A 27 5=(A 26 5+L 26 5)%10+(A 26 6+H 26 5)%10 :=
    r.even 26 (by decide) (by decide) 5 (by decide) (by decide)
  rw [l265,h265] at even26
  have a266_eighteen : A 26 6=18 := by omega
  have a247_one : A 24 7=1 := by omega
  have a237_ten : A 23 7=10 := by omega
  have a218_eight : A 21 8=8 := by omega
  have l218_zero : L 21 8=0 := by omega
  have l199_zero : L 19 9=0 := by omega
  have a209_two : A 20 9=2 := by omega
  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have even18 : A 19 10=(A 18 10+L 18 10)%10+(A 18 11+H 18 10)%10 :=
    r.even 18 (by decide) (by decide) 10 (by decide) (by decide)
  have lower1910 : 8≤A 19 10 := by
    rcases tail.2.2.2 with nine | eighteen
    · rw [nine.1,nine.2] at even18
      omega
    · rw [eighteen] at even18
      omega
  have low19 : L 19 9=(A 19 10+L 19 10)/10 :=
    r.low 19 (by decide) 9 (by decide) (by decide)
  rw [l199_zero] at low19
  have high19 : H 19 9=(A 19 9+H 19 8)/10 :=
    r.high 19 (by decide) 9 (by decide) (by decide)
  have h199 : H 19 9=1 := by
    simpa only [eleven,p.anchors.high198] using high19
  have odd19 : A 20 10=(A 19 10+L 19 10)%10+(A 19 10+H 19 9)%10 :=
    r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)
  rw [h199] at odd19
  have low20 : L 20 9=(A 20 10+L 20 10)/10 :=
    r.low 20 (by decide) 9 (by decide) (by decide)
  have bit2010 := (r.bounds 20 (by decide) 10).2.1
  have high20 : H 20 9=(A 20 9+H 20 8)/10 :=
    r.high 20 (by decide) 9 (by decide) (by decide)
  have h209 : H 20 9=0 := by
    simpa only [a209_two,p.anchors.high208] using high20
  have even20 : A 21 9=(A 20 9+L 20 9)%10+(A 20 10+H 20 9)%10 :=
    r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
  rw [a209_two,h209] at even20
  have low21 : L 21 8=(A 21 9+L 21 9)/10 :=
    r.low 21 (by decide) 8 (by decide) (by decide)
  rw [l218_zero] at low21
  by_cases nine : A 19 10=9
  · have l1910 : L 19 10=0 := by omega
    have a2010 : A 20 10=9 := by simpa only [nine,l1910] using odd19
    omega
  · have eight : A 19 10=8 := by omega
    have a2010 : A 20 10=17+L 19 10 := by rw [eight] at odd19; omega
    have l209 : L 20 9=1 := by omega
    omega

def TwoTails (A L H : Nat → Nat → Nat) : Prop :=
  (L 15 11=0 ∧ A 16 11=3 ∧ L 16 10=0 ∧ A 17 10=7 ∧ L 17 10=1 ∧
    A 18 10=16 ∧ L 18 9=1 ∧ A 19 9=9 ∧ L 19 9=1 ∧ A 20 9=9 ∧
    L 20 8=L 20 9 ∧ A 21 8=5+H 19 7+L 20 9) ∨
  (L 15 11=1 ∧ A 16 11=4 ∧ L 16 10=0 ∧ A 17 10=8 ∧ L 17 10=0 ∧
    A 18 10=17 ∧ L 18 9=1 ∧ A 19 9=10 ∧ A 20 9=L 19 9 ∧
    L 20 8=0 ∧ A 21 8=6+H 19 7+L 19 9)

structure TwoTailProfile (A L H : Nat → Nat → Nat) : Prop where
  original : DepthTwelveProfile A L H
  coefficient1312 : A 13 12=11
  coefficient1412 : A 14 12=3
  coefficient1511 : A 15 11=11
  tails : TwoTails A L H

/-- Combine the two restrictions without dropping any earlier profile. -/
theorem two_tail_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (p : SeventeenOneSuccessorProfile A L H) : TwoTailProfile A L H := by
  have original := depth_twelve_seam_selection r extra twelfth p
  have no_eleven : A 19 9≠11 := by
    intro eleven
    exact eleven_tail_contradiction r third p original.seven eleven
  have tails : TwoTails A L H := by
    have initial := original.initial
    rcases original.seven.tail with nine | ten | eleven
    · rcases nine with ⟨q,j,k,carry,coefficient,branches⟩
      rcases branches with small | large
      · rcases initial with first | second | third <;> omega
      · apply Or.inl
        rcases initial with first | second | third <;> omega
    · rcases ten with ⟨q,k,carry,coefficient,branches⟩
      rcases branches with small | large
      · rcases initial with first | second | third <;> omega
      · apply Or.inr
        rcases initial with first | second | third <;> omega
    · exact False.elim (no_eleven eleven.1)
  have coefficient1511 : A 15 11=11 := by
    have initial := original.initial
    rcases tails with nine | ten <;> rcases initial with first | second | third <;> omega
  have early : A 13 12=11 ∧ A 14 12=3 := by
    rcases original.early_rows with nine | eleven <;> omega
  exact ⟨original,early.1,early.2,coefficient1511,tails⟩

/-- The physical M17 caller does not choose its fifteenth carry. The
previous same-array contradiction supplies that choice before both
necessary tails are attached, under the unchanged origin margin. -/
theorem first228_m17_two_tails
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (low : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+12) (c-10))=0)
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (seventeen : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+14) (c-11))=17) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedSeventeenOneProfile A L H ∧ TwoTailProfile A L H := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    RetainedSeventeenOneProfile A L H ∧ TwoTailProfile A L H
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r : Rules A L H := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have extra : Query22ShiftedTenthBoundary.Boundary A L H :=
    Query22ShiftedTenthBoundary.fields_eleventh_boundary
      E laws rotation t c (Nat.le_refl _) hc heven
      (by intro u hu hv; have bound := ho u hu hv; omega)
  have twelfth : TwelfthBoundary A L H := fields_twelfth_boundary
    E laws rotation t c (Nat.le_refl _) hc heven ho
  obtain ⟨observed,original⟩ := observed_low_mode_seventeen_one_profile r extra values inlets
  have fifteenth : L 15 10=1 :=
    Query22C0SeventeenZeroExcluded.first228_m17_fifteenth_one
      Q hQ rotation t c hc heven ho values inlets low one seventeen
  have selected := original.seventeen_one low one seventeen fifteenth
  have third : Query22ThirdLapPartialProfile.PartialProfile A L :=
    Query22ThirdLapPartialProfile.third_lap_partial_profile r.base values inlets
  exact ⟨observed,original,two_tail_profile r extra twelfth third selected⟩

#print axioms UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve.depth_twelve_seam_selection
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve.eleven_tail_contradiction
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve.two_tail_profile
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve.first228_m17_two_tails
end UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve
