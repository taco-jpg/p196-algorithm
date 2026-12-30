import P196.UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineDeepHistory
import P196.UniformSixRelaxationProbe.StationaryEvenZeroOrigin

/-! The actual zero/zero row at time31 forces enough origin clearance
to read the next inward field. The original h41 seven-block caller and
the selected six history are unchanged. -/
namespace UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineSixLateFourReturn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open StationarySparseReference (Window)
open StationarySignal (Letter signal)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 250000

private abbrev A := (savedNineFour A)
private abbrev L := (savedNineFour L)
private abbrev H := (savedNineFour H)
private abbrev P := (savedNineFour P)
private abbrev J := (savedNineFour J)
private abbrev physical_bounds := (savedNineFour physical_bounds)
private abbrev previous_bounds := (savedNineFour previous_bounds)
private abbrev read_previous := (savedNineFour read_previous)
private abbrev clear_previous := (savedNineFour clear_previous)
private abbrev high_small := (savedNineFour high_small)
private abbrev high_large := (savedNineFour high_large)
private abbrev even_step := (savedNineFour even_step)
private abbrev odd_step := (savedNineFour odd_step)
private abbrev odd_previous := (savedNineFour odd_previous)
private abbrev even_next_margin := (savedNineFour even_next_margin)
private abbrev original_odd_phase := (savedNineFour original_odd_phase)
private abbrev even_after := (savedNineFour even_after)
private abbrev odd_after := (savedNineFour odd_after)

private theorem inward_high (Q : Nat → List Nat) (hq : First228 Q)
    (b K i d : Nat) (width : K+4<(Q 0).length) (positive : 0<d)
    (margin : origin (b+i)+d≤K) :
    H Q b K i d=(A Q b K i d+H Q b K i (d-1))/10 := by
  have laws:=First228Fields.first228_column_laws Q hq (b+i+1)
  have eq : H Q b K i d=(A Q b K i d+
      Fields.high (edge228 Q) (b+i) (K-d+1))/10 :=
    Physical.high_step _ laws (b+i) (K-d) (by omega) (by omega) (by omega)
  have index : K-d+1=K-(d-1) := by omega
  simpa only [index] using eq


private theorem actual_late_four
    (Q : Nat → List Nat) (hq : First228 Q) (b K : Nat)
    (phase : b%2=1) (width : K+4<(Q 0).length)
    (clear30 : origin (b+30)+4≤K) (clear31 : origin (b+31)+2≤K)
    (y30 : A Q b K 30 3=9) (z30 : A Q b K 30 2=11)
    (p30 : A Q b K 30 4=10) (previous31 : P Q b K 31 2=0) :
    origin (b+31)+4≤K ∧ origin (b+32)+4≤K ∧
    A Q b K 31 3=0 ∧ L Q b K 31 3=0 ∧
    A Q b K 31 4=L Q b K 30 4+1 ∧
    A Q b K 32 3=A Q b K 31 4 := by
  have even31 : (b+31)%2=0 := even_after b 31 phase (by decide)
  have different : P Q b K 31 2≠(edge228 Q (b+31)).U.getD 19 0 := by
    have outer:=StationaryMixedSixteenDeeperReturn.outer_last_even_values Q (b+31) even31
    rcases outer with one | four | thirteen <;> omega
  have three31 : origin (b+31)+3≤K :=
    clear_previous Q b K 31 2 clear31 different
  have actualY31 : P Q b K 31 2=A Q b K 31 3 :=
    (read_previous Q b K 31 2 three31).1
  have zeroY31 : A Q b K 31 3=0 := actualY31.symm.trans previous31
  have highZ30 : H Q b K 30 2=1 :=
    high_large Q hq b K 30 2 width (by omega)
      (by change 10≤A Q b K 30 2; rw [z30]; decide)
  have highY30 : H Q b K 30 3=1 := by
    simpa only [y30,highZ30] using
      inward_high Q hq b K 30 3 width (by decide) (by omega)
  have readP30 : P Q b K 30 3=A Q b K 30 4 ∧
      J Q b K 30 3=L Q b K 30 4 :=
    read_previous Q b K 30 3 clear30
  have previousP31 : P Q b K 31 3=L Q b K 30 4+1 := by
    have step : P Q b K 31 3=(P Q b K 30 3+J Q b K 30 3)%10+
        (P Q b K 30 3+H Q b K 30 3)%10 :=
      odd_previous Q hq b K 30 3 width (odd_after b 30 phase (by decide))
        (by omega) three31
    rw [readP30.1,readP30.2,p30,highY30] at step
    have bit : L Q b K 30 4≤1 := (physical_bounds Q hq b K 30 4).2.1
    have residue : (10+L Q b K 30 4)%10=L Q b K 30 4 := by omega
    simpa only [residue] using step
  have smallP31 : P Q b K 31 3≤2 := by
    have bit : L Q b K 30 4≤1 := (physical_bounds Q hq b K 30 4).2.1
    omega
  have zeroLowY31 : L Q b K 31 3=0 := by
    have spec:=previous_bounds Q hq b K 31 3 width
    have pinBound : J Q b K 31 3≤1 := spec.2.1
    have carry : L Q b K 31 3=(P Q b K 31 3+J Q b K 31 3)/10 := spec.2.2
    omega
  have four31 : origin (b+31)+4≤K := by
    have strict:=StationaryEvenZeroOrigin.first228_even_zero_interior Q hq (b+31) (K-3)
      even31 (by omega) (by omega) zeroY31 zeroLowY31
    omega
  have four32 : origin (b+32)+4≤K :=
    even_next_margin b K 31 4 even31 four31
  have readP31 : P Q b K 31 3=A Q b K 31 4 :=
    (read_previous Q b K 31 3 four31).1
  have actualP31 : A Q b K 31 4=L Q b K 30 4+1 :=
    readP31.symm.trans previousP31
  have highY31 : H Q b K 31 3=0 :=
    high_small Q hq b K 31 3 width three31
      (by change A Q b K 31 3≤8; rw [zeroY31]; decide)
  have actualY32 : A Q b K 32 3=A Q b K 31 4 := by
    have step : A Q b K 32 3=(A Q b K 31 3+L Q b K 31 3)%10+
        (P Q b K 31 3+H Q b K 31 3)%10 :=
      even_step Q hq b K 31 3 width even31 three31 (by omega)
    rw [zeroY31,zeroLowY31,highY31,readP31] at step
    have bound : A Q b K 31 4≤2 := by rw [←readP31]; exact smallP31
    have residue : (A Q b K 31 4+0)%10=A Q b K 31 4 := by
      simpa only [Nat.add_zero] using Nat.mod_eq_of_lt (show A Q b K 31 4<10 by omega)
    simpa only [residue] using step
  exact ⟨four31,four32,zeroY31,zeroLowY31,actualP31,actualY32⟩

theorem letter_one_two_one_two_one_two_one_seventeen_nine_six_late_four_return
    {Q : Nat → List Nat} {s n K : Nat}
    (h : Window Q s n K) (t : Nat)
    (hp : (s+t)%6=1) (hr : t+41≤n+1)
    (word1 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+j.val) (K+2)=signal (1 : Letter) j.val)
    (word2 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+6+j.val) (K+2)=signal (2 : Letter) j.val)
    (word3 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+12+j.val) (K+2)=signal (1 : Letter) j.val)
    (word4 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+18+j.val) (K+2)=signal (2 : Letter) j.val)
    (word5 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+24+j.val) (K+2)=signal (1 : Letter) j.val)
    (word6 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+30+j.val) (K+2)=signal (2 : Letter) j.val)
    (word7 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+36+j.val) (K+2)=signal (1 : Letter) j.val)
    (eleven : Fields.column (edge228 Q) (s+t+22) K=11) :
    Fields.column (edge228 Q) (s+t+28) (K-2)=17 →
    Fields.column (edge228 Q) (s+t+30) (K-3)=9 →
    Fields.column (edge228 Q) (s+t+24) (K-7)=6 →
    origin (s+t+31)+4≤K ∧ origin (s+t+32)+4≤K ∧
    Fields.column (edge228 Q) (s+t+31) (K-3)=0 ∧
    Fields.inlet (edge228 Q) (s+t+31) (K-3)=0 ∧
    Fields.column (edge228 Q) (s+t+31) (K-4)=
      Fields.inlet (edge228 Q) (s+t+30) (K-4)+1 ∧
    Fields.column (edge228 Q) (s+t+32) (K-3)=
      Fields.column (edge228 Q) (s+t+31) (K-4) := by
  intro seventeen nine six
  have deep:=StationaryMixedSevenSeventeenNineDeepHistory.letter_one_two_one_two_one_two_one_seventeen_nine_deep_history
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen nine
  have p30 : A Q (s+t) K 30 4=10 := by
    rcases deep.2 with first | second
    · rcases first with ⟨_s24,_s26,_lowS26,_s27,_r28,_lr28,p30,_rest⟩
      exact p30
    · rcases second with ⟨_s24,_r28,alternatives⟩
      rcases alternatives with first | second | third | fourth
      · have wrong : (6 : Nat)=5 := six.symm.trans first.1
        cases wrong
      · have wrong : (6 : Nat)=5 := six.symm.trans second.1
        cases wrong
      · have wrong : (6 : Nat)=3 := six.symm.trans third.1
        cases wrong
      · have wrong : (6 : Nat)=7 := six.symm.trans fourth.1
        cases wrong
  have inward:=StationaryMixedSevenSeventeenInwardReturn.letter_one_two_one_two_one_two_one_seventeen_inward_return
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
  have previous31 : P Q (s+t) K 31 2=0 := by
    rcases inward.2 with small | large
    · rcases small.2.2.2.1 with four | five | sixValue
      · have wrong : (9 : Nat)=4 := nine.symm.trans four
        cases wrong
      · have wrong : (9 : Nat)=5 := nine.symm.trans five
        cases wrong
      · have wrong : (9 : Nat)=6 := nine.symm.trans sixValue
        cases wrong
    · have relation : P Q (s+t) K 31 2+19=
          2*A Q (s+t) K 30 3+L Q (s+t) K 30 3 := large.2.2.2.1
      have value : A Q (s+t) K 30 3=9 := nine
      have bit : L Q (s+t) K 30 3≤1 := (physical_bounds Q h.cap (s+t) K 30 3).2.1
      rw [value] at relation
      omega
  have positive:=StationaryMixedSevenSeventeenPositiveReturn.letter_one_two_one_two_one_two_one_seventeen_positive_return
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
  have z30 : A Q (s+t) K 30 2=11 := positive.2.2.2.2.1
  have clearance:=StationaryMixedSevenSeventeenOriginClearance.letter_one_two_one_two_one_two_one_seventeen_four_margin_thirty
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
  have room31 : origin (s+t+31)+2≤K := by
    simpa only [Nat.add_assoc] using h.margin (t+31) (by omega)
  exact actual_late_four Q h.cap (s+t) K (original_odd_phase s t hp)
    h.width clearance.2 room31 nine z30 p30 previous31

#print axioms letter_one_two_one_two_one_two_one_seventeen_nine_six_late_four_return
end UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineSixLateFourReturn
