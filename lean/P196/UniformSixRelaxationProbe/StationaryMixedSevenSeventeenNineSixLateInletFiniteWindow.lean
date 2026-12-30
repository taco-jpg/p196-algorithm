import P196.UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineSixLateFourReturn
import P196.UniformSixRelaxationProbe.StationaryOneTenTail

/-! The zero late inlet forces an incompatible head of the final actual letter1.
The original seven observed blocks and h41 are retained. The longer right room
is derived only from the negation of the finite conclusion. -/
namespace UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineSixLateInletFiniteWindow
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open StationarySparseReference (Window)
open StationarySignal (Letter signal)
open StationaryTripleCycle (lowWCarry)
open FinitePhysicalTripleProjection (actualRow)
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
private abbrev original_odd_phase := (savedNineFour original_odd_phase)
private abbrev even_after := (savedNineFour even_after)
private abbrev odd_after := (savedNineFour odd_after)

private theorem small_quotient (v j : Nat) (small : v≤8) (bit : j≤1) :
    (v+j)/10=0 := by omega

private theorem one_odd (j : Nat) (bit : j≤1) :
    (1+j)%10+(1+0)%10=2+j := by omega

private theorem twelve_odd (j : Nat) (bit : j≤1) :
    (12+j)%10+(12+1)%10=5+j := by omega

private theorem four_even (v j : Nat) (small : v≤6) (bit : j≤1) :
    (4+(v+j)/10)%10+v%10=4+v := by omega

private theorem last_ten (v w : Nat) (upper : v≤6)
    (eqn : w=4+v) (selected : w=10 ∨ w=12) : w=10 ∧ v=6 := by
  rcases selected with ten | twelve
  · exact ⟨ten,by omega⟩
  · omega

private theorem eight_nine_carry (z ell : Nat)
    (lower : 8≤z) (upper : z≤9) (bit : ell≤1)
    (carry : (z+ell)/10=1) : z=9 ∧ ell=1 := by omega

private theorem actual_zero_late
    (Q : Nat → List Nat) (hq : First228 Q) (b K : Nat)
    (phase : b%2=1) (width : K+4<(Q 0).length)
    (margin : ∀ i≤36, origin (b+i)+2≤K)
    (four32 : origin (b+32)+4≤K)
    (y32 : A Q b K 32 3=1)
    (z32 : A Q b K 32 2=3)
    (v32 : A Q b K 32 1=7) (v33 : A Q b K 33 1=15)
    (w34 : A Q b K 34 0=11) (w35 : A Q b K 35 0=4)
    (last : A Q b K 36 0=10 ∨ A Q b K 36 0=12) :
    A Q b K 36 0=10 ∧ A Q b K 35 1=6 ∧ A Q b K 36 1=6 := by
  have lb (i d : Nat) : L Q b K i d≤1 := (physical_bounds Q hq b K i d).2.1
  have low (i d : Nat) (inside : origin (b+i)+(d+1)≤K) :
      L Q b K i d=(A Q b K i (d+1)+L Q b K i (d+1))/10 := by
    have read:=read_previous Q b K i d inside
    have eqn : L Q b K i d=(P Q b K i d+J Q b K i d)/10 :=
      (previous_bounds Q hq b K i d width).2.2
    simpa only [read.1,read.2] using eqn
  have hz32 : H Q b K 32 2=0 :=
    high_small Q hq b K 32 2 width (margin 32 (by decide))
      (by change A Q b K 32 2≤8; rw [z32]; decide)
  have readY32 : P Q b K 32 2=A Q b K 32 3 ∧
      J Q b K 32 2=L Q b K 32 3 := read_previous Q b K 32 2 (by omega)
  have wallY33 : P Q b K 33 2=2+L Q b K 32 3 := by
    have eqn : P Q b K 33 2=(P Q b K 32 2+J Q b K 32 2)%10+
        (P Q b K 32 2+H Q b K 32 2)%10 :=
      odd_previous Q hq b K 32 2 width (odd_after b 32 phase (by decide))
        (margin 32 (by decide)) (margin 33 (by decide))
    rw [readY32.1,readY32.2,y32,hz32] at eqn
    exact eqn.trans (one_odd _ (lb 32 3))
  have wallRange : 2≤P Q b K 33 2 ∧ P Q b K 33 2≤3 := by
    rw [wallY33]
    have bit:=lb 32 3
    omega
  have three33 : origin (b+33)+3≤K :=
    clear_previous Q b K 33 2 (margin 33 (by decide)) (by
      have outer:=StationaryMixedSixteenDeeperReturn.outer_last_even_values
        Q (b+33) (even_after b 33 phase (by decide))
      intro same
      change P Q b K 33 2=(edge228 Q (b+33)).U.getD 19 0 at same
      rw [←same] at outer
      rcases outer with one | four | thirteen <;> omega)
  have readY33 : P Q b K 33 2=A Q b K 33 3 :=
    (read_previous Q b K 33 2 three33).1
  have y33Range : 2≤A Q b K 33 3 ∧ A Q b K 33 3≤3 := by
    rw [←readY33]
    exact wallRange
  have lz32 : L Q b K 32 2=0 := by
    have eqn:=low 32 2 (by omega)
    rw [y32] at eqn
    exact eqn.trans (small_quotient 1 _ (by decide) (lb 32 3))
  have hv32 : H Q b K 32 1=0 :=
    high_small Q hq b K 32 1 width
      (by have m:=margin 32 (by decide); omega)
      (by change A Q b K 32 1≤8; rw [v32]; decide)
  have z33 : A Q b K 33 2=6 := by
    have eqn : A Q b K 33 2=(A Q b K 32 2+L Q b K 32 2)%10+
        (A Q b K 32 2+H Q b K 32 1)%10 :=
      odd_step Q hq b K 32 2 width (odd_after b 32 phase (by decide))
        (by decide) (margin 32 (by decide)) (margin 33 (by decide))
    simpa only [z32,lz32,hv32] using eqn
  have lz33 : L Q b K 33 2=0 := by
    have eqn:=low 33 2 three33
    exact eqn.trans (small_quotient _ _ (by omega) (lb 33 3))
  have hz33 : H Q b K 33 2=0 :=
    high_small Q hq b K 33 2 width (margin 33 (by decide))
      (by change A Q b K 33 2≤8; rw [z33]; decide)
  have z34eq : A Q b K 34 2=6+A Q b K 33 3 := by
    have eqn : A Q b K 34 2=(A Q b K 33 2+L Q b K 33 2)%10+
        (P Q b K 33 2+H Q b K 33 2)%10 :=
      even_step Q hq b K 33 2 width (even_after b 33 phase (by decide))
        (margin 33 (by decide)) (margin 34 (by decide))
    rw [z33,lz33,hz33,readY33,Nat.add_zero] at eqn
    have rem : A Q b K 33 3%10=A Q b K 33 3 :=
      Nat.mod_eq_of_lt (by omega)
    simpa only [rem] using eqn
  have z34Range : 8≤A Q b K 34 2 ∧ A Q b K 34 2≤9 := by omega
  have lv33 : L Q b K 33 1=0 := by
    have eqn:=low 33 1 (margin 33 (by decide))
    rw [z33] at eqn
    exact eqn.trans (small_quotient 6 _ (by decide) (lb 33 2))
  have hv33 : H Q b K 33 1=1 :=
    high_large Q hq b K 33 1 width
      (by have m:=margin 33 (by decide); omega)
      (by change 10≤A Q b K 33 1; rw [v33]; decide)
  have readZ33 : P Q b K 33 1=A Q b K 33 2 :=
    (read_previous Q b K 33 1 (margin 33 (by decide))).1
  have v34 : A Q b K 34 1=12 := by
    have eqn : A Q b K 34 1=(A Q b K 33 1+L Q b K 33 1)%10+
        (P Q b K 33 1+H Q b K 33 1)%10 :=
      even_step Q hq b K 33 1 width (even_after b 33 phase (by decide))
        (by have m:=margin 33 (by decide); omega)
        (by have m:=margin 34 (by decide); omega)
    simpa only [v33,lv33,readZ33,z33,hv33] using eqn
  have hw34 : H Q b K 34 0=1 :=
    high_large Q hq b K 34 0 width
      (by have m:=margin 34 (by decide); omega)
      (by change 10≤A Q b K 34 0; rw [w34]; decide)
  have v35eq : A Q b K 35 1=5+L Q b K 34 1 := by
    have eqn : A Q b K 35 1=(A Q b K 34 1+L Q b K 34 1)%10+
        (A Q b K 34 1+H Q b K 34 0)%10 :=
      odd_step Q hq b K 34 1 width (odd_after b 34 phase (by decide))
        (by decide)
        (by have m:=margin 34 (by decide); omega)
        (by have m:=margin 35 (by decide); omega)
    rw [v34,hw34] at eqn
    exact eqn.trans (twelve_odd _ (lb 34 1))
  have v35Upper : A Q b K 35 1≤6 := by
    have bit:=lb 34 1
    omega
  have hw35 : H Q b K 35 0=0 :=
    high_small Q hq b K 35 0 width
      (by have m:=margin 35 (by decide); omega)
      (by change A Q b K 35 0≤8; rw [w35]; decide)
  have readV35 : P Q b K 35 0=A Q b K 35 1 :=
    (read_previous Q b K 35 0 (by have m:=margin 35 (by decide); omega)).1
  have w36eq : A Q b K 36 0=4+A Q b K 35 1 := by
    have eqn : A Q b K 36 0=(A Q b K 35 0+L Q b K 35 0)%10+
        (P Q b K 35 0+H Q b K 35 0)%10 :=
      even_step Q hq b K 35 0 width (even_after b 35 phase (by decide))
        (by have m:=margin 35 (by decide); omega)
        (by have m:=margin 36 (by decide); omega)
    have lw35:=low 35 0 (by have m:=margin 35 (by decide); omega)
    rw [w35,lw35,readV35,hw35,Nat.add_zero] at eqn
    exact eqn.trans (four_even _ _ v35Upper (lb 35 1))
  have selected:=last_ten _ _ v35Upper w36eq last
  have lv34 : L Q b K 34 1=1 := by omega
  have z34 := eight_nine_carry _ _ z34Range.1 z34Range.2 (lb 34 2) (by
    have eqn:=low 34 1 (margin 34 (by decide))
    exact eqn.symm.trans lv34)
  have hv34 : H Q b K 34 1=1 :=
    high_large Q hq b K 34 1 width
      (by have m:=margin 34 (by decide); omega)
      (by change 10≤A Q b K 34 1; rw [v34]; decide)
  have z35 : A Q b K 35 2=0 := by
    have eqn : A Q b K 35 2=(A Q b K 34 2+L Q b K 34 2)%10+
        (A Q b K 34 2+H Q b K 34 1)%10 :=
      odd_step Q hq b K 34 2 width (odd_after b 34 phase (by decide))
        (by decide) (margin 34 (by decide)) (margin 35 (by decide))
    simpa only [z34.1,z34.2,hv34] using eqn
  have lv35 : L Q b K 35 1=0 := by
    have eqn:=low 35 1 (margin 35 (by decide))
    rw [z35] at eqn
    exact eqn.trans (small_quotient 0 _ (by decide) (lb 35 2))
  have hv35 : H Q b K 35 1=0 :=
    high_small Q hq b K 35 1 width
      (by have m:=margin 35 (by decide); omega)
      (by change A Q b K 35 1≤8; rw [selected.2]; decide)
  have readZ35 : P Q b K 35 1=A Q b K 35 2 :=
    (read_previous Q b K 35 1 (margin 35 (by decide))).1
  have v36 : A Q b K 36 1=6 := by
    have eqn : A Q b K 36 1=(A Q b K 35 1+L Q b K 35 1)%10+
        (P Q b K 35 1+H Q b K 35 1)%10 :=
      even_step Q hq b K 35 1 width (even_after b 35 phase (by decide))
        (by have m:=margin 35 (by decide); omega)
        (by have m:=margin 36 (by decide); omega)
    simpa only [selected.2,lv35,readZ35,z35,hv35] using eqn
  exact ⟨selected.1,selected.2,v36⟩

/-- The selected six history has a positive late inlet unless the original
right-reference Window ends by t+43. No eighth observed block is required. -/
theorem letter_one_two_one_two_one_two_one_seventeen_nine_six_late_inlet_or_finite_window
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
    (Fields.inlet (edge228 Q) (s+t+30) (K-4)=1 ∨ n≤t+43) := by
  intro seventeen nine six
  by_cases positive : Fields.inlet (edge228 Q) (s+t+30) (K-4)=1
  · exact Or.inl positive
  · apply Or.inr
    apply Classical.byContradiction
    intro notFinite
    have longer : t+44≤n := by omega
    have bit : L Q (s+t) K 30 4≤1 := (physical_bounds Q h.cap (s+t) K 30 4).2.1
    have zero : L Q (s+t) K 30 4=0 := by
      change ¬L Q (s+t) K 30 4=1 at positive
      omega
    have lateFour:=StationaryMixedSevenSeventeenNineSixLateFourReturn.letter_one_two_one_two_one_two_one_seventeen_nine_six_late_four_return
      h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen nine six
    rcases lateFour with ⟨_four31,four32,_y31,_ly31,p31,y32eq⟩
    have actualP31 : A Q (s+t) K 31 4=1 := by
      have eqn : A Q (s+t) K 31 4=L Q (s+t) K 30 4+1 := p31
      simpa only [zero] using eqn
    have y32 : A Q (s+t) K 32 3=1 := by
      have eqn : A Q (s+t) K 32 3=A Q (s+t) K 31 4 := y32eq
      exact eqn.trans actualP31
    have inward:=StationaryMixedSevenSeventeenInwardReturn.letter_one_two_one_two_one_two_one_seventeen_inward_return
      h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
    have chosen : A Q (s+t) K 34 0=11 ∧ A Q (s+t) K 32 2=3 := by
      rcases inward.2 with smallEnd | largeEnd
      · have alternatives:=smallEnd.2.2.2.1
        rcases alternatives with four | five | sixValue <;> omega
      · rcases largeEnd with ⟨head,_low,values,_previous,_lastValue⟩
        refine ⟨head,?_⟩
        change Fields.column (edge228 Q) (s+t+32) (K-2)=3
        rcases values with ⟨_values,carry⟩ | ⟨wrong,_carry⟩ <;> omega
    have basePositive:=StationaryMixedSevenSeventeenPositiveReturn.letter_one_two_one_two_one_two_one_seventeen_positive_return
      h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven seventeen
    have middle : A Q (s+t) K 32 1=7 ∧ A Q (s+t) K 33 1=15 := by
      rcases basePositive.2.2.2.2.2.2.2.2.2.2 with smallEnd | largeEnd
      · have wrong : A Q (s+t) K 34 0=9 := smallEnd.2.2.2.2.1
        omega
      · exact ⟨largeEnd.2.2.1,largeEnd.2.2.2.1⟩
    have finalBlocks:=(savedSevenFinalBlocks) h t hp hr word5 word6 word7
    have finalValues : A Q (s+t) K 35 0=4 ∧
        (A Q (s+t) K 36 0=10 ∨ A Q (s+t) K 36 0=12) := by
      rcases finalBlocks.2 with smallEnd | largeEnd
      · have wrong : A Q (s+t) K 34 0=9 := smallEnd.1
        omega
      · exact largeEnd.2
    have margin (i : Nat) (hi : i≤36) : origin (s+t+i)+2≤K := by
      simpa only [Nat.add_assoc] using h.margin (t+i) (by omega)
    have actual:=actual_zero_late Q h.cap (s+t) K (original_odd_phase s t hp)
      h.width margin four32 y32 chosen.2 middle.1 middle.2 chosen.1
      finalValues.1 finalValues.2
    have lastOne : ∀ j : Fin 6,
        Fields.column (edge228 Q) (s+(t+24)+12+j.val) (K+2)=signal (1 : Letter) j.val := by
      intro j
      have time : s+(t+24)+12+j.val=s+t+36+j.val := by omega
      simpa only [time] using word7 j
    have middleTwo : ∀ j : Fin 6,
        Fields.column (edge228 Q) (s+(t+24)+6+j.val) (K+2)=signal (2 : Letter) j.val := by
      intro j
      have time : s+(t+24)+6+j.val=s+t+30+j.val := by omega
      simpa only [time] using word6 j
    have firstOne : ∀ j : Fin 6,
        Fields.column (edge228 Q) (s+(t+24)+j.val) (K+2)=signal (1 : Letter) j.val := by
      intro j
      have time : s+(t+24)+j.val=s+t+24+j.val := by omega
      simpa only [time] using word5 j
    have time36a : s+(t+24)+12=s+t+36 := by omega
    have time37a : s+(t+24)+13=s+t+37 := by omega
    have time38a : s+(t+24)+14=s+t+38 := by omega
    have lastCases:=StationaryMixedTripleFourCases.letter_one_two_one_late_four_cases
      h (t+24) (by omega) (by omega) firstOne middleTwo lastOne
    simp only [time36a,time37a,time38a] at lastCases
    have required : Fields.column (edge228 Q) (s+t+36) (K+1)=6 ∧
        Fields.column (edge228 Q) (s+t+37) K=0 ∧
        Fields.column (edge228 Q) (s+t+38) (K+1)=4 := by
      have ten : Fields.column (edge228 Q) (s+t+36) K=10 := actual.1
      rcases lastCases with first | second | third | fourth
      · have wrong:=first.2.1
        omega
      · have wrong:=second.2.1
        omega
      · exact ⟨third.1,third.2.2.2.1,third.2.2.2.2.2⟩
      · have wrong:=fourth.2.1
        omega
    have shiftedOne : StationaryZeroThreeZero.Samples Q s ((t+12)+24) K 1 := by
      intro j
      have time : s+((t+12)+24)+j.val=s+t+36+j.val := by omega
      simpa only [time] using word7 j
    have time35 : s+(t+12)+23=s+t+35 := by omega
    have time36 : s+(t+12)+24=s+t+36 := by omega
    have time37 : s+(t+12)+25=s+t+37 := by omega
    have time38 : s+(t+12)+26=s+t+38 := by omega
    have low36 : lowWCarry (actualRow (edge228 Q) (s+t+36) K)=0 := by
      change (A Q (s+t) K 36 1+L Q (s+t) K 36 1)/10=0
      rw [actual.2.2]
      exact small_quotient 6 _ (by decide) (physical_bounds Q h.cap (s+t) K 36 1).2.1
    have tail:=StationaryOneTenTail.physical_one_ten_tail h (t+12)
      (by omega) (by omega) shiftedOne
      (by simpa only [time35] using actual.2.1)
      (by simpa only [time35] using finalValues.1)
      (by simpa only [time36] using required.1)
      (by simpa only [time36] using actual.1)
      (by simpa only [time36] using low36)
      (by simpa only [time37] using required.2.1)
      (by simpa only [time38] using required.2.2)
    have possibilities : A Q (s+t) K 36 1=7 ∨ A Q (s+t) K 36 1=8 := by
      rcases tail with first | second | third
      · apply Or.inl
        have value : Fields.column (edge228 Q) (s+(t+12)+24) (K-1)=7 := first.1
        simpa only [time36] using value
      · apply Or.inl
        have value : Fields.column (edge228 Q) (s+(t+12)+24) (K-1)=7 := second.1
        simpa only [time36] using value
      · apply Or.inr
        have value : Fields.column (edge228 Q) (s+(t+12)+24) (K-1)=8 := third.1
        simpa only [time36] using value
    rcases possibilities with seven | eight
    · have wrong : (6 : Nat)=7 := actual.2.2.symm.trans seven
      cases wrong
    · have wrong : (6 : Nat)=8 := actual.2.2.symm.trans eight
      cases wrong

#print axioms letter_one_two_one_two_one_two_one_seventeen_nine_six_late_inlet_or_finite_window
end UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineSixLateInletFiniteWindow
