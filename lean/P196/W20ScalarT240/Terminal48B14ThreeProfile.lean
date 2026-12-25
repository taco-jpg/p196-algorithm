import P196.W20ScalarT240.Terminal48B14SevenProfile
import P196.W20ScalarT240.Terminal43FourCut
import P196.W20ScalarT240.Terminal43SixCut
import P196.W20ScalarT240.Terminal43TwelveCuts

/-! Minimal composition of the seven-profile theorem with A1,A3,E,F cuts.
All same-row arithmetic is reused. SOURCE ONLY: all new imports and this
consumer await compilation, official replay and axiom audit.
No cap witness or global P196 conclusion is claimed. -/
namespace W20ScalarT240.Terminal48B14ThreeProfile
open ExceptionalPrefix JointChargeSupport
open Terminal48B14FiveProfile Terminal48B14SevenProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def ThreeFifthChoices (a x t y c : Nat) : Prop :=
  (a=14 ∧ x=10 ∧ ((t=2 ∧ y=9 ∧ c=1) ∨ (t=6 ∧ y=11 ∧ c=1))) ∨
  (a=14 ∧ x=15 ∧ t=2 ∧ y=9 ∧ c=0)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn


/-- B14 leaves precisely these three necessary actual43 fifth/carry alternatives.
The remaining cases are not asserted to be realizable. -/
theorem caps_phase48_b_fourteen_three_fifth_choices
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14]) :
    ThreeFifthChoices ((rows.getD (b+43) []).getD 2 0)
      ((rows.getD (b+43) []).getD 3 0) ((rows.getD (b+45) []).getD 3 0)
      ((rows.getD (b+43) []).getD 4 0)
      (highCarry (b+43) (rows.getD (b+43) []) 5) := by
  let Q := rows.getD (b+43) []
  let a := Q.getD 2 0
  let x := Q.getD 3 0
  let t := (rows.getD (b+45) []).getD 3 0
  let y := Q.getD 4 0
  let c := highCarry (b+43) Q 5
  change ThreeFifthChoices a x t y c
  have seven := caps_phase48_b_fourteen_seven_fifth_choices width rows hc b hb h48
  change SevenFifthChoices a x t y c at seven
  have header : Q.take 2=[11,12] := by
    have profile := caps_phase48_b_fourteen_five_profile width rows hc b hb h48
    rcases profile with h | h | h | h | h
    all_goals
      have hh := congrArg (fun P : List Nat => P.take 2) h.1
      simpa only [List.take_take] using hh
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+43) (by omega)).source_length
  have hprefix (A X Y : Nat) (ha : a=A) (hx : x=X) (hy : y=Y) :
      Q.take 5=[11,12,A,X,Y] := by
    rw [take_succ_getD Q 4 (by omega),take_succ_getD Q 3 (by omega),
      take_succ_getD Q 2 (by omega),header]
    change [11,12,a,x,y]=[11,12,A,X,Y]
    rw [ha,hx,hy]
  unfold SevenFifthChoices at seven
  unfold ThreeFifthChoices
  rcases seven with ⟨ha,hx,hA⟩ | hB | hC | hE | hF
  · rcases hA with ⟨ht,hy,hcin⟩ | ⟨ht,hy,hcin⟩
    · exact False.elim (Terminal43FourCut.caps_phase48_b_fourteen_ten_five_four_one_excluded
        width rows hc b hb h48 (hprefix 10 5 4 ha hx hy) hcin ht)
    · exact False.elim (Terminal43SixCut.caps_phase48_b_fourteen_ten_five_six_one_excluded
        width rows hc b hb h48 (hprefix 10 5 6 ha hx hy) hcin)
  · exact Or.inl hB
  · exact Or.inr hC
  · obtain ⟨ha,hx,ht,hy,hcin⟩ := hE
    exact False.elim (Terminal43TwelveCuts.caps_phase48_b_fourteen_e_excluded
      width rows hc b hb h48 (hprefix 10 7 7 ha hx hy) hcin ht)
  · obtain ⟨ha,hx,ht,hy,hcin⟩ := hF
    exact False.elim (Terminal43TwelveCuts.caps_phase48_b_fourteen_f_excluded
      width rows hc b hb h48 (hprefix 14 12 12 ha hx hy) hcin ht)

#print axioms caps_phase48_b_fourteen_three_fifth_choices
end W20ScalarT240.Terminal48B14ThreeProfile
