import P196.W20ScalarT240.Terminal48B14FifthProfile
import P196.W20ScalarT240.Terminal43NineCut

/-! Minimal consumer of the source-reviewed eight-case profile and original
nine-tail exclusion. No finite predecessor algebra is repeated.
SOURCE ONLY: every new dependency, compilation, official replay and axiom
audit remains pending. This is a necessary profile, not a cap witness. -/
namespace W20ScalarT240.Terminal48B14SevenProfile
open ExceptionalPrefix JointChargeSupport
open Terminal48B14FiveProfile Terminal48B14FifthProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def SevenFifthChoices (a x t y c : Nat) : Prop :=
  (a=10 ∧ x=5 ∧ ((t=2 ∧ y=4 ∧ c=1) ∨ (t=6 ∧ y=6 ∧ c=1))) ∨
  (a=14 ∧ x=10 ∧ ((t=2 ∧ y=9 ∧ c=1) ∨ (t=6 ∧ y=11 ∧ c=1))) ∨
  (a=14 ∧ x=15 ∧ t=2 ∧ y=9 ∧ c=0) ∨
  (a=10 ∧ x=7 ∧ t=12 ∧ y=7 ∧ c=1) ∨
  (a=14 ∧ x=12 ∧ t=12 ∧ y=12 ∧ c=1)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

/-- Seven necessary cases retain the actual original43 fifth suffix carry.
The excluded eighth case violates the existing whole-tail obstruction on42. -/
theorem caps_phase48_b_fourteen_seven_fifth_choices
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14]) :
    SevenFifthChoices ((rows.getD (b+43) []).getD 2 0)
      ((rows.getD (b+43) []).getD 3 0) ((rows.getD (b+45) []).getD 3 0)
      ((rows.getD (b+43) []).getD 4 0)
      (highCarry (b+43) (rows.getD (b+43) []) 5) := by
  let Q := rows.getD (b+43) []
  let a := Q.getD 2 0
  let x := Q.getD 3 0
  let t := (rows.getD (b+45) []).getD 3 0
  let y := Q.getD 4 0
  let c := highCarry (b+43) Q 5
  change SevenFifthChoices a x t y c
  have eight := caps_phase48_b_fourteen_fifth_choices width rows hc b hb h48
  change FifthChoices a x t y c at eight
  have excluded : a=10 → x=5 → y=2 → c=0 → False := by
    intro ha hx hy hc0
    have profile := caps_phase48_b_fourteen_five_profile width rows hc b hb h48
    have header : Q.take 2=[11,12] := by
      rcases profile with h | h | h | h | h
      all_goals
        have hh := congrArg (fun P : List Nat => P.take 2) h.1
        simpa only [List.take_take] using hh
    have hw5 := caps_width_five width rows hc
    have hlen : Q.length=width :=
      (caps_head_data width rows hc (b+43) (by omega)).source_length
    have hprefix : Q.take 5=[11,12,10,5,2] := by
      rw [take_succ_getD Q 4 (by omega),take_succ_getD Q 3 (by omega),
        take_succ_getD Q 2 (by omega),header]
      change [11,12,a,x,y]=[11,12,10,5,2]
      rw [ha,hx,hy]
    exact Terminal43NineCut.caps_phase43_ten_five_two_zero_inlet_excluded
      width rows hc b hb hprefix hc0
  unfold FifthChoices at eight
  unfold SevenFifthChoices
  rcases eight with ⟨ha,hx,hcase⟩ | hB | hC | hE | hF
  · refine Or.inl ⟨ha,hx,?_⟩
    rcases hcase with htwo | ⟨ht,hchoice⟩
    · exact Or.inl htwo
    · rcases hchoice with ⟨hy,hc0⟩ | hsix
      · exact False.elim (excluded ha hx hy hc0)
      · exact Or.inr ⟨ht,hsix⟩
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr (Or.inl hC))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hE)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hF)))

#print axioms caps_phase48_b_fourteen_seven_fifth_choices
end W20ScalarT240.Terminal48B14SevenProfile
