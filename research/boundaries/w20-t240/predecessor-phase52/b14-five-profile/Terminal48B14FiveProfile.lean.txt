import P196.W20ScalarT240.Terminal48B14EarlierProfile
import P196.W20ScalarT240.Head9Third43Cut

/-!
A compositional five-case refinement of the shared original43/44/45 profile.
The six-case theorem is reused unchanged. Its [11,12,10,2] branch has
actual45 third7, so the existing45 profile selects [9,7,7,12]; the
three-edge Head9Third43Cut then excludes that same actual43 prefix.
No coordinate arithmetic, prefix enumeration, or normalization proof is repeated.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal48B14FiveProfile
open Terminal48B14EarlierProfile JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- Five necessary alternatives for the same three actual rows and source43 carries. -/
def FiveProfile (Q R S : List Nat) (h3 h4 : Nat) : Prop :=
  EarlierCase Q R S h3 h4 10 5 1 11 3 0 0 ∨
  EarlierCase Q R S h3 h4 14 10 10 2 3 1 1 ∨
  EarlierCase Q R S h3 h4 14 15 10 11 3 1 0 ∨
  EarlierCase Q R S h3 h4 10 7 1 15 7 0 0 ∨
  EarlierCase Q R S h3 h4 14 12 10 6 7 1 1

private theorem third_seven_forces_c
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14])
    (h3 : (rows.getD (b+45) []).take 3=[9,7,7]) :
    (rows.getD (b+45) []).take 4=[9,7,7,12] := by
  have h := Terminal48B14HeadProfile.caps_phase48_b_fourteen_head_nine_profile
    width rows hc b hb h48
  rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
  · exfalso
    have ht := congrArg (fun P : List Nat => P.take 3) h
    have hs : (rows.getD (b+45) []).take 3=[9,7,3] := by
      simpa only [List.take_take] using ht
    have hfalse := h3.symm.trans hs
    simp at hfalse
  · exfalso
    have ht := congrArg (fun P : List Nat => P.take 3) h
    have hs : (rows.getD (b+45) []).take 3=[9,7,3] := by
      simpa only [List.take_take] using ht
    have hfalse := h3.symm.trans hs
    simp at hfalse
  · exact h

/-- B14 retains five shared original43/44/45 cases after the independent
three-edge cut. No case is asserted to extend to a complete cap. -/
theorem caps_phase48_b_fourteen_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14]) :
    FiveProfile (rows.getD (b+43) []) (rows.getD (b+44) [])
      (rows.getD (b+45) [])
      (highCarry (b+43) (rows.getD (b+43) []) 3)
      (highCarry (b+43) (rows.getD (b+43) []) 4) := by
  have h := caps_phase48_b_fourteen_earlier_profile width rows hc b hb h48
  unfold EarlierProfile at h
  unfold FiveProfile
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exfalso
    have h45 := third_seven_forces_c width rows hc b hb h48 h4.2.2.1
    exact (Head9Third43Cut.caps_phase45_c_excludes_phase43_ten_two
      width rows hc b hb h45) h4.1
  · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h6)))

#print axioms caps_phase48_b_fourteen_five_profile
end W20ScalarT240.Terminal48B14FiveProfile
