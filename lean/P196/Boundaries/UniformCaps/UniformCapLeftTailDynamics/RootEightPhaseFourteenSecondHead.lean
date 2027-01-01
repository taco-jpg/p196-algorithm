import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix

/-! The second output cell of the complete phase14 word bounds the head
of the SAME tail B after the actual leading11 is removed. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenSecondHead
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem phase14_second_head_bound (U B : List Nat)
    (hU : bounded U) (hB : B≠[])
    (hu : U.headD 0=4 ∨ U.headD 0=13)
    (hmap : phase14Prefix U=(11::B)++[16]) :
    B.headD 0≤14 ∧ (B.headD 0=14 → U.headD 0=4) := by
  cases U with
  | nil => simp at hu
  | cons u R =>
    have huv : u=4 ∨ u=13 := by
      simpa only [List.headD_cons] using hu
    cases R with
    | nil =>
      have hlen : 2=B.length+2 := by
        simpa [phase14Prefix,digits,exitCarry,Nat.add_assoc,
          Nat.add_comm,Nat.add_left_comm] using congrArg List.length hmap
      have hzero : B.length=0 := by omega
      exact False.elim (hB (List.length_eq_zero_iff.mp hzero))
    | cons r T =>
      have hR : bounded (r::T) := by
        intro x hx
        exact hU x (by simp [hx])
      have hd := exit_bound (r::T).reverse 0 (by decide) (by
        intro x hx
        exact hR x (by simpa only [List.mem_reverse] using hx))
      have hhi :
          (digits (u::r::T).reverse 0).reverse=
            (u+exitCarry (r::T).reverse 0)%10::
              (digits (r::T).reverse 0).reverse := by
        simp only [List.reverse_cons,digits_append,digits,
          List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.singleton_append]
      have hBhead : (B++[16]).headD 0=B.headD 0 := by
        cases B with
        | nil => exact False.elim (hB rfl)
        | cons b C => rfl
      have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
      change (phase14Prefix (u::r::T)).tail.headD 0=
        (B++[16]).headD 0 at hh
      rw [hBhead] at hh
      have he :
          (r+u/10)%10+(u+exitCarry (r::T).reverse 0)%10=B.headD 0 := by
        simpa only [phase14Prefix,hhi,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
          Nat.add_zero] using hh
      rcases huv with h4|h13
      · subst u
        have hm : (4+exitCarry (r::T).reverse 0)%10=
            4+exitCarry (r::T).reverse 0 := Nat.mod_eq_of_lt (by omega)
        have hr : r%10≤9 := by omega
        rw [show (4:Nat)/10=0 by decide,Nat.add_zero,hm] at he
        refine ⟨by omega,?_⟩
        intro _
        rfl
      · subst u
        have hm : (13+exitCarry (r::T).reverse 0)%10=
            3+exitCarry (r::T).reverse 0 := by omega
        have hr : (r+1)%10≤9 := by omega
        rw [show (13:Nat)/10=1 by decide,hm] at he
        refine ⟨by omega,?_⟩
        intro h14
        exact False.elim (by omega)

#print axioms phase14_second_head_bound
end UniformCapLeftTailDynamics.PhaseFourteenSecondHead
