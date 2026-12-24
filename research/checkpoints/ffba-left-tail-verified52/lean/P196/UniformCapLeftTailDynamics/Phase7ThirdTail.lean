import P196.UniformCapLeftTailDynamics.Pins

/-! The physical phase-seven edge fixes the third target coefficient when
the source cap ends in 2,4 and the two bulk collar coefficients are 4,4. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The fifth cell from the right in the full accepted window is the
third target-cap cell. The carry remains the exit of the actual prefix. -/
theorem phase7_third_tail (P Z : List Nat) (w : Nat)
    (h : Accept (leftFrame (tableFrame 7) 0 4 8)
      (P++[2,4,4,4]) (Z++[w,8,8,8,8])) :
    w=4+exitCarry P (tableFrame 7).lowIn ∧ (w=4 ∨ w=5) := by
  have hp : ∀ x∈P,x≤18 := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have ha : exitCarry P 0≤1 := exit_bound P 0 (by decide) hp
  have h2 : (2+exitCarry P 0)/10=0 := by omega
  have hm : (2+exitCarry P 0)%10=2+exitCarry P 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hlow : (digits (P++[2,4,4,4]) 0).reverse =
      4::4::4::(2+exitCarry P 0)::(digits P 0).reverse := by
    simp [digits_append,digits,h2,hm]
  have hhigh : digits (P++[2,4,4,4]).reverse 0 =
      4::4::4::2::digits P.reverse 0 := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhigh
  have hw : window (P++[2,4,4,4]) 0 0 [4] [] [4] =
      17::(Z++[w,8,8,8,8]) := by
    simpa [frame7_eq,leftFrame,f7,frameWindow] using h.2.2.1
  have hh := congrArg (fun A : List Nat => A.reverse.take 5) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlow,hhigh,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,
    List.cons.injEq] at hh
  have he : w=4+exitCarry P 0 := by omega
  constructor
  · change w=4+exitCarry P 0
    exact he
  · omega

#print axioms phase7_third_tail
end UniformCapLeftTailDynamics
