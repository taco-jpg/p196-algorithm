import P196.UniformCapLeftTailDynamics.Pins

/-! A fourth-target constraint for the fixed triple trace at its genuine
227-to-zero edge. The source bulk is10, its reset carry/digit are1/1,
and the target bulk is2. This is a local necessary condition only. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 1000000

/-- Full physical acceptance retains the actual prefix carry. The sixth
reversed output cell is the displayed fourth target-cap coefficient. -/
theorem phase227_fourth_tail (P Z : List Nat) (v : Nat)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[10,12,12,10,10]) (Z++[v,6,6,2,2,2])) :
    v=1+exitCarry P (tableFrame 75).lowIn ∧ (v=1 ∨ v=2) := by
  have hl : (tableFrame 75).lowIn=1 := rfl
  have hH0 : (tableFrame 75).highLeft0=[] := rfl
  have hH1 : (tableFrame 75).highLeft1=[] := rfl
  have hR : (tableFrame 75).highRight0.length=1 := rfl
  have hTR : (tableFrame 75).targetRight=[] := rfl
  have hp : ∀ x∈P,x≤18 := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hp
  have h10 : (10+exitCarry P 1)/10=1 := by omega
  have hm : (10+exitCarry P 1)%10=exitCarry P 1 := by omega
  have hlo : (digits (P++[10,12,12,10,10]) 1).reverse =
      1::1::3::3::exitCarry P 1::(digits P 1).reverse := by
    simp [digits_append,digits,h10,hm]
  have hhi : digits (P++[10,12,12,10,10]).reverse 1 =
      1::1::3::3::1::digits P.reverse 1 := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hw : window (P++[10,12,12,10,10]) 1 1 [1] [] [1] =
      (tableFrame 75).targetLeft ++ (Z++[v,6,6,2,2,2]) := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.append_nil] using h.2.2.1
  have hh := congrArg (fun A : List Nat => A.reverse.take 6) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,
    List.cons.injEq] at hh
  have he : v=1+exitCarry P 1 := by omega
  constructor
  · simpa only [hl] using he
  · omega

#print axioms phase227_fourth_tail
end UniformCapLeftTailDynamics
