import P196.UniformCapGluing.Core

/-! Exact same-target phase-zero identity for the root-third-fifteen shape.
The complete Accept predicates retain source bounds, both actual exits,
the selected physical pad, both guards, and the full target window.
No statement turns the modified root into a returning cap. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Both source shapes have the same actual exterior ports. The low
normalization exits at zero, while the reverse normalization enters the
same earlier prefix at one. -/
theorem phase0_root_fifteen_merge_ports (P : List Nat) (hp : bounded P) :
    exitCarry (P++[18,9,15,6,2,2,2]) 1=0 ∧
    exitCarry (P++[18,0,6,6,2,2,2]) 1=0 ∧
    exitCarry (P++[18,9,15,6,2,2,2]).reverse 0=exitCarry P.reverse 1 ∧
    exitCarry (P++[18,0,6,6,2,2,2]).reverse 0=exitCarry P.reverse 1 := by
  have ha := exit_bound P 1 (by decide) hp
  have h18 : (18+exitCarry P 1)/10=1 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · simp only [exit_append,exitCarry,h18]
  · simp only [exit_append,exitCarry,h18]
  · simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,exitCarry]
  · simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,exitCarry]

/-- Equality of the complete physical windows, with the genuine selected
high-left pad still present even when the earlier prefix is empty. -/
theorem phase0_root_fifteen_merge_window (P : List Nat) (hp : bounded P) :
    frameWindow (leftFrame (tableFrame 0) 0 2 4)
      (P++[18,9,15,6,2,2,2]) =
    frameWindow (leftFrame (tableFrame 0) 0 2 4)
      (P++[18,0,6,6,2,2,2]) := by
  have ha := exit_bound P 1 (by decide) hp
  have h18 : (18+exitCarry P 1)/10=1 := by omega
  have h18d : (18+exitCarry P 1)%10=8+exitCarry P 1 := by omega
  have hloH : (digits (P++[18,9,15,6,2,2,2]) 1).reverse =
      2::2::2::7::6::0::(8+exitCarry P 1)::(digits P 1).reverse := by
    simp only [digits_append,digits,h18,h18d,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      List.cons_append,List.append_nil]
  have hloL : (digits (P++[18,0,6,6,2,2,2]) 1).reverse =
      2::2::2::6::6::1::(8+exitCarry P 1)::(digits P 1).reverse := by
    simp only [digits_append,digits,h18,h18d,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      List.cons_append,List.append_nil]
  have hhiH : digits (P++[18,9,15,6,2,2,2]).reverse 0 =
      2::2::2::6::5::0::9::digits P.reverse 1 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,digits]
  have hhiL : digits (P++[18,0,6,6,2,2,2]).reverse 0 =
      2::2::2::6::6::0::8::digits P.reverse 1 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,digits]
  have hports := phase0_root_fifteen_merge_ports P hp
  let H := if exitCarry P.reverse 1=0 then (tableFrame 0).highLeft0
    else (tableFrame 0).highLeft1
  have hH : H.length=1 := by
    dsimp only [H]
    split <;> rfl
  have hframeH : frameWindow (leftFrame (tableFrame 0) 0 2 4)
      (P++[18,9,15,6,2,2,2]) =
      window (P++[18,9,15,6,2,2,2]) 1 0 [2] H [] := by
    simp only [frameWindow,leftFrame,ite_self]
    change window (P++[18,9,15,6,2,2,2]) 1 0 [2]
      (if exitCarry (P++[18,9,15,6,2,2,2]).reverse 0=0 then
        (tableFrame 0).highLeft0 else (tableFrame 0).highLeft1) [] = _
    rw [hports.2.2.1]
  have hframeL : frameWindow (leftFrame (tableFrame 0) 0 2 4)
      (P++[18,0,6,6,2,2,2]) =
      window (P++[18,0,6,6,2,2,2]) 1 0 [2] H [] := by
    simp only [frameWindow,leftFrame,ite_self]
    change window (P++[18,0,6,6,2,2,2]) 1 0 [2]
      (if exitCarry (P++[18,0,6,6,2,2,2]).reverse 0=0 then
        (tableFrame 0).highLeft0 else (tableFrame 0).highLeft1) [] = _
    rw [hports.2.2.2]
  rw [hframeH,hframeL]
  have hr : (window (P++[18,9,15,6,2,2,2]) 1 0 [2] H []).reverse =
      (window (P++[18,0,6,6,2,2,2]) 1 0 [2] H []).reverse := by
    unfold window
    rw [List.reverse_zipWith (by
      simp only [List.length_append,digits_length,List.length_reverse,
        List.length_cons,List.length_nil,hH]
      omega)]
    rw [List.reverse_zipWith (by
      simp only [List.length_append,digits_length,List.length_reverse,
        List.length_cons,List.length_nil,hH]
      omega)]
    rw [hhiH,hhiL]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.reverse_reverse,List.singleton_append,
      List.append_nil,List.cons_append,hloH,hloL,
      List.zipWith_cons_cons]
  have he := congrArg List.reverse hr
  simpa only [List.reverse_reverse] using he

/-- Exactly the same full target is accepted from either displayed source.
This is a one-edge equivalence, not a modified returning-cap assertion. -/
theorem phase0_root_fifteen_same_target (P Z : List Nat) :
    Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[18,9,15,6,2,2,2]) Z ↔
    Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[18,0,6,6,2,2,2]) Z := by
  classical
  by_cases hp : bounded P
  · have hH : bounded (P++[18,9,15,6,2,2,2]) := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hp a ha
      · simp only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] at ha
        omega
    have hL : bounded (P++[18,0,6,6,2,2,2]) := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hp a ha
      · simp only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] at ha
        omega
    have hw := phase0_root_fifteen_merge_window P hp
    have hh := phase0_root_fifteen_merge_ports P hp
    unfold Accept
    rw [hw]
    simp only [hH,hL,leftFrame,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,
      ite_self]
  · have hH : ¬bounded (P++[18,9,15,6,2,2,2]) := by
      intro h
      apply hp
      intro a ha
      exact h a (List.mem_append_left _ ha)
    have hL : ¬bounded (P++[18,0,6,6,2,2,2]) := by
      intro h
      apply hp
      intro a ha
      exact h a (List.mem_append_left _ ha)
    simp only [Accept,hH,hL,false_and]

#print axioms phase0_root_fifteen_merge_ports
#print axioms phase0_root_fifteen_merge_window
#print axioms phase0_root_fifteen_same_target
end UniformCapLeftTailDynamics
