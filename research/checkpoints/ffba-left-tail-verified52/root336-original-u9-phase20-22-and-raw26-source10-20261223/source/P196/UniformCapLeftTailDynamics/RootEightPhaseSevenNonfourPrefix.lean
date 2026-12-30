import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveSameWordPredecessor

/-! A general physical-prefix guard for V=U++[4]. A final selected
coefficient different from4 forces the entire selected prefix inside U.
The accepted phase7 take transport is reused.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open PhaseThreeFiveSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSevenNonfourPrefix

theorem phase7_prefix_nonfour
    (U V P T : List Nat) (a : Nat)
    (hV : V=U++[4]) (hWord : V=P++a::T) (ha : a≠4) :
    (8::U).take (P.length+2)=8::(P++[a]) := by
  have hTne : T≠[] := by
    intro he
    have hEnd : V.reverse.headD 0=4 := by
      rw [hV,List.reverse_append]
      rfl
    have hBad : a=4 := by
      simpa only [hWord,he,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,List.headD_cons] using hEnd
    exact ha hBad
  have hTLength : T.length≠0 := by
    intro he
    exact hTne (List.length_eq_zero.mp he)
  have hLength : (P.length+1)+1≤V.length := by
    rw [hWord]
    simp only [List.length_append,List.length_cons]
    omega
  have hTake : (P++a::T).take (P.length+1)=P++[a] := by
    induction P with
    | nil => rfl
    | cons p P ih =>
      change p::((P++a::T).take (P.length+1))=p::(P++[a])
      exact congrArg (List.cons p) ih
  calc
    (8::U).take (P.length+2)=8::V.take (P.length+1) := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        phase7_take_from_terminal_four U V (P.length+1) hV hLength
    _=8::(P++[a]) := by rw [hWord,hTake]

#print axioms phase7_prefix_nonfour
end PhaseSevenNonfourPrefix
end UniformCapLeftTailDynamics
