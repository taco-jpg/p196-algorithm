import P196.Boundaries.UniformCaps.UniformLeftTemporal.Returning

/-! Routine actual-list decomposition helpers shared by the split opening proof.

Resource split of the reconstructed d84e3850 source after a compiler process
ended with signal 9 and no diagnostic. Mathematical statements and proof
bodies are unchanged; former private helpers use OpeningThirdInternal so
separate modules can reuse them. This split still requires Lean compilation
and official replay. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace OpeningThirdInternal

theorem opening_append_tails (P : List Nat) (w z x : Nat) :
    prefix3 (P++[w,z,x])=P ∧
    tail2 (P++[w,z,x])=w ∧
    tail1 (P++[w,z,x])=z ∧
    tail0 (P++[w,z,x])=x := by
  simp [prefix3,tail0,tail1,tail2,List.getLastD_eq_getLast?,
    List.dropLast_append_cons]

theorem opening_split_last (A : List Nat) (h : A≠[]) :
    A=A.dropLast++[A.getLastD 0] := by
  have he := List.dropLast_concat_getLast h
  simpa only [List.getLastD_eq_getLast?,List.getLast?_eq_getLast h,
    Option.getD_some] using he.symm

theorem opening_split_three (A : List Nat) (hlen : 3≤A.length) :
    A=prefix3 A++[tail2 A,tail1 A,tail0 A] := by
  have h0 : A≠[] := by intro h; simp [h] at hlen
  have h1 : A.dropLast≠[] := by
    intro h
    have he := congrArg List.length h
    simp only [List.length_dropLast,List.length_nil] at he
    omega
  have h2 : A.dropLast.dropLast≠[] := by
    intro h
    have he := congrArg List.length h
    simp only [List.length_dropLast,List.length_nil] at he
    omega
  calc
    A=A.dropLast++[A.getLastD 0] := opening_split_last A h0
    _=(A.dropLast.dropLast++[A.dropLast.getLastD 0])++[A.getLastD 0] :=
      congrArg (fun B : List Nat => B++[A.getLastD 0])
        (opening_split_last A.dropLast h1)
    _=((A.dropLast.dropLast.dropLast++[A.dropLast.dropLast.getLastD 0])++
        [A.dropLast.getLastD 0])++[A.getLastD 0] :=
      congrArg (fun B : List Nat => (B++[A.dropLast.getLastD 0])++[A.getLastD 0])
        (opening_split_last A.dropLast.dropLast h2)
    _=prefix3 A++[tail2 A,tail1 A,tail0 A] := by
      simp only [prefix3,tail0,tail1,tail2,List.append_assoc,
        List.cons_append,List.nil_append]

end OpeningThirdInternal

#print axioms OpeningThirdInternal.opening_append_tails
#print axioms OpeningThirdInternal.opening_split_last
#print axioms OpeningThirdInternal.opening_split_three
end UniformCapLeftTailDynamics
