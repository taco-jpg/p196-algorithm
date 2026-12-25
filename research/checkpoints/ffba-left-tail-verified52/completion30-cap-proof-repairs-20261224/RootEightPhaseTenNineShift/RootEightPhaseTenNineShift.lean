import P196.N152CarrySeparation.NeutralRunInverse
import P196.N152CarrySeparation.SevenFrameLiteralBridge

/-! A complete shifted word cannot have reverse inlet1 outlet0 when
its source has the genuine zero reverse outlet at the z-dependent inlet.
The finite induction retains the terminal digit in every suffix. -/
namespace UniformCapLeftTailDynamics.PhaseTenNineShift
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def nineShift (D : List Nat) (z : Nat) : List Nat :=
  List.zipWith (·+·)
    (digits D 1++[(z+exitCarry D 1)%10])
    (9::(digits D.reverse ((z+1)/10)).reverse)

private theorem nineShift_cons_nine
    (C : List Nat) (z : Nat)
    (hC : exitCarry C.reverse ((z+1)/10)=0) :
    nineShift (9::C) z=9::nineShift C z := by
  have hhi : (digits (9::C).reverse ((z+1)/10)).reverse=
      9::(digits C.reverse ((z+1)/10)).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      hC,Nat.add_zero,Nat.reduceMod]
  simp only [nineShift,digits,exitCarry,List.cons_append,hhi,
    List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
    Nat.zero_add]

/-- The original source and shifted target cannot both have the stated
zero reverse outlets. No output-bound or nonempty-source premise is
needed; the complete terminal handles the empty source. -/
theorem nineShift_no_reverse_zero
    (D : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hD : bounded D)
    (hDr : exitCarry D.reverse ((z+1)/10)=0) :
    exitCarry (nineShift D z).reverse 1≠0 := by
  revert hD hDr
  induction D with
  | nil =>
    intro hD hDr
    rcases hz with rfl|rfl
    · simp [nineShift,digits,exitCarry]
    · simp [exitCarry] at hDr
  | cons b C ih =>
    intro hD hDr hzero
    have hC : bounded C := by
      intro x hx
      exact hD x (List.mem_cons_of_mem b hx)
    have hsource : (b+exitCarry C.reverse ((z+1)/10))/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hDr
    let F := List.zipWith (·+·)
      (digits C ((b+1)/10)++[(z+exitCarry C ((b+1)/10))%10])
      (digits (b::C).reverse ((z+1)/10)).reverse
    have hfront : nineShift (b::C) z=((b+1)%10+9)::F := by
      simp only [nineShift,digits,exitCarry,List.cons_append,
        List.zipWith_cons_cons,F]
    have htarget :
        ((b+1)%10+9+exitCarry F.reverse 1)/10=0 := by
      simpa only [hfront,List.reverse_cons,exit_append,exitCarry] using hzero
    have hbUpper : b≤9 := by omega
    have hmod : (b+1)%10=0 := by omega
    have hb9 : b=9 := by omega
    have hCzero : exitCarry C.reverse ((z+1)/10)=0 := by omega
    subst b
    have hremaining :
        (9+exitCarry (nineShift C z).reverse 1)/10=0 := by
      simpa only [nineShift_cons_nine C z hCzero,
        List.reverse_cons,exit_append,exitCarry] using hzero
    have htargetC : exitCarry (nineShift C z).reverse 1=0 := by omega
    exact (ih hC hCzero) htargetC

#print axioms nineShift_no_reverse_zero
end UniformCapLeftTailDynamics.PhaseTenNineShift
