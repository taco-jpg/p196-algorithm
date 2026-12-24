import P196.UniformCapGluing.Core

/-! Exact full-word phase-six alignment for the third-eleven branch.
The physical high-left pad is selected by the same complete source.
No source prefix, target prefix, or actual normalization exit is replaced. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The actual phase-six edge exposes one complete shifted prefix. Both
collars and the physical target-right border are retained before cancellation. -/
theorem phase6_zero_prefix_identity (P Q : List Nat)
    (hin : exitCarry P 0=1)
    (h : Accept (leftFrame (tableFrame 6) 0 2 4)
      (P++[9,9,4,11,2,2]) (Q++[4,4])) :
    let p := if exitCarry (P++[9,9,4,11,2,2]).reverse 0=0 then 1 else 2
    Q=List.zipWith (·+·) (digits P 0++[0])
        (p::(digits P.reverse 0).reverse) ++ [9,14,6] := by
  let p := if exitCarry (P++[9,9,4,11,2,2]).reverse 0=0 then 1 else 2
  have hl : (tableFrame 6).lowIn=0 := rfl
  have hH0 : (tableFrame 6).highLeft0=[1] := rfl
  have hH1 : (tableFrame 6).highLeft1=[2] := rfl
  have hR : (tableFrame 6).highRight0=[] := rfl
  have hTL : (tableFrame 6).targetLeft=[] := rfl
  have hTR : (tableFrame 6).targetRight.length=1 := rfl
  let A := if exitCarry (P++[9,9,4,11,2,2]).reverse 0=0 then
    (tableFrame 6).highLeft0 else (tableFrame 6).highLeft1
  have hA : A=[p] := by
    dsimp only [A,p]
    split <;> simp only [hH0,hH1]
  have hlo : digits (P++[9,9,4,11,2,2]) 0 =
      digits P 0++[0,0,5,1,3,2] := by
    simp [digits_append,hin,digits]
  have hhi : (digits (P++[9,9,4,11,2,2]).reverse 0).reverse =
      (digits P.reverse 0).reverse++[9,9,5,1,2,2] := by
    simp [List.reverse_append,digits]
  have hw : window (P++[9,9,4,11,2,2]) 0 0 [2] A [] =
      (Q++[4,4])++[4] := by
    simpa only [A,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  rw [hA] at hw
  have hlen : (digits P 0++[0]).length =
      (p::(digits P.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [0,5,1,3,2,2]) (l₂' := [9,9,5,1,2,2]) hlen
  have hraw : window (P++[9,9,4,11,2,2]) 0 0 [2] [p] [] =
      List.zipWith (·+·) (digits P 0++[0])
        (p::(digits P.reverse 0).reverse) ++ [9,14,6,4,4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
      List.singleton_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      Nat.reduceAdd] using hj
  have he : (List.zipWith (·+·) (digits P 0++[0])
      (p::(digits P.reverse 0).reverse) ++ [9,14,6]) ++ [4,4,4] =
      Q++[4,4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  exact (List.append_cancel_right he).symm

#print axioms phase6_zero_prefix_identity
end UniformCapLeftTailDynamics
