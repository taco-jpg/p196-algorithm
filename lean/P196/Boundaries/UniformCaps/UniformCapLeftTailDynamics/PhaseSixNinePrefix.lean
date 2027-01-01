import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.ShiftedZeroPrefix
import P196.Boundaries.UniformCaps.UniformCapGluing.Core

/-! Exact phase-six prefix coupling for a small penultimate coefficient.
The source and target are complete accepted words, with both collars and
the physical target-right border retained before cancellation. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem phase6_nine_prefix_identity (P Q : List Nat) (z : Nat)
    (hz : z≤8) (hin : exitCarry P 0=1)
    (h : Accept (leftFrame (tableFrame 6) 0 2 4)
      (P++[9,z,2,2,2]) (Q++[4,4])) :
    let p := if exitCarry (P++[9,z,2,2,2]).reverse 0=0 then 1 else 2
    Q=ShiftedZeroPrefix.word P p++[z+10,z+2] := by
  let p := if exitCarry (P++[9,z,2,2,2]).reverse 0=0 then 1 else 2
  have hl : (tableFrame 6).lowIn=0 := rfl
  have hH0 : (tableFrame 6).highLeft0=[1] := rfl
  have hH1 : (tableFrame 6).highLeft1=[2] := rfl
  have hR : (tableFrame 6).highRight0=[] := rfl
  have hTL : (tableFrame 6).targetLeft=[] := rfl
  have hTR : (tableFrame 6).targetRight.length=1 := rfl
  let A := if exitCarry (P++[9,z,2,2,2]).reverse 0=0 then
    (tableFrame 6).highLeft0 else (tableFrame 6).highLeft1
  have hA : A=[p] := by
    dsimp only [A,p]
    split <;> simp only [hH0,hH1]
  have hz0 : z/10=0 := by omega
  have hzm : z%10=z := by omega
  have hz1 : (z+1)/10=0 := by omega
  have hzm1 : (z+1)%10=z+1 := by omega
  have hlo : digits (P++[9,z,2,2,2]) 0 =
      digits P 0++[0,z+1,2,2,2] := by
    simp [digits_append,hin,digits,hz1,hzm1]
  have hhi : (digits (P++[9,z,2,2,2]).reverse 0).reverse =
      (digits P.reverse 0).reverse++[9,z,2,2,2] := by
    simp [List.reverse_append,digits,hz0,hzm]
  have hw : window (P++[9,z,2,2,2]) 0 0 [2] A [] =
      (Q++[4,4])++[4] := by
    simpa only [A,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  rw [hA] at hw
  have hlen : (digits P 0++[0]).length =
      (p::(digits P.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [z+1,2,2,2,2]) (l₂' := [9,z,2,2,2]) hlen
  have hzs : (z+1)+9=z+10 := by omega
  have hzs' : 2+z=z+2 := by omega
  have hraw : window (P++[9,z,2,2,2]) 0 0 [2] [p] [] =
      ShiftedZeroPrefix.word P p++[z+10,z+2,4,4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [ShiftedZeroPrefix.word,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.singleton_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd,hzs,hzs'] using hj
  have he : (ShiftedZeroPrefix.word P p++[z+10,z+2])++[4,4,4] =
      Q++[4,4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  exact (List.append_cancel_right he).symm

/-- The target prefix is the same complete word exposed by the accepted
edge. Its boundedness is explicit, to be supplied by the actual next row. -/
theorem phase6_nine_zero_target_port (P R : List Nat) (z : Nat)
    (hz : z≤8) (hin : exitCarry P 0=1)
    (hR : ∀ x∈R, x≤18)
    (h : Accept (leftFrame (tableFrame 6) 0 2 4)
      (P++[9,z,2,2,2]) ((R++[z+10,z+2])++[4,4])) :
    exitCarry R 0=0 := by
  let p := if exitCarry (P++[9,z,2,2,2]).reverse 0=0 then 1 else 2
  have hid := phase6_nine_prefix_identity P (R++[z+10,z+2]) z hz hin h
  change R++[z+10,z+2]=ShiftedZeroPrefix.word P p++[z+10,z+2] at hid
  have he : R=ShiftedZeroPrefix.word P p := List.append_cancel_right hid
  have hP : ∀ x∈P, x≤18 := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  rw [he]
  apply ShiftedZeroPrefix.source_one_target_zero P p hP hin
  simpa only [←he] using hR

#print axioms phase6_nine_prefix_identity
#print axioms phase6_nine_zero_target_port
end UniformCapLeftTailDynamics
