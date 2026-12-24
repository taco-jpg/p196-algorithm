import P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts
import P196.UniformCapGluing.Core

/-! Actual phase-four shifted-prefix coupling with a low third coefficient.
The full source, both uniform collars, physical leading pad and target border
are retained until the exact target prefix is identified. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem phase4_nine_prefix_identity (P Q : List Nat) (w : Nat)
    (hw : w≤8) (hin : exitCarry P 0=1)
    (h : Accept (leftFrame (tableFrame 4) 1 5 10)
      (P++[9,w,14,14,14,14]) (Q++[10,10])) :
    let p := if exitCarry (P++[9,w,14,14,14,14]).reverse 1=0 then 1 else 2
    Q=ShiftedZeroPrefix.word P p++[w+10,w+5,10] := by
  let p := if exitCarry (P++[9,w,14,14,14,14]).reverse 1=0 then 1 else 2
  have hl : (tableFrame 4).lowIn=0 := rfl
  have hH0 : (tableFrame 4).highLeft0=[1] := rfl
  have hH1 : (tableFrame 4).highLeft1=[2] := rfl
  have hR : (tableFrame 4).highRight0=[] := rfl
  have hTL : (tableFrame 4).targetLeft=[] := rfl
  have hTR : (tableFrame 4).targetRight.length=1 := rfl
  let A := if exitCarry (P++[9,w,14,14,14,14]).reverse 1=0 then
    (tableFrame 4).highLeft0 else (tableFrame 4).highLeft1
  have hA : A=[p] := by
    dsimp only [A,p]
    split <;> simp only [hH0,hH1]
  have hw1 : (w+1)/10=0 := by omega
  have hwm1 : (w+1)%10=w+1 := by omega
  have hlo : digits (P++[9,w,14,14,14,14]) 0 =
      digits P 0++[0,w+1,4,5,5,5] := by
    simp [digits_append,hin,digits,hw1,hwm1]
  have hhi : (digits (P++[9,w,14,14,14,14]).reverse 1).reverse =
      (digits P.reverse 0).reverse++[9,w+1,5,5,5,5] := by
    simp [List.reverse_append,digits_append,digits,hw1,hwm1]
  have hwindow : window (P++[9,w,14,14,14,14]) 0 1 [5] A [] =
      (Q++[10,10])++[10] := by
    simpa only [A,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  rw [hA] at hwindow
  have hlen : (digits P 0++[0]).length =
      (p::(digits P.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [w+1,4,5,5,5,5]) (l₂' := [9,w+1,5,5,5,5]) hlen
  have hws : (w+1)+9=w+10 := by omega
  have hws' : 4+(w+1)=w+5 := by omega
  have hraw : window (P++[9,w,14,14,14,14]) 0 1 [5] [p] [] =
      ShiftedZeroPrefix.word P p++[w+10,w+5,10,10,10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [ShiftedZeroPrefix.word,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.singleton_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd,hws,hws'] using hj
  have he : (ShiftedZeroPrefix.word P p++[w+10,w+5,10])++[10,10,10] =
      Q++[10,10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwindow
  exact (List.append_cancel_right he).symm

/-- The same complete target prefix has carry zero even from inlet one.
Its bound is supplied by the actual target row when this law is applied. -/
theorem phase4_nine_zero_target_port (P R : List Nat) (w : Nat)
    (hw : w≤8) (hin : exitCarry P 0=1)
    (hR : ∀ x∈R, x≤18)
    (h : Accept (leftFrame (tableFrame 4) 1 5 10)
      (P++[9,w,14,14,14,14]) ((R++[w+10,w+5,10])++[10,10])) :
    exitCarry R 1=0 := by
  let p := if exitCarry (P++[9,w,14,14,14,14]).reverse 1=0 then 1 else 2
  have hid := phase4_nine_prefix_identity P (R++[w+10,w+5,10]) w hw hin h
  change R++[w+10,w+5,10]=ShiftedZeroPrefix.word P p++[w+10,w+5,10] at hid
  have he : R=ShiftedZeroPrefix.word P p := List.append_cancel_right hid
  have hP : ∀ x∈P, x≤18 := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hp : p≤8 := by
    dsimp only [p]
    split <;> decide
  rw [he]
  exact ShiftedZeroPrefix.source_one_target_bit P p 1 hP hin
    (by simpa only [←he] using hR) hp (by decide)

#print axioms phase4_nine_prefix_identity
#print axioms phase4_nine_zero_target_port
end UniformCapLeftTailDynamics
