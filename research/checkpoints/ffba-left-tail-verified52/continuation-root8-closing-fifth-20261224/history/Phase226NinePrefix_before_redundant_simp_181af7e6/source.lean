import P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts
import P196.UniformCapGluing.Core

/-! The actual phase226 shifted window keeps its entire shared prefix.
A source nine followed by three resets the reverse prefix inlet to zero.
The selected pad remains the actual frame74 pad five or six. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem phase226_nine_prefix_identity (P R : List Nat) (w z x : Nat)
    (hin : exitCarry P 0=1)
    (h : Accept (leftFrame (tableFrame 74) 1 5 10)
      (P++[9,3,w,z,x,14,14]) ((R++[13,9,13,12])++[10,10])) :
    let p := if exitCarry (P++[9,3,w,z,x,14,14]).reverse 1=0 then 5 else 6
    R=ShiftedZeroPrefix.word P p := by
  let T : List Nat := [w,z,x,14,14]
  let c := exitCarry T.reverse 1
  let p := if exitCarry (P++[9,3,w,z,x,14,14]).reverse 1=0 then 5 else 6
  have hT : ∀ y∈T, y≤18 := by
    intro y hy
    apply h.1 y
    change y∈P++([9,3]++T)
    exact List.mem_append_right _ (List.mem_append_right _ hy)
  have hTr : ∀ y∈T.reverse, y≤18 := by
    simpa only [List.mem_reverse] using hT
  have hc : c≤1 := exit_bound T.reverse 1 (by decide) hTr
  have hcdiv : (3+c)/10=0 := by omega
  have hcmod : (3+c)%10=3+c := by omega
  have hlo : digits (P++[9,3,w,z,x,14,14]) 0 =
      digits P 0++[0,4]++digits T 0 := by
    change digits (P++([9,3]++T)) 0=_
    simp [digits_append,digits,hin,List.append_assoc]
  have hd : digits (P++[9,3,w,z,x,14,14]).reverse 1 =
      digits T.reverse 1++[3+c,9]++digits P.reverse 0 := by
    change digits (P++([9,3]++T)).reverse 1=_
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.append_assoc]
    rw [digits_append]
    change digits T.reverse 1++
      ((3+c)%10::(9+(3+c)/10)%10::
        digits P.reverse ((9+(3+c)/10)/10))=_
    rw [hcdiv,hcmod]
    simp [List.append_assoc]
  have hhi : (digits (P++[9,3,w,z,x,14,14]).reverse 1).reverse =
      (digits P.reverse 0).reverse++[9,3+c]++(digits T.reverse 1).reverse := by
    have hr := congrArg List.reverse hd
    simpa only [List.reverse_append,List.reverse_reverse,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.cons_append,List.append_assoc] using hr
  have hl : (tableFrame 74).lowIn=0 := rfl
  have hH0 : (tableFrame 74).highLeft0=[5] := rfl
  have hH1 : (tableFrame 74).highLeft1=[6] := rfl
  have hR : (tableFrame 74).highRight0=[] := rfl
  have hTL : (tableFrame 74).targetLeft=[] := rfl
  have hTR : (tableFrame 74).targetRight.length=1 := rfl
  let A := if exitCarry (P++[9,3,w,z,x,14,14]).reverse 1=0 then
    (tableFrame 74).highLeft0 else (tableFrame 74).highLeft1
  have hA : A=[p] := by
    dsimp only [A,p]
    split <;> simp only [hH0,hH1]
  have hw : window (P++[9,3,w,z,x,14,14]) 0 1 [5] A [] =
      R++[13,9,13,12,10,10,10] := by
    simpa only [A,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  rw [hA] at hw
  let C := List.zipWith (·+·) ([4]++digits T 0++[5])
    ([9,3+c]++(digits T.reverse 1).reverse)
  have hlen : (digits P 0++[0]).length =
      (p::(digits P.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4]++digits T 0++[5])
    (l₂' := [9,3+c]++(digits T.reverse 1).reverse) hlen
  have hraw : window (P++[9,3,w,z,x,14,14]) 0 1 [5] [p] [] =
      ShiftedZeroPrefix.word P p++C := by
    unfold window
    rw [hlo,hhi]
    simpa only [ShiftedZeroPrefix.word,C,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil] using hj
  have he : ShiftedZeroPrefix.word P p++C=R++[13,9,13,12,10,10,10] :=
    hraw.symm.trans hw
  have hC : C.length=7 := by
    simp [C,T,digits_length]
  have hlength := congrArg List.length he
  simp only [List.length_append,List.length_cons,List.length_nil,hC] at hlength
  have hsame : (ShiftedZeroPrefix.word P p).length=R.length := by omega
  have ht := congrArg
    (fun D : List Nat => D.take (ShiftedZeroPrefix.word P p).length) he
  have hleft : (ShiftedZeroPrefix.word P p++C).take
      (ShiftedZeroPrefix.word P p).length=ShiftedZeroPrefix.word P p := by simp
  have hright : (R++[13,9,13,12,10,10,10]).take
      (ShiftedZeroPrefix.word P p).length=R := by
    rw [hsame]
    simp
  exact (hleft.symm.trans (ht.trans hright)).symm

/-- The target inlet is the actual closing-frame inlet one. The output
bound must come from the same target row when this law is applied. -/
theorem phase226_nine_zero_target_port (P R : List Nat) (w z x : Nat)
    (hin : exitCarry P 0=1) (hR : ∀ y∈R, y≤18)
    (h : Accept (leftFrame (tableFrame 74) 1 5 10)
      (P++[9,3,w,z,x,14,14]) ((R++[13,9,13,12])++[10,10])) :
    exitCarry R 1=0 := by
  let p := if exitCarry (P++[9,3,w,z,x,14,14]).reverse 1=0 then 5 else 6
  have hi := phase226_nine_prefix_identity P R w z x hin h
  change R=ShiftedZeroPrefix.word P p at hi
  have hP : ∀ y∈P, y≤18 := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hp : p≤8 := by
    dsimp only [p]
    split <;> decide
  rw [hi]
  exact ShiftedZeroPrefix.source_one_target_bit P p 1 hP hin
    (by simpa only [←hi] using hR) hp (by decide)

#print axioms phase226_nine_prefix_identity
#print axioms phase226_nine_zero_target_port
end UniformCapLeftTailDynamics
