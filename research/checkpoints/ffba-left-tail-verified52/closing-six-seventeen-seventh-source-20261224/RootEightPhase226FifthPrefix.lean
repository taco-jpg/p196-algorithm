import P196.UniformCapGluing.Core
import P196.N152CarrySeparation.NeutralRunInverse

/-! The complete phase226 fifth prefix. This exposes the exact full-prefix
intermediate used by the accepted fifth-operand proof; the actual pad,
reverse inlet and entire target prefix remain in the public statement. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem phase226_fifth_prefix_identity
    (P Z : List Nat) (n v w z x s m : Nat)
    (h : Accept (leftFrame (tableFrame 74) 1 5 10)
      (P++[n,v,w,z,x,14,14]) (Z++[s,m,9,13,12,10,10])) :
    let d := (n+exitCarry [v,w,z,x,14,14].reverse 1)/10
    let p := if exitCarry (P++[n,v,w,z,x,14,14]).reverse 1=0 then 5 else 6
    List.zipWith (·+·) (digits P 0++[(n+exitCarry P 0)%10])
      (p::(digits P.reverse d).reverse)=Z++[s] := by
  let T : List Nat := [v,w,z,x,14,14]
  let a := exitCarry P 0
  let b := (n+a)/10
  let c := exitCarry T.reverse 1
  let d := (n+c)/10
  let r := (n+a)%10
  let q := (n+c)%10
  let p := if exitCarry (P++[n,v,w,z,x,14,14]).reverse 1=0 then 5 else 6
  have hlo : digits (P++[n,v,w,z,x,14,14]) 0 =
      digits P 0++[r]++digits T b := by
    change digits (P++([n]++T)) 0=_
    simp only [digits_append,digits,a,b,r,List.append_assoc,List.singleton_append]
  have hd : digits (P++[n,v,w,z,x,14,14]).reverse 1 =
      digits T.reverse 1++[q]++digits P.reverse d := by
    change digits (P++([n]++T)).reverse 1=_
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.append_assoc]
    rw [digits_append]
    change digits T.reverse 1++
      ((n+c)%10::digits P.reverse ((n+c)/10))=_
    simp only [q,d,List.append_assoc,List.singleton_append]
  have hhi : (digits (P++[n,v,w,z,x,14,14]).reverse 1).reverse =
      (digits P.reverse d).reverse++[q]++(digits T.reverse 1).reverse := by
    have hr := congrArg List.reverse hd
    simpa only [List.reverse_append,List.reverse_reverse,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.cons_append,List.append_assoc] using hr
  have hl : (tableFrame 74).lowIn=0 := rfl
  have hH0 : (tableFrame 74).highLeft0=[5] := rfl
  have hH1 : (tableFrame 74).highLeft1=[6] := rfl
  have hR : (tableFrame 74).highRight0=[] := rfl
  have hTL : (tableFrame 74).targetLeft=[] := rfl
  have hTR : (tableFrame 74).targetRight.length=1 := rfl
  let A := if exitCarry (P++[n,v,w,z,x,14,14]).reverse 1=0 then
    (tableFrame 74).highLeft0 else (tableFrame 74).highLeft1
  have hA : A=[p] := by
    dsimp only [A,p]
    split <;> simp only [hH0,hH1]
  have hw : window (P++[n,v,w,z,x,14,14]) 0 1 [5] A [] =
      Z++[s,m,9,13,12,10,10,10] := by
    simpa only [A,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  rw [hA] at hw
  let B := List.zipWith (·+·) (digits P 0++[r])
    (p::(digits P.reverse d).reverse)
  let C := List.zipWith (·+·) (digits T b++[5])
    (q::(digits T.reverse 1).reverse)
  have hlen : (digits P 0++[r]).length =
      (p::(digits P.reverse d).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := digits T b++[5])
    (l₂' := q::(digits T.reverse 1).reverse) hlen
  have hraw : window (P++[n,v,w,z,x,14,14]) 0 1 [5] [p] []=B++C := by
    unfold window
    rw [hlo,hhi]
    simpa only [B,C,List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil] using hj
  have he : B++C=(Z++[s])++[m,9,13,12,10,10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  have hC : C.length=7 := by simp [C,T,digits_length]
  have hlength := congrArg List.length he
  simp only [List.length_append,List.length_cons,List.length_nil,hC] at hlength
  have hsame : B.length=(Z++[s]).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have ht := congrArg (fun D : List Nat => D.take B.length) he
  have hleft : (B++C).take B.length=B := by simp
  have hright : ((Z++[s])++[m,9,13,12,10,10,10]).take B.length=Z++[s] := by
    rw [hsame]
    exact List.take_left
  have hB : B=Z++[s] := hleft.symm.trans (ht.trans hright)
  exact hB

#print axioms phase226_fifth_prefix_identity
end UniformCapLeftTailDynamics
