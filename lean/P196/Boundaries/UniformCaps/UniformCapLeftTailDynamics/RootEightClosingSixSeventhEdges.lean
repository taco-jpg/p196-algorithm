import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! A stronger inward interface for the actual226-to227 edge. The
factorization retains the same full prefix and exposes two neighboring
outputs, including the real pad when the remaining prefix is empty. -/
namespace UniformCapLeftTailDynamics.ClosingSixCoupling
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def prefix226 (P : List Nat) (n v w z x : Nat) : List Nat :=
  let d := (n+exitCarry [v,w,z,x,14,14].reverse 1)/10
  let pad := if exitCarry (P++[n,v,w,z,x,14,14]).reverse 1=0 then 5 else 6
  List.zipWith (·+·) (digits P 0++[(n+exitCarry P 0)%10])
    (pad::(digits P.reverse d).reverse)

private theorem phase226_prefix_block
    (P Z : List Nat) (n v w z x s m : Nat)
    (h : Accept (leftFrame (tableFrame 74) 1 5 10)
      (P++[n,v,w,z,x,14,14]) (Z++[s,m,9,13,12,10,10])) :
    prefix226 P n v w z x=Z++[s] := by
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
  simpa only [prefix226,B,a,d,r,p,c,T] using hB

/-- Both adjacent inward operands of the same shifted physical edge.
The second residual operand is a genuine normalized digit, or the actual
pad5/6 when the remaining source prefix is empty. -/
theorem phase226_two_inward_operands
    (A Z : List Nat) (p n v w z x t s m : Nat)
    (h : Accept (leftFrame (tableFrame 74) 1 5 10)
      (A++[p,n,v,w,z,x,14,14])
      (Z++[t,s,m,9,13,12,10,10])) :
    let d := (n+exitCarry [v,w,z,x,14,14].reverse 1)/10
    s=(n+(p+exitCarry A 0)/10)%10+(p+d)%10 ∧
      ∃ q, q≤9 ∧ t=(p+exitCarry A 0)%10+q := by
  let d := (n+exitCarry [v,w,z,x,14,14].reverse 1)/10
  let pad := if exitCarry (A++[p,n,v,w,z,x,14,14]).reverse 1=0 then 5 else 6
  have he := phase226_prefix_block (A++[p]) (Z++[t]) n v w z x s m
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)
  have heRaw : List.zipWith (·+·)
      (digits (A++[p]) 0++[(n+exitCarry (A++[p]) 0)%10])
      (pad::(digits (A++[p]).reverse d).reverse)=(Z++[t])++[s] := by
    simpa only [prefix226,pad,d,List.append_assoc,List.cons_append,List.nil_append] using he
  have hlen : (digits (A++[p]) 0++[(n+exitCarry (A++[p]) 0)%10]).length =
      (pad::(digits (A++[p]).reverse d).reverse).length := by
    simp [digits_length]
  have hlo : (digits (A++[p]) 0).reverse =
      (p+exitCarry A 0)%10::(digits A 0).reverse := by
    simp [digits_append,digits]
  have hcarry : exitCarry (A++[p]) 0=(p+exitCarry A 0)/10 := by
    simp [exit_append,exitCarry]
  have hhi : digits (A++[p]).reverse d =
      (p+d)%10::digits A.reverse ((p+d)/10) := by
    simp [List.reverse_append,digits]
  have htwo := congrArg (fun L : List Nat => L.reverse.take 2) heRaw
  change (List.zipWith (·+·)
      (digits (A++[p]) 0++[(n+exitCarry (A++[p]) 0)%10])
      (pad::(digits (A++[p]).reverse d).reverse)).reverse.take 2 =
    ((Z++[t])++[s]).reverse.take 2 at htwo
  rw [List.reverse_zipWith hlen] at htwo
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append,List.cons_append,
    hlo,hcarry,hhi] at htwo
  have hpad : pad≤9 := by
    dsimp only [pad]
    split <;> decide
  cases hprev : A.reverse with
  | nil =>
    simp only [hprev,digits,List.nil_append,List.cons_append,
      List.zipWith_cons_cons,List.take_succ_cons,List.take_zero,
      List.cons.injEq,and_true] at htwo
    exact ⟨htwo.1.symm, pad,hpad,htwo.2.symm⟩
  | cons y Y =>
    simp only [hprev,digits,List.cons_append,List.zipWith_cons_cons,
      List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at htwo
    have hq : (y+(p+d)/10)%10≤9 := by
      have hh := Nat.mod_lt (y+(p+d)/10) (by decide : 0<10)
      omega
    exact ⟨htwo.1.symm,(y+(p+d)/10)%10,hq,htwo.2.symm⟩

#print axioms phase226_two_inward_operands
end UniformCapLeftTailDynamics.ClosingSixCoupling
