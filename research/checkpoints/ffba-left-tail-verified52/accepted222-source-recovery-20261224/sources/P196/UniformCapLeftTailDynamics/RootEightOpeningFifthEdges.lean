import P196.UniformCapLeftTailDynamics.FourthTail

/-! Two actual fifth-cell equations for the root-eight opening.
The shifted edge retains its physical high-left pad when the prefix is
empty; the unshifted edge retains the same genuine preceding inlet. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The low fifth operand alone bounds the actual next fifth. The
unretained high operand is a real prefix digit or the actual selected pad. -/
theorem phase0_root_eight_fifth_lower (P Z : List Nat) (n n1 v1 : Nat)
    (hn : n≤8)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[n,0,8,6,2,2,2]) (Z++[n1,v1,8,14,8,4,4])) :
    n≤n1 := by
  have hl : (tableFrame 0).lowIn=1 := rfl
  have hH0 : (tableFrame 0).highLeft0=[3] := rfl
  have hH1 : (tableFrame 0).highLeft1=[4] := rfl
  have hR : (tableFrame 0).highRight0=[] := rfl
  have hTL : (tableFrame 0).targetLeft=[] := rfl
  have hTR : (tableFrame 0).targetRight.length=1 := rfl
  have hp : bounded P := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hp
  have hloq : (n+exitCarry P 1)/10=0 := by omega
  have hlom : (n+exitCarry P 1)%10=n+exitCarry P 1 := by omega
  have hhiq : n/10=0 := by omega
  have hhim : n%10=n := by omega
  let A := if exitCarry (P++[n,0,8,6,2,2,2]).reverse 0=0 then
    (tableFrame 0).highLeft0 else (tableFrame 0).highLeft1
  obtain ⟨p,hA⟩ : ∃ p, A=[p] := by
    dsimp only [A]
    split
    · exact ⟨3,hH0⟩
    · exact ⟨4,hH1⟩
  have hlo : (digits (P++[n,0,8,6,2,2,2]) 1).reverse =
      2::2::2::6::8::0::(n+exitCarry P 1)::(digits P 1).reverse := by
    simp [digits_append,digits,hloq,hlom]
  have hhi : digits (P++[n,0,8,6,2,2,2]).reverse 0 =
      2::2::2::6::8::0::n::digits P.reverse 0 := by
    simp [List.reverse_append,digits,hhiq,hhim]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hw : window (P++[n,0,8,6,2,2,2]) 1 0 [2] A [] =
      (Z++[n1,v1,8,14,8,4,4])++[4] := by
    simpa only [A,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  rw [hA] at hw
  have hh := congrArg (fun B : List Nat => B.reverse.take 8) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.append_assoc,List.take_succ_cons,List.take_zero,
    List.zipWith_cons_cons,List.cons.injEq] at hh
  cases he : digits P.reverse 0 with
  | nil =>
    simp only [he,List.nil_append,List.zipWith_cons_cons,List.take_succ_cons,
      List.take_zero,List.cons.injEq] at hh
    omega
  | cons y Y =>
    simp only [he,List.cons_append,List.zipWith_cons_cons,List.take_succ_cons,
      List.take_zero,List.cons.injEq] at hh
    omega

/-- The actual zero outlet of the fifth source cell leaves the
unshifted fifth sum with its two genuine source digits. -/
theorem phase1_root_seven_fifth_output (P Z : List Nat)
    (n n2 v2 w2 z2 x2 : Nat)
    (hin : (n+exitCarry P 1)/10=0)
    (h : Accept (leftFrame (tableFrame 1) 0 4 8)
      (P++[n,7,8,14,8,4,4]) (Z++[n2,v2,w2,z2,x2,8,8])) :
    n2=(n+exitCarry P 1)%10+n%10 := by
  have hl : (tableFrame 1).lowIn=1 := rfl
  have hH0 : (tableFrame 1).highLeft0=[] := rfl
  have hH1 : (tableFrame 1).highLeft1=[] := rfl
  have hR : (tableFrame 1).highRight0.length=1 := rfl
  have hTL : (tableFrame 1).targetLeft=[] := rfl
  have hTR : (tableFrame 1).targetRight.length=1 := rfl
  have hnq : n/10=0 := by omega
  have hlo : (digits (P++[n,7,8,14,8,4,4]) 1).reverse =
      4::4::9::4::8::7::((n+exitCarry P 1)%10)::(digits P 1).reverse := by
    simp [digits_append,digits,hin]
  have hhi : digits (P++[n,7,8,14,8,4,4]).reverse 0 =
      4::4::8::4::9::7::(n%10)::digits P.reverse 0 := by
    simp [List.reverse_append,digits,hnq]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hw : window (P++[n,7,8,14,8,4,4]) 1 0 [4] [] [4] =
      (Z++[n2,v2,w2,z2,x2,8,8])++[8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  have hh := congrArg (fun B : List Nat => B.reverse.take 8) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,
    List.cons.injEq] at hh
  omega

#print axioms phase0_root_eight_fifth_lower
#print axioms phase1_root_seven_fifth_output
end UniformCapLeftTailDynamics

