import P196.UniformCapLeftTailDynamics.FourthTail

/-! Exact fifth-cell equations for the remaining root-one branch.
The sixth source coefficient is retained explicitly on the shifted edge;
the unshifted edge preserves the actual preceding-prefix inlet. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem phase0_root_eight_fifth_from_sixth
    (P Z : List Nat) (m n n1 v1 : Nat) (hn : n≤8)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[m,n,0,8,6,2,2,2]) (Z++[n1,v1,8,14,8,4,4])) :
    n1=n+(m+exitCarry P 1)/10+m%10 := by
  let A := P++[m]
  have hp : bounded A := by
    intro x hx
    apply h.1 x
    have hxA : x∈A++[n,0,8,6,2,2,2] := List.mem_append_left _ hx
    simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using hxA
  have ha : exitCarry A 1≤1 := exit_bound A 1 (by decide) hp
  have hloq : (n+exitCarry A 1)/10=0 := by omega
  have hlom : (n+exitCarry A 1)%10=n+exitCarry A 1 := by omega
  have hhiq : n/10=0 := by omega
  have hhim : n%10=n := by omega
  have hlo : (digits (A++[n,0,8,6,2,2,2]) 1).reverse =
      2::2::2::6::8::0::(n+exitCarry A 1)::(digits A 1).reverse := by
    simp [digits_append,digits,hloq,hlom]
  have hhi : digits (A++[n,0,8,6,2,2,2]).reverse 0 =
      2::2::2::6::8::0::n::digits A.reverse 0 := by
    simp [List.reverse_append,digits,hhiq,hhim]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hA : digits A.reverse 0=m%10::digits P.reverse (m/10) := by
    simp [A,List.reverse_append,digits]
  have hl : (tableFrame 0).lowIn=1 := rfl
  have hH0 : (tableFrame 0).highLeft0=[3] := rfl
  have hH1 : (tableFrame 0).highLeft1=[4] := rfl
  have hR : (tableFrame 0).highRight0=[] := rfl
  have hTL : (tableFrame 0).targetLeft=[] := rfl
  have hTR : (tableFrame 0).targetRight.length=1 := rfl
  let B := if exitCarry (A++[n,0,8,6,2,2,2]).reverse 0=0 then
    (tableFrame 0).highLeft0 else (tableFrame 0).highLeft1
  obtain ⟨p,hB⟩ : ∃ p, B=[p] := by
    dsimp only [B]
    split
    · exact ⟨3,hH0⟩
    · exact ⟨4,hH1⟩
  have he := h.2.2.1
  have hw : window (A++[n,0,8,6,2,2,2]) 1 0 [2] B [] =
      (Z++[n1,v1,8,14,8,4,4])++[4] := by
    simpa only [A,B,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using he
  rw [hB] at hw
  have hh := congrArg (fun C : List Nat => C.reverse.take 8) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,hA,List.append_assoc,List.take_succ_cons,List.take_zero,
    List.zipWith_cons_cons,List.cons.injEq] at hh
  have heA : exitCarry A 1=(m+exitCarry P 1)/10 := by
    simp [A,exit_append,exitCarry]
  rw [heA] at hh
  omega

theorem phase1_small_fourth_fifth_output
    (P Z : List Nat) (n v n2 v2 w2 z2 x2 : Nat) (hv : v≤8)
    (h : Accept (leftFrame (tableFrame 1) 0 4 8)
      (P++[n,v,8,14,8,4,4]) (Z++[n2,v2,w2,z2,x2,8,8])) :
    n2=(n+exitCarry P 1)%10+n%10 := by
  have hn : n≤18 := h.1 _ (by simp)
  have hp : bounded P := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hp
  have hq : (n+exitCarry P 1)/10≤1 := by omega
  have hvq : (v+(n+exitCarry P 1)/10)/10=0 := by omega
  have hvm : (v+(n+exitCarry P 1)/10)%10=v+(n+exitCarry P 1)/10 := by omega
  have hhvq : v/10=0 := by omega
  have hhvm : v%10=v := by omega
  have hlo : (digits (P++[n,v,8,14,8,4,4]) 1).reverse =
      4::4::9::4::8::(v+(n+exitCarry P 1)/10)::
        ((n+exitCarry P 1)%10)::(digits P 1).reverse := by
    simp [digits_append,digits,hvq,hvm]
  have hhi : digits (P++[n,v,8,14,8,4,4]).reverse 0 =
      4::4::8::4::9::v::(n%10)::digits P.reverse (n/10) := by
    simp [List.reverse_append,digits,hhvq,hhvm]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hl : (tableFrame 1).lowIn=1 := rfl
  have hH0 : (tableFrame 1).highLeft0=[] := rfl
  have hH1 : (tableFrame 1).highLeft1=[] := rfl
  have hR : (tableFrame 1).highRight0.length=1 := rfl
  have hTL : (tableFrame 1).targetLeft=[] := rfl
  have hTR : (tableFrame 1).targetRight.length=1 := rfl
  have hw : window (P++[n,v,8,14,8,4,4]) 1 0 [4] [] [4] =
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

#print axioms phase0_root_eight_fifth_from_sixth
#print axioms phase1_small_fourth_fifth_output
end UniformCapLeftTailDynamics
