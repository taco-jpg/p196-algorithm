import P196.UniformCapLeftTailDynamics.FourthTail

/-! Two actual fifth-output laws for the common row-two branch.
The displayed source cells and every prefix exit are physical.
Both full Accept hypotheses retain the original guards and borders. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem phase2_common_fifth_output (P Z : List Nat)
    (m n n3 v3 w3 z3 x3 : Nat) (hnlo : 10≤n)
    (h : Accept (leftFrame (tableFrame 2) 0 8 16)
      (P++[m,n,9,14,4,17,8,8]) (Z++[n3,v3,w3,z3,x3,16,16])) :
    n3=(n+(m+exitCarry P (tableFrame 2).lowIn)/10)%10+(m+1)%10 := by
  have hl : (tableFrame 2).lowIn=0 := rfl
  have hH0 : (tableFrame 2).highLeft0=[4] := rfl
  have hH1 : (tableFrame 2).highLeft1=[5] := rfl
  have hR : (tableFrame 2).highRight0=[] := rfl
  have hTL : (tableFrame 2).targetLeft=[] := rfl
  have hTR : (tableFrame 2).targetRight.length=1 := rfl
  have hm : m≤18 := h.1 m (by simp)
  have hn : n≤18 := h.1 n (by simp)
  have hp : bounded P := by
    intro a ha
    exact h.1 a (List.mem_append_left _ ha)
  have ha : exitCarry P 0≤1 := exit_bound P 0 (by decide) hp
  have hb : (m+exitCarry P 0)/10≤1 := by omega
  have hc : (n+(m+exitCarry P 0)/10)/10=1 := by omega
  have hn1 : (n+1)/10=1 := by omega
  let A := if exitCarry (P++[m,n,9,14,4,17,8,8]).reverse 0=0 then
    (tableFrame 2).highLeft0 else (tableFrame 2).highLeft1
  obtain ⟨p,hA⟩ : ∃ p, A=[p] := by
    dsimp only [A]
    split
    · exact ⟨4,hH0⟩
    · exact ⟨5,hH1⟩
  have hlo : (digits (P++[m,n,9,14,4,17,8,8]) 0).reverse =
      8::9::7::5::5::0::((n+(m+exitCarry P 0)/10)%10)::
        ((m+exitCarry P 0)%10)::(digits P 0).reverse := by
    simp [digits_append,digits,hc]
  have hhi : digits (P++[m,n,9,14,4,17,8,8]).reverse 0 =
      8::8::7::5::4::0::((n+1)%10)::((m+1)%10)::
        digits P.reverse ((m+1)/10) := by
    simp [List.reverse_append,digits,hn1]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hw : window (P++[m,n,9,14,4,17,8,8]) 0 0 [8] A [] =
      (Z++[n3,v3,w3,z3,x3,16,16])++[16] := by
    simpa only [A,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  rw [hA] at hw
  have hh := congrArg (fun B : List Nat => B.reverse.take 8) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,
    List.cons.injEq] at hh
  simpa only [hl] using (show n3=
    (n+(m+exitCarry P 0)/10)%10+(m+1)%10 from by omega)

theorem phase3_common_fifth_output (P Z : List Nat)
    (n v n4 v4 w4 z4 x4 : Nat) (hvsmall : v≤8)
    (h : Accept (leftFrame (tableFrame 3) 1 7 14)
      (P++[n,v,5,9,12,16,16]) (Z++[n4,v4,w4,z4,x4,14,14])) :
    n4=(n+exitCarry P (tableFrame 3).lowIn)%10+n%10 := by
  have hl : (tableFrame 3).lowIn=1 := rfl
  have hH0 : (tableFrame 3).highLeft0=[] := rfl
  have hH1 : (tableFrame 3).highLeft1=[] := rfl
  have hR : (tableFrame 3).highRight0.length=1 := rfl
  have hTL : (tableFrame 3).targetLeft=[] := rfl
  have hTR : (tableFrame 3).targetRight.length=1 := rfl
  have hn : n≤18 := h.1 n (by simp)
  have hp : bounded P := by
    intro a ha
    exact h.1 a (List.mem_append_left _ ha)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hp
  have hb : (n+exitCarry P 1)/10≤1 := by omega
  have hc : (v+(n+exitCarry P 1)/10)/10=0 := by omega
  have hvdiv : v/10=0 := by omega
  have hvmod : v%10=v := by omega
  have hlo : (digits (P++[n,v,5,9,12,16,16]) 1).reverse =
      7::7::2::9::5::((v+(n+exitCarry P 1)/10)%10)::
        ((n+exitCarry P 1)%10)::(digits P 1).reverse := by
    simp [digits_append,digits,hc]
  have hhi : digits (P++[n,v,5,9,12,16,16]).reverse 1 =
      7::7::3::0::6::v::(n%10)::digits P.reverse (n/10) := by
    simp [List.reverse_append,digits,hvdiv,hvmod]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hw : window (P++[n,v,5,9,12,16,16]) 1 1 [7] [] [7] =
      (Z++[n4,v4,w4,z4,x4,14,14])++[14] := by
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
  simpa only [hl] using (show n4=(n+exitCarry P 1)%10+n%10 from by omega)

#print axioms phase2_common_fifth_output
#print axioms phase3_common_fifth_output
end UniformCapLeftTailDynamics
