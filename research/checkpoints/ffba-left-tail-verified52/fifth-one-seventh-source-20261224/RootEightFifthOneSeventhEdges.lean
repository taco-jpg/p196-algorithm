import P196.UniformCapLeftTailDynamics.FourthTail

/-! Actual inward equations for the fifth-one, sixth-seventeen opening.
The full physical windows and their selected pads remain in Accept. -/
namespace UniformCapLeftTailDynamics.FifthOneSeventh
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem phase0_seventeen_sixth (P R : List Nat) (p r : Nat)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[p,17,1,0,8,6,2,2,2]) (R++[r,9,1,8,14,8,4,4])) :
    r=7+(p+exitCarry P 1)/10+(p+1)%10 := by
  have hp : p≤18 := h.1 _ (by simp)
  have hP : bounded P := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hP
  have hq : (p+exitCarry P 1)/10≤1 := by omega
  have h17q : (17+(p+exitCarry P 1)/10)/10=1 := by omega
  have h17m : (17+(p+exitCarry P 1)/10)%10=7+(p+exitCarry P 1)/10 := by omega
  have hlo : (digits (P++[p,17,1,0,8,6,2,2,2]) 1).reverse =
      2::2::2::6::8::0::2::(7+(p+exitCarry P 1)/10)::
        ((p+exitCarry P 1)%10)::(digits P 1).reverse := by
    simp [digits_append,digits,h17q,h17m]
  have hhi : digits (P++[p,17,1,0,8,6,2,2,2]).reverse 0 =
      2::2::2::6::8::0::1::7::((p+1)%10)::digits P.reverse ((p+1)/10) := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hl : (tableFrame 0).lowIn=1 := rfl
  have hH0 : (tableFrame 0).highLeft0=[3] := rfl
  have hH1 : (tableFrame 0).highLeft1=[4] := rfl
  have hR : (tableFrame 0).highRight0=[] := rfl
  have hTL : (tableFrame 0).targetLeft=[] := rfl
  have hTR : (tableFrame 0).targetRight.length=1 := rfl
  let A := if exitCarry (P++[p,17,1,0,8,6,2,2,2]).reverse 0=0 then
    (tableFrame 0).highLeft0 else (tableFrame 0).highLeft1
  obtain ⟨a,hA⟩ : ∃ a, A=[a] := by
    dsimp only [A]
    split
    · exact ⟨3,hH0⟩
    · exact ⟨4,hH1⟩
  have hw : window (P++[p,17,1,0,8,6,2,2,2]) 1 0 [2] A [] =
      (R++[r,9,1,8,14,8,4,4])++[4] := by
    simpa only [A,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  rw [hA] at hw
  have hh := congrArg (fun B : List Nat => B.reverse.take 9) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.append_assoc,List.take_succ_cons,List.take_zero,
    List.zipWith_cons_cons,List.cons.injEq] at hh
  omega

theorem phase1_nine_sixth (P R : List Nat) (r s : Nat)
    (hin : (r+exitCarry P 1)/10=1)
    (h : Accept (leftFrame (tableFrame 1) 0 4 8)
      (P++[r,9,1,8,14,8,4,4]) (R++[s,9,3,17,8,17,8,8])) :
    s=(r+exitCarry P 1)%10+r%10 := by
  have hlo : (digits (P++[r,9,1,8,14,8,4,4]) 1).reverse =
      4::4::9::4::8::2::0::((r+exitCarry P 1)%10)::(digits P 1).reverse := by
    simp [digits_append,digits,hin]
  have hhi : digits (P++[r,9,1,8,14,8,4,4]).reverse 0 =
      4::4::8::4::9::1::9::(r%10)::digits P.reverse (r/10) := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hl : (tableFrame 1).lowIn=1 := rfl
  have hH0 : (tableFrame 1).highLeft0=[] := rfl
  have hH1 : (tableFrame 1).highLeft1=[] := rfl
  have hR : (tableFrame 1).highRight0.length=1 := rfl
  have hTL : (tableFrame 1).targetLeft=[] := rfl
  have hTR : (tableFrame 1).targetRight.length=1 := rfl
  have hw : window (P++[r,9,1,8,14,8,4,4]) 1 0 [4] [] [4] =
      (R++[s,9,3,17,8,17,8,8])++[8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  have hh := congrArg (fun B : List Nat => B.reverse.take 9) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
  omega

theorem phase2_nine_zero_fifth_exact (P Z : List Nat) (s n v w z x : Nat)
    (hin : (s+exitCarry P 0)/10=0)
    (h : Accept (leftFrame (tableFrame 2) 0 8 16)
      (P++[s,9,3,17,8,17,8,8]) (Z++[n,v,w,z,x,16,16])) :
    n=9+s := by
  have hs : s<10 := by omega
  have hrem : s%10=s := Nat.mod_eq_of_lt hs
  have hlo : (digits (P++[s,9,3,17,8,17,8,8]) 0).reverse =
      8::9::7::9::7::3::9::((s+exitCarry P 0)%10)::(digits P 0).reverse := by
    simp [digits_append,digits,hin]
  have hhi : digits (P++[s,9,3,17,8,17,8,8]).reverse 0 =
      8::8::7::9::7::4::9::s::digits P.reverse (s/10) := by
    simp [List.reverse_append,digits,hrem]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hl : (tableFrame 2).lowIn=0 := rfl
  have hH0 : (tableFrame 2).highLeft0=[4] := rfl
  have hH1 : (tableFrame 2).highLeft1=[5] := rfl
  have hR : (tableFrame 2).highRight0=[] := rfl
  have hTL : (tableFrame 2).targetLeft=[] := rfl
  have hTR : (tableFrame 2).targetRight.length=1 := rfl
  let A := if exitCarry (P++[s,9,3,17,8,17,8,8]).reverse 0=0 then
    (tableFrame 2).highLeft0 else (tableFrame 2).highLeft1
  obtain ⟨a,hA⟩ : ∃ a, A=[a] := by
    dsimp only [A]
    split
    · exact ⟨4,hH0⟩
    · exact ⟨5,hH1⟩
  have hw : window (P++[s,9,3,17,8,17,8,8]) 0 0 [8] A [] =
      (Z++[n,v,w,z,x,16,16])++[16] := by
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
  omega

#print axioms phase0_seventeen_sixth
#print axioms phase1_nine_sixth
#print axioms phase2_nine_zero_fifth_exact
end UniformCapLeftTailDynamics.FifthOneSeventh
