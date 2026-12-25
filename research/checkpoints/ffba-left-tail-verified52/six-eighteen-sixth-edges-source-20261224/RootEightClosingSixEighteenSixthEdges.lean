import P196.UniformCapLeftTailDynamics.FourthTail

/-! Exact sixth-cell identities for the original sixth-eighteen opening.
The complete physical source and target words, actual pads and original
carry inlets remain in Accept. All prefix lists may be empty. -/
namespace UniformCapLeftTailDynamics.ClosingSixEighteenEarlier
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem phase0_eighteen_sixth (P A : List Nat) (j r : Nat)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[j,18,6,0,8,6,2,2,2]) (A++[r,15,6,8,14,8,4,4])) :
    r=8+(j+exitCarry P 1)/10+(j+1)%10 := by
  have hj : j≤18 := h.1 _ (by simp)
  have hP : bounded P := by
    intro a ha
    exact h.1 a (List.mem_append_left _ ha)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hP
  have hq : (j+exitCarry P 1)/10≤1 := by omega
  have h18q : (18+(j+exitCarry P 1)/10)/10=1 := by omega
  have h18m : (18+(j+exitCarry P 1)/10)%10=8+(j+exitCarry P 1)/10 := by omega
  have hlo : (digits (P++[j,18,6,0,8,6,2,2,2]) 1).reverse =
      2::2::2::6::8::0::7::(8+(j+exitCarry P 1)/10)::
        ((j+exitCarry P 1)%10)::(digits P 1).reverse := by
    simp [digits_append,digits,h18q,h18m]
  have hhi : digits (P++[j,18,6,0,8,6,2,2,2]).reverse 0 =
      2::2::2::6::8::0::6::8::((j+1)%10)::digits P.reverse ((j+1)/10) := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hl : (tableFrame 0).lowIn=1 := rfl
  have hH0 : (tableFrame 0).highLeft0=[3] := rfl
  have hH1 : (tableFrame 0).highLeft1=[4] := rfl
  have hR : (tableFrame 0).highRight0=[] := rfl
  have hTL : (tableFrame 0).targetLeft=[] := rfl
  have hTR : (tableFrame 0).targetRight.length=1 := rfl
  let H := if exitCarry (P++[j,18,6,0,8,6,2,2,2]).reverse 0=0 then
    (tableFrame 0).highLeft0 else (tableFrame 0).highLeft1
  obtain ⟨a,hH⟩ : ∃ a, H=[a] := by
    dsimp only [H]
    split
    · exact ⟨3,hH0⟩
    · exact ⟨4,hH1⟩
  have hw : window (P++[j,18,6,0,8,6,2,2,2]) 1 0 [2] H [] =
      (A++[r,15,6,8,14,8,4,4])++[4] := by
    simpa only [H,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  rw [hH] at hw
  have hh := congrArg (fun C : List Nat => C.reverse.take 9) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.append_assoc,List.take_succ_cons,List.take_zero,
    List.zipWith_cons_cons,List.cons.injEq] at hh
  omega

theorem phase1_fifteen_sixth (A B : List Nat) (r s : Nat)
    (hin : (r+exitCarry A 1)/10=1)
    (h : Accept (leftFrame (tableFrame 1) 0 4 8)
      (A++[r,15,6,8,14,8,4,4]) (B++[s,11,13,17,8,17,8,8])) :
    s=(r+exitCarry A 1)%10+(r+1)%10 := by
  have hlo : (digits (A++[r,15,6,8,14,8,4,4]) 1).reverse =
      4::4::9::4::8::7::6::((r+exitCarry A 1)%10)::(digits A 1).reverse := by
    simp [digits_append,digits,hin]
  have hhi : digits (A++[r,15,6,8,14,8,4,4]).reverse 0 =
      4::4::8::4::9::6::5::((r+1)%10)::digits A.reverse ((r+1)/10) := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hl : (tableFrame 1).lowIn=1 := rfl
  have hH0 : (tableFrame 1).highLeft0=[] := rfl
  have hH1 : (tableFrame 1).highLeft1=[] := rfl
  have hR : (tableFrame 1).highRight0.length=1 := rfl
  have hTL : (tableFrame 1).targetLeft=[] := rfl
  have hTR : (tableFrame 1).targetRight.length=1 := rfl
  have hw : window (A++[r,15,6,8,14,8,4,4]) 1 0 [4] [] [4] =
      (B++[s,11,13,17,8,17,8,8])++[8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  have hh := congrArg (fun C : List Nat => C.reverse.take 9) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
  omega

#print axioms phase0_eighteen_sixth
#print axioms phase1_fifteen_sixth
end UniformCapLeftTailDynamics.ClosingSixEighteenEarlier
