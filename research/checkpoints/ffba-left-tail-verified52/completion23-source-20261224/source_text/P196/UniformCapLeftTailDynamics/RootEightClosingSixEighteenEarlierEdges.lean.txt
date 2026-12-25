import P196.UniformCapLeftTailDynamics.FourthTail

/-! Two necessary raw opening equations for the original sixth-eighteen arm.
The complete source and target windows remain in Accept. In particular the
prefix P may be empty; the selected physical phase2 pad remains 4 or 5. -/
namespace UniformCapLeftTailDynamics.ClosingSixEighteenEarlier
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem phase2_eleven_fifth_exact (P Z : List Nat) (s n v w z x : Nat)
    (h : Accept (leftFrame (tableFrame 2) 0 8 16)
      (P++[s,11,13,17,8,17,8,8]) (Z++[n,v,w,z,x,16,16])) :
    n=1+(s+exitCarry P 0)/10+(s+1)%10 := by
  have hs : s≤18 := h.1 _ (by simp)
  have hP : bounded P := by
    intro a ha
    exact h.1 a (List.mem_append_left _ ha)
  have ha : exitCarry P 0≤1 := exit_bound P 0 (by decide) hP
  have hq : (s+exitCarry P 0)/10≤1 := by omega
  have h11q : (11+(s+exitCarry P 0)/10)/10=1 := by omega
  have h11m : (11+(s+exitCarry P 0)/10)%10=1+(s+exitCarry P 0)/10 := by omega
  have hlo : (digits (P++[s,11,13,17,8,17,8,8]) 0).reverse =
      8::9::7::9::8::4::(1+(s+exitCarry P 0)/10)::
        ((s+exitCarry P 0)%10)::(digits P 0).reverse := by
    simp [digits_append,digits,h11q,h11m]
  have hhi : digits (P++[s,11,13,17,8,17,8,8]).reverse 0 =
      8::8::7::9::7::4::2::((s+1)%10)::digits P.reverse ((s+1)/10) := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hl : (tableFrame 2).lowIn=0 := rfl
  have hH0 : (tableFrame 2).highLeft0=[4] := rfl
  have hH1 : (tableFrame 2).highLeft1=[5] := rfl
  have hR : (tableFrame 2).highRight0=[] := rfl
  have hTL : (tableFrame 2).targetLeft=[] := rfl
  have hTR : (tableFrame 2).targetRight.length=1 := rfl
  let A := if exitCarry (P++[s,11,13,17,8,17,8,8]).reverse 0=0 then
    (tableFrame 2).highLeft0 else (tableFrame 2).highLeft1
  obtain ⟨a,hA⟩ : ∃ a, A=[a] := by
    dsimp only [A]
    split
    · exact ⟨4,hH0⟩
    · exact ⟨5,hH1⟩
  have hw : window (P++[s,11,13,17,8,17,8,8]) 0 0 [8] A [] =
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

theorem phase2_eleven_fifth_bound (P Z : List Nat) (s n v w z x : Nat)
    (h : Accept (leftFrame (tableFrame 2) 0 8 16)
      (P++[s,11,13,17,8,17,8,8]) (Z++[n,v,w,z,x,16,16])) :
    n≤11 := by
  have hs : s≤18 := h.1 _ (by simp)
  have hP : bounded P := by
    intro a ha
    exact h.1 a (List.mem_append_left _ ha)
  have ha : exitCarry P 0≤1 := exit_bound P 0 (by decide) hP
  have hq : (s+exitCarry P 0)/10≤1 := by omega
  have hr : (s+1)%10<10 := Nat.mod_lt _ (by decide)
  have hn := phase2_eleven_fifth_exact P Z s n v w z x h
  omega

theorem phase3_six_fifth_output (P Z : List Nat) (n m v w z x : Nat)
    (h : Accept (leftFrame (tableFrame 3) 1 7 14)
      (P++[n,6,12,16,16,16,16]) (Z++[m,v,w,z,x,14,14])) :
    m=(n+exitCarry P 1)%10+n%10 := by
  have hn : n≤18 := h.1 _ (by simp)
  have hP : bounded P := by
    intro a ha
    exact h.1 a (List.mem_append_left _ ha)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hP
  have hq : (n+exitCarry P 1)/10≤1 := by omega
  have h6q : (6+(n+exitCarry P 1)/10)/10=0 := by omega
  have h6m : (6+(n+exitCarry P 1)/10)%10=6+(n+exitCarry P 1)/10 := by omega
  have hlo : (digits (P++[n,6,12,16,16,16,16]) 1).reverse =
      7::7::7::7::2::(6+(n+exitCarry P 1)/10)::
        ((n+exitCarry P 1)%10)::(digits P 1).reverse := by
    simp [digits_append,digits,h6q,h6m]
  have hhi : digits (P++[n,6,12,16,16,16,16]).reverse 1 =
      7::7::7::7::3::7::(n%10)::digits P.reverse (n/10) := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hl : (tableFrame 3).lowIn=1 := rfl
  have hH0 : (tableFrame 3).highLeft0=[] := rfl
  have hH1 : (tableFrame 3).highLeft1=[] := rfl
  have hR : (tableFrame 3).highRight0.length=1 := rfl
  have hTL : (tableFrame 3).targetLeft=[] := rfl
  have hTR : (tableFrame 3).targetRight.length=1 := rfl
  have hw : window (P++[n,6,12,16,16,16,16]) 1 1 [7] [] [7] =
      (Z++[m,v,w,z,x,14,14])++[14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  have hh := congrArg (fun B : List Nat => B.reverse.take 8) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.append_assoc,List.take_succ_cons,List.take_zero,
    List.zipWith_cons_cons,List.cons.injEq] at hh
  omega

#print axioms phase2_eleven_fifth_exact
#print axioms phase2_eleven_fifth_bound
#print axioms phase3_six_fifth_output
end UniformCapLeftTailDynamics.ClosingSixEighteenEarlier
