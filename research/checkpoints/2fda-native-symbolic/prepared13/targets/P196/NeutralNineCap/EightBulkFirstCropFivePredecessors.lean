import P196.NeutralNineCap.EightBulkFirstCropFive
import P196.NeutralNineCap.EightBulkFirstCropFiveMiddle

/-! Correlated actual phase9 predecessors in the first-crop terminal5
route. The phase10 alphabet is reused, and the same actual prefix exit
determines both the phase9 branch and its inverse. No independent carry
or altered source family is introduced. -/
namespace NeutralNineCap.EightBulkFirstCropFivePredecessors

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkFirstCropFive
open NeutralNineCap.EightBulkFirstCropFiveMiddle

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PrefixOptions (j x c : Nat) : Prop :=
  ((x=10*(1-j) ∨ x=10*(1-j)+1 ∨ x=10*(1-j)+2) ∧ c=1) ∨
  ((x=10*(1-j)+5 ∨ x=10*(1-j)+6 ∨ x=10*(1-j)+7) ∧ c=0)

private theorem odd_branch (x c j : Nat) (hj : j≤1)
    (hq : (x+c)/10=1-j) :
    oddTail [x,5*j,2] c 5=[(x+c)%10+x%10,1+9*j,4,10] := by
  have hjbits : j=0 ∨ j=1 := by omega
  rcases hjbits with rfl|rfl
  all_goals simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem inverse_branch (x c j a : Nat)
    (hx : x≤18) (hc : c≤1) (hj : j≤1)
    (hq : (x+c)/10=1-j)
    (ha : (x+c)%10+x%10=a) (haopts : a∈[1,3,5,10,12,14]) :
    PrefixOptions j x c := by
  have hjbits : j=0 ∨ j=1 := by omega
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at haopts
  rcases hjbits with rfl|rfl
  · have hq1 : (x+c)/10=1 := by simpa only [Nat.sub_zero] using hq
    by_cases hx10 : 10≤x
    · have hm : x%10=x-10 := by omega
      have hm' : (x+c)%10=x+c-10 := by omega
      simp only [PrefixOptions,Nat.sub_zero,Nat.mul_one,Nat.reduceAdd]
      rcases haopts with h1|h3|h5|h10|h12|h14 <;> omega
    · have hx9 : x=9 := by omega
      have hc1 : c=1 := by omega
      have ha9 : a=9 := by
        simpa only [hx9,hc1,Nat.reduceAdd,Nat.reduceMod] using ha.symm
      rcases haopts with h1|h3|h5|h10|h12|h14 <;> omega
  · have hq0 : (x+c)/10=0 := by simpa only [Nat.sub_self] using hq
    have hxc : x+c<10 := by omega
    have hm : x%10=x := Nat.mod_eq_of_lt (by omega)
    have hm' : (x+c)%10=x+c := Nat.mod_eq_of_lt hxc
    simp only [PrefixOptions,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    rcases haopts with h1|h3|h5|h10|h12|h14 <;> omega

/-- Six complete actual edges. j=0 is the zero-two branch with prefix
exit1; j=1 is the five-two branch with prefix exit0. -/
theorem phase9_zero_or_five_two_predecessor (r : Nat)
    (R9 R10 R11 R12 R13 R14 R15 Q9 : List Nat) (j : Nat)
    (hj : j≤1)
    (hroot : wordAt r 9++R9=Q9++[5*j,2])
    (hcarry : exitCarry Q9 (lowInAt r 9)=1-j)
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13))
    (h13 : Accept (rightFrameAtCut r 13) (wordAt r 13++R13) (wordAt r 14++R14))
    (h14 : Accept (rightFrameAtCut r 14) (wordAt r 14++R14) (wordAt r 15++R15)) :
    ∃ P9 x P10 a,
      wordAt r 9++R9=P9++[x,5*j,2] ∧
      PrefixOptions j x (exitCarry P9 (lowInAt r 9)) ∧
      wordAt r 10++R10=P10++[a,1+9*j,4] ∧ a∈[1,3,5,10,12,14] := by
  have hQne : Q9≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat Q9 with hz|⟨P9,x,hP9⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP9
    have hs9 : wordAt r 9++R9=P9++[x,5*j,2] := by
      simpa only [hP9,List.append_assoc,List.singleton_append] using hroot
    have hx : x≤18 := h9.1 x (by rw [hs9]; simp)
    let c := exitCarry P9 (lowInAt r 9)
    have hc : c≤1 := exit_bound P9 (lowInAt r 9) (lowInAt_le r 9)
      (fun y hy => h9.1 y (by rw [hs9]; exact List.mem_append_left [x,5*j,2] hy))
    have hq : (x+c)/10=1-j := by
      rw [hP9,exit_append] at hcarry
      simpa only [exitCarry,c] using hcarry
    let a := (x+c)%10+x%10
    have hw9 := existingCorridorAdvanceWindow9 r
      (wordAt r 9++R9) (wordAt r 10++R10) h9
    rw [hs9] at hw9
    obtain ⟨P10,hP10⟩ := odd_window_split P9 [x,5*j,2] (lowInAt r 9) 5
    have hs10 : wordAt r 10++R10=P10++[a,1+9*j,4] := by
      have he := hP10.symm.trans hw9
      change P10++oddTail [x,5*j,2] c 5=(wordAt r 10++R10)++[10] at he
      rw [odd_branch x c j hj hq] at he
      have hh : (P10++[a,1+9*j,4])++[10]=(wordAt r 10++R10)++[10] := by
        simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hx10 : 1+9*j=1 ∨ 1+9*j=10 := by omega
    have haopts := (phase10_one_or_ten_four r P10 a (1+9*j) hx10
      (wordAt r 11++R11) (wordAt r 12++R12) (wordAt r 13++R13)
      (wordAt r 14++R14) (wordAt r 15++R15)
      (by rw [←hs10]; exact h10) h11 h12 h13 h14).1
    exact ⟨P9,x,P10,a,hs9,inverse_branch x c j a hx hc hj hq rfl haopts,hs10,haopts⟩

/-- The real moving crop supplies the branch bit and its actual inlet.
The additional predecessor restrictions use all eight actual edges7..14. -/
theorem first_crop_five_phase9_predecessors (r : Nat)
    (R7 R8 R9 R10 R11 R12 R13 R14 R15 Q7 : List Nat)
    (hroot : wordAt r 7++R7=Q7++[5])
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13))
    (h13 : Accept (rightFrameAtCut r 13) (wordAt r 13++R13) (wordAt r 14++R14))
    (h14 : Accept (rightFrameAtCut r 14) (wordAt r 14++R14) (wordAt r 15++R15)) :
    ∃ j P9 x P10 a, j≤1 ∧
      wordAt r 9++R9=P9++[x,5*j,2] ∧
      PrefixOptions j x (exitCarry P9 (lowInAt r 9)) ∧
      wordAt r 10++R10=P10++[a,1+9*j,4] ∧ a∈[1,3,5,10,12,14] := by
  obtain ⟨_,_,_,Q9,_,z,_,_,_,_,hs9,_,hcases⟩ :=
    first_crop_five_extension r R7 R8 R9 R10 R11 R12 R13 Q7
      hroot h7 h8 h9 h10 h11 h12
  rcases hcases with ⟨_,_,hz,hc,_⟩|⟨_,hz,hc,_⟩
  · have hs9' : wordAt r 9++R9=Q9++[5*0,2] := by
      simpa only [hz,Nat.mul_zero] using hs9
    have hc' : exitCarry Q9 (lowInAt r 9)=1-0 := by
      simpa only [Nat.sub_zero] using hc
    obtain ⟨P9,x,P10,a,hrow9,hopts,hrow10,ha⟩ :=
      phase9_zero_or_five_two_predecessor r R9 R10 R11 R12 R13 R14 R15 Q9 0
        (by decide) hs9' hc' h9 h10 h11 h12 h13 h14
    exact ⟨0,P9,x,P10,a,by decide,hrow9,hopts,hrow10,ha⟩
  · have hs9' : wordAt r 9++R9=Q9++[5*1,2] := by
      simpa only [hz,Nat.mul_one] using hs9
    have hc' : exitCarry Q9 (lowInAt r 9)=1-1 := by
      simpa only [Nat.sub_self] using hc
    obtain ⟨P9,x,P10,a,hrow9,hopts,hrow10,ha⟩ :=
      phase9_zero_or_five_two_predecessor r R9 R10 R11 R12 R13 R14 R15 Q9 1
        (by decide) hs9' hc' h9 h10 h11 h12 h13 h14
    exact ⟨1,P9,x,P10,a,by decide,hrow9,hopts,hrow10,ha⟩

/-- A positive whole-clock return supplies exactly these actual edges;
the original family and its original indices remain unchanged. -/
theorem returning_first_crop_five_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q7 : List Nat) (hroot : word 7++R 7=Q7++[5]) :
    ∃ j P9 x P10 a, j≤1 ∧
      word 9++R 9=P9++[x,5*j,2] ∧
      PrefixOptions j x (exitCarry P9 (lowInAt 0 9)) ∧
      word 10++R 10=P10++[a,1+9*j,4] ∧ a∈[1,3,5,10,12,14] := by
  exact first_crop_five_phase9_predecessors 0
    (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15) Q7 hroot
    (existingCorridorMiddleEdge k R hk h 7 (by decide))
    (existingCorridorMiddleEdge k R hk h 8 (by decide))
    (existingCorridorMiddleEdge k R hk h 9 (by decide))
    (existingCorridorMiddleEdge k R hk h 10 (by decide))
    (existingCorridorMiddleEdge k R hk h 11 (by decide))
    (existingCorridorMiddleEdge k R hk h 12 (by decide))
    (existingCorridorMiddleEdge k R hk h 13 (by decide))
    (existingCorridorMiddleEdge k R hk h 14 (by decide))

#print axioms phase9_zero_or_five_two_predecessor
#print axioms first_crop_five_phase9_predecessors
#print axioms returning_first_crop_five_predecessors
end NeutralNineCap.EightBulkFirstCropFivePredecessors
