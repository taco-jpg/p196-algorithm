import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFirstCropFive
import P196.NeutralNineCap.EightBulkFirstCropFiveMiddle
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! Necessary actual phase5 zero-two corridor, retaining its prefix
exit1. No extension, returned witness, or independent carry is assumed. -/
namespace NeutralNineCap.EightBulkPhaseFiveZeroTwo
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingZeroTwoFirstImageOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFirstCropFiveMiddle
    `NeutralNineCap.EightBulkFirstCropFiveMiddle.first_image_options))

private theorem odd_five_zero_two (d c : Nat) (hq : (d+c)/10=1) :
    oddTail [d,0,2] c 5=[(d+c)%10+d%10,1,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_six_one_four (u c : Nat) (hu : u≤18) (hc : c≤1) :
    evenTail [u,1,4] c 1 0=[1+(u+c)/10+u%10,5,5] := by
  have hq : (u+c)/10≤1 := by omega
  have hm : (1+(u+c)/10)%10=1+(u+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (1+(u+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem before_zero_two_options (d c u : Nat)
    (hd : d≤18) (hc : c≤1) (hq : (d+c)/10=1)
    (hu : u=(d+c)%10+d%10)
    (hopts : u=1 ∨ u=3 ∨ u=5 ∨ u=10 ∨ u=12 ∨ u=14) :
    (d=10 ∧ c=1 ∧ u=1) ∨ (d=11 ∧ c=1 ∧ u=3) ∨
    (d=12 ∧ c=1 ∧ u=5) ∨ (d=15 ∧ c=0 ∧ u=10) ∨
    (d=16 ∧ c=0 ∧ u=12) ∨ (d=17 ∧ c=0 ∧ u=14) := by
  by_cases hlo : d≤9
  · have hd9 : d=9 := by omega
    have hc1 : c=1 := by omega
    have hu9 : u=9 := by
      simpa only [hd9,hc1,Nat.reduceAdd,Nat.reduceMod] using hu
    rcases hopts with h1|h3|h5|h10|h12|h14 <;> omega
  · have hm : d%10=d-10 := by omega
    have hm' : (d+c)%10=d+c-10 := by omega
    rcases hopts with h1|h3|h5|h10|h12|h14 <;> omega

/-- Eight actual edges narrow the remaining zero-two branch to six
correlated predecessor/carry pairs. The crop output rows and their
actual carry alternatives are retained for further same-clock work. -/
theorem phase5_zero_two_corridor (r : Nat)
    (R5 R6 R7 R8 R9 R10 R11 R12 R13 Q5 : List Nat)
    (hroot : wordAt r 5++R5=Q5++[0,2])
    (hcarry : exitCarry Q5 (lowInAt r 5)=1)
    (h5 : Accept (rightFrameAtCut r 5) (wordAt r 5++R5) (wordAt r 6++R6))
    (h6 : Accept (rightFrameAtCut r 6) (wordAt r 6++R6) (wordAt r 7++R7))
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13)) :
    ∃ P5 d P6 u P7 a P8 P9 P10 z v,
      wordAt r 5++R5=P5++[d,0,2] ∧
      ((d=10 ∧ exitCarry P5 (lowInAt r 5)=1 ∧ u=1) ∨
       (d=11 ∧ exitCarry P5 (lowInAt r 5)=1 ∧ u=3) ∨
       (d=12 ∧ exitCarry P5 (lowInAt r 5)=1 ∧ u=5) ∨
       (d=15 ∧ exitCarry P5 (lowInAt r 5)=0 ∧ u=10) ∨
       (d=16 ∧ exitCarry P5 (lowInAt r 5)=0 ∧ u=12) ∨
       (d=17 ∧ exitCarry P5 (lowInAt r 5)=0 ∧ u=14)) ∧
      wordAt r 6++R6=P6++[u,1,4] ∧
      wordAt r 7++R7=P7++[a,5] ∧
      ((a=2 ∧ exitCarry P7 (lowInAt r 7)=0) ∨
       (a=4 ∧ exitCarry P7 (lowInAt r 7)=1) ∨
       (a=6 ∧ exitCarry P7 (lowInAt r 7)=1)) ∧
      wordAt r 8++R8=P8++[2*a+exitCarry P7 (lowInAt r 7),10,10] ∧
      wordAt r 9++R9=P9++[z,2] ∧ wordAt r 10++R10=P10++[v,4] ∧
      ((a=4 ∧ exitCarry P8 (lowInAt r 8)=0 ∧
          z=0 ∧ exitCarry P9 (lowInAt r 9)=1 ∧ v=1) ∨
       ((a=2 ∨ a=6) ∧ z=5 ∧ exitCarry P9 (lowInAt r 9)=0 ∧ v=10)) := by
  have hQne : Q5≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat Q5 with hz|⟨P5,d,hP5⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP5
    have hs5 : wordAt r 5++R5=P5++[d,0,2] := by
      simpa only [hP5,List.append_assoc,List.singleton_append] using hroot
    have hd : d≤18 := h5.1 d (by rw [hs5]; simp)
    let c := exitCarry P5 (lowInAt r 5)
    have hc : c≤1 := exit_bound P5 (lowInAt r 5) (lowInAt_le r 5)
      (fun x hx => h5.1 x (by rw [hs5]; exact List.mem_append_left [d,0,2] hx))
    have hq : (d+c)/10=1 := by
      rw [hP5,exit_append] at hcarry
      simpa only [exitCarry,c] using hcarry
    let u := (d+c)%10+d%10
    have hw5 := existingCorridorRefinementWindow5 r
      (wordAt r 5++R5) (wordAt r 6++R6) h5
    rw [hs5] at hw5
    obtain ⟨P6,hP6⟩ := odd_window_split P5 [d,0,2] (lowInAt r 5) 5
    have hs6 : wordAt r 6++R6=P6++[u,1,4] := by
      have he := hP6.symm.trans hw5
      change P6++oddTail [d,0,2] c 5=(wordAt r 6++R6)++[10] at he
      rw [odd_five_zero_two d c hq] at he
      have hh : (P6++[u,1,4])++[10]=(wordAt r 6++R6)++[10] := by
        simpa only [u,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hu : u≤18 := h6.1 u (by rw [hs6]; simp)
    let e := exitCarry P6 (lowInAt r 6)
    have he : e≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6)
      (fun x hx => h6.1 x (by rw [hs6]; exact List.mem_append_left [u,1,4] hx))
    let v7 := 1+(u+e)/10+u%10
    have hw6 := existingCorridorRefinementWindow6 r
      (wordAt r 6++R6) (wordAt r 7++R7) h6
    rw [hs6] at hw6
    obtain ⟨W,hW⟩ := even_window_split P6 [1,4] u
      (lowInAt r 6) 1 0 (highAAt r 6)
    have hs7 : wordAt r 7++R7=W++[v7,5] := by
      have hh := hW.symm.trans (by simpa only [Nat.zero_add] using hw6)
      change W++evenTail [u,1,4] e 1 0=(wordAt r 7++R7)++[5] at hh
      rw [even_six_one_four u e hu he] at hh
      have heq : (W++[v7,5])++[5]=(wordAt r 7++R7)++[5] := by
        simpa only [v7,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right heq).symm
    have hroot7 : wordAt r 7++R7=(W++[v7])++[5] := by
      simpa only [List.append_assoc,List.singleton_append] using hs7
    obtain ⟨P7,a,P8,P9,P10,z,v,hX7,hopts,hX8,hX9,hX10,hlater⟩ :=
      EightBulkFirstCropFive.first_crop_five_extension r
        R7 R8 R9 R10 R11 R12 R13 (W++[v7]) hroot7 h7 h8 h9 h10 h11 h12
    have hva : v7=a := by
      have hcat : (W++[v7])++[5]=(P7++[a])++[5] := by
        simpa only [List.append_assoc,List.singleton_append] using hs7.symm.trans hX7
      have hh := congrArg (fun L : List Nat => L.getLastD 0)
        (List.append_cancel_right hcat)
      simpa only [List.getLastD_concat] using hh
    have hvo : v7=2 ∨ v7=4 ∨ v7=6 := by
      rcases hopts with h2|h4|h6 <;> omega
    have huopts := existingZeroTwoFirstImageOptions u e 1 v7
      hu he (Or.inl rfl) rfl hvo
    have hdopts := before_zero_two_options d c u hd hc hq rfl huopts
    exact ⟨P5,d,P6,u,P7,a,P8,P9,P10,z,v,hs5,hdopts,hs6,hX7,
      hopts,hX8,hX9,hX10,hlater⟩

#print axioms phase5_zero_two_corridor
end NeutralNineCap.EightBulkPhaseFiveZeroTwo
