import Lean.PrivateName
import P196.NeutralNineCap.EightBulkNineFiveFive

/-! A uniform necessary predecessor restriction for the original full
root suffix [5,5,1,4]. Complete opening rows identify each prefix before
the first moving crop. The crop inverse keeps its actual outgoing carry.
No independent cap, freely chosen carry stream, width bound, or finite
search is used. This source does not exclude the entire root family. -/
namespace NeutralNineCap.EightBulkFiveFivePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingGeneralFiveFivePrefixBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkNineFiveFive
    `NeutralNineCap.EightBulkNineFiveFive.prefix_bound))
macro "existingGeneralFiveFiveTerminalSix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkNineFiveFive
    `NeutralNineCap.EightBulkNineFiveFive.actual_terminal_six))
macro "existingGeneralFiveFiveResetImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image5))
macro "existingGeneralFiveFiveFourthOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenArithmetic
    `NeutralNineCap.EightBulkFourThirteenArithmetic.fourth_source_options))

def ThirdOptions (b c : Nat) : Prop :=
  b=2 ∨ (b=4 ∧ c=1) ∨ (b=6 ∧ c=1) ∨ (b=7 ∧ c=0)

def FifthOptions (e c : Nat) : Prop :=
  (e=0 ∧ c=1) ∨ (e=1 ∧ c=1) ∨ (e=5 ∧ c=0) ∨ (e=6 ∧ c=0)

/-- Prefixes belong to the same original rows, including phase7 before
the actual crop. These are necessary conditions, not a smaller return. -/
def CropProfile (R : Nat → List Nat) : Prop :=
  ∃ P3 P5 P7 : List Nat, ∃ b e g : Nat,
    word 3++R 3=P3++[b,5,5] ∧
    ThirdOptions b (exitCarry P3 0) ∧
    (b+exitCarry P3 0)/10=0 ∧
    word 5++R 5=P5++[e,2] ∧
    FifthOptions e (exitCarry P5 0) ∧
    (e+exitCarry P5 0)/10=0 ∧
    word 7++R 7=P7++[g] ∧
    (g=5 ∨ g=7) ∧ exitCarry P7 (lowInAt 0 7)=0

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem reset_bound (a c : Nat) (h : (a+c)/10=0) : a≤9 := by omega

private theorem div_ten_one (a : Nat) (ha : 10≤a) (hb : a≤19) :
    a/10=1 := by omega

private theorem mod_ten_large (a : Nat) (ha : 10≤a) (hb : a≤19) :
    a%10=a-10 := by omega

private theorem ten_border_reset (q : Nat) (h : 10+q=10) : q=0 := by omega

private theorem short_image0 (c : Nat) (hc : c≤1) :
    evenTail [5,5,1,4] c 1 0=[10,6,5,5] := by
  have hq : (5+c)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq]

private theorem short_image1 (c : Nat) (hc : c≤1) :
    oddTail [10,6,5] c 5=[c,13,10,10] := by
  have hq : (10+c)/10=1 := div_ten_one _ (by omega) (by omega)
  have hm : (10+c)%10=c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm]

private theorem short_image2 (a c : Nat) (ha : a≤1) (hc : c≤1) :
    evenTail [a,13,10] c 1 0=[4+a,5,2] := by
  have hq : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hm] <;> omega

private theorem short_image3 (a c : Nat) (ha : a≤1) (hc : c≤1) :
    oddTail [4+a,5] c 2=[8+2*a+c,10,4] := by
  have hq : (4+a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+a+c)%10=4+a+c := Nat.mod_eq_of_lt (by omega)
  have hm' : (4+a)%10=4+a := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hm'] <;> omega

private theorem short_image4 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,10] c 0 4=[(a+c)/10+(a+1)%10,5] := by
  have hq := quotient_bound a c ha hc
  have hm : (10+(a+c)/10)%10=(a+c)/10 := by omega
  have hd : (10+(a+c)/10)/10=1 := div_ten_one _ (by omega) (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem short_image5 (a c : Nat) :
    oddTail [a] c 5=[(a+c)%10+a%10,10+(a+c)/10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem short_selection (c1 c3 c4 c5 w : Nat)
    (hc1 : c1≤1) (hc3 : c3≤1) (hc4 : c4≤1) (hc5 : c5≤1)
    (hw : w=(8+2*c1+c3+c4)/10+(8+2*c1+c3+1)%10)
    (hreset : (w+c5)/10=0)
    (ht : (w+c5)%10+w%10=4 ∨ (w+c5)%10+w%10=13) :
    c1=1 ∧ c3=0 ∧ w=2 ∧ c5=0 := by
  have hlt : w+c5<10 := by omega
  have hm : (w+c5)%10=w+c5 := Nat.mod_eq_of_lt hlt
  have hm' : w%10=w := Nat.mod_eq_of_lt (by omega)
  have ht' : 2*w+c5=4 ∨ 2*w+c5=13 := by
    rw [hm,hm'] at ht
    rcases ht with h4|h13 <;> omega
  have h8 : (8+c4)/10=0 := Nat.div_eq_of_lt (by omega)
  have h9 : (9+c4)/10=c4 := by
    rcases bit_options c4 hc4 with rfl|rfl <;> decide
  have h10 : (10+c4)/10=1 := div_ten_one _ (by omega) (by omega)
  have h11 : (11+c4)/10=1 := div_ten_one _ (by omega) (by omega)
  rcases bit_options c1 hc1 with rfl|rfl <;>
    rcases bit_options c3 hc3 with rfl|rfl <;>
    simp only [Nat.reduceMul,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,h8,h9,h10,h11] at hw <;>
    rcases ht' with ht'|ht' <;> omega

private theorem long_image0 (z c : Nat) (hz : z≤18) (hc : c≤1) :
    evenTail [z,5,5,1,4] c 1 0=
      [5+(z+c)/10+z%10,10,6,5,5] := by
  have hq := quotient_bound z c hz hc
  have hm : (5+(z+c)/10)%10=5+(z+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (5+(z+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem long_image1 (a c : Nat) (hq : (a+c)/10=1) :
    oddTail [a,10,6,5] c 5=
      [(a+c)%10+(a+1)%10,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem long_image2 (b c : Nat) (hb : b≤18) (hc : c≤1) :
    evenTail [b,1,13,10] c 1 0=
      [1+(b+c)/10+b%10,5,5,2] := by
  have hq := quotient_bound b c hb hc
  have hm : (1+(b+c)/10)%10=1+(b+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (1+(b+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem first_bound (z c a : Nat) (hz : z≤18) (hc : c≤1)
    (ha : a=5+(z+c)/10+z%10) : a≤15 := by
  have hq := quotient_bound z c hz hc
  have hm := Nat.mod_lt z (by decide : 0<10)
  omega

private theorem third_positive (b c d : Nat)
    (hd : d=1+(b+c)/10+b%10) : 1≤d := by omega

private theorem third_source_options (b c d : Nat)
    (hb : 1≤b) (hc : c≤1) (hd : d=2*b+c)
    (hopts : d=0 ∨ d=4 ∨ d=5 ∨ d=9 ∨ d=13 ∨ d=14) :
    ThirdOptions b c := by
  unfold ThirdOptions
  rcases hopts with h0|h4|h5|h9|h13|h14 <;> omega

private theorem third_values (b c : Nat) (h : ThirdOptions b c) :
    b=2 ∨ b=4 ∨ b=6 ∨ b=7 := by
  rcases h with h2|h4|h6|h7
  · exact Or.inl h2
  · exact Or.inr (Or.inl h4.1)
  · exact Or.inr (Or.inr (Or.inl h6.1))
  · exact Or.inr (Or.inr (Or.inr h7.1))

private theorem second_source_options (b c d : Nat)
    (hb : b≤18) (hc : c≤1)
    (hd : d=1+(b+c)/10+b%10)
    (hopts : d=2 ∨ d=4 ∨ d=6 ∨ d=7) :
    b=1 ∨ b=3 ∨ b=5 ∨ b=6 ∨ b=10 ∨ b=12 ∨ b=14 ∨ b=15 := by
  by_cases hlo : b≤8
  · have hq : (b+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : b%10=b := Nat.mod_eq_of_lt (by omega)
    rcases hopts with h2|h4|h6|h7 <;> omega
  · by_cases h9 : b=9
    · have hm : b%10=9 := by omega
      rcases hopts with h2|h4|h6|h7 <;> omega
    · have hq : (b+c)/10=1 := div_ten_one _ (by omega) (by omega)
      have hm : b%10=b-10 := mod_ten_large _ (by omega) (by omega)
      rcases hopts with h2|h4|h6|h7 <;> omega

private theorem first_source_options (a c b : Nat)
    (ha : a≤15) (hc : c≤1) (hcarry : (a+c)/10=1)
    (hb : b=(a+c)%10+(a+1)%10)
    (hopts : b=1 ∨ b=3 ∨ b=5 ∨ b=6 ∨ b=10 ∨ b=12 ∨ b=14 ∨ b=15) :
    a=10 ∨ a=11 ∨ a=12 ∨ a=14 ∨ a=15 := by
  have halo : 9≤a := by omega
  by_cases h9 : a=9
  · have hc1 : c=1 := by omega
    have hb0 : b=0 := by simpa only [h9,hc1,Nat.reduceAdd,Nat.reduceMod] using hb
    rcases hopts with h1|h3|h5|h6|h10|h12|h14|h15 <;> omega
  · have hm : (a+c)%10=a+c-10 := mod_ten_large _ (by omega) (by omega)
    have hm' : (a+1)%10=a+1-10 := mod_ten_large _ (by omega) (by omega)
    rcases hopts with h1|h3|h5|h6|h10|h12|h14|h15 <;> omega

private theorem original_source_options (z c a : Nat)
    (hz : z≤18) (hc : c≤1) (ha : a=5+(z+c)/10+z%10)
    (hopts : a=10 ∨ a=11 ∨ a=12 ∨ a=14 ∨ a=15)
    (h9 : z=9 → c=0) :
    z∈[5,6,7,9,14,15,16,18] ∧
      (z+c)/10+z%10∈[5,6,7,9] := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  by_cases hlo : z≤8
  · have hq : (z+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : z%10=z := Nat.mod_eq_of_lt (by omega)
    rcases hopts with h10|h11|h12|h14|h15 <;> omega
  · by_cases hz9 : z=9
    · have hc0 := h9 hz9
      subst z
      subst c
      decide
    · have hq : (z+c)/10=1 := div_ten_one _ (by omega) (by omega)
      have hm : z%10=z-10 := mod_ten_large _ (by omega) (by omega)
      rcases hopts with h10|h11|h12|h14|h15 <;> omega

private theorem crop_zero_values (g c : Nat) (hc : c=0)
    (hp : (g=0 ∧ c=1) ∨ (g=2 ∧ c=1) ∨
      (g=5 ∧ c=0) ∨ (g=7 ∧ c=0)) : g=5 ∨ g=7 := by
  rcases hp with h0|h2|h5|h7 <;> omega

private theorem short_profile
    (X : Nat → List Nat) (C J : Nat → Nat)
    (hW : OpeningWindows X C J)
    (h6 : ∀ Q a, X 6=Q++[a] → a=4 ∨ a=13)
    (P : List Nat) (hroot : X 0=P++[5,5,1,4]) :
    ∃ Q1 Q3 Q5 : List Nat,
      X 1=Q1++[10,6,5] ∧
      X 3=Q3++[5,5] ∧
      X 5=Q5++[2] ∧
      exitCarry Q1 (C 1)=1 ∧
      exitCarry Q3 (C 3)=0 ∧
      exitCarry Q5 (C 5)=0 := by
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 :=
    existingGeneralFiveFivePrefixBound X C J hW 0 (by decide) P _ hroot
  obtain ⟨Q1,hw0⟩ := even_window_split P [5,1,4] 5 (C 0) 1 0 (J 0)
  have h1 : X 1=Q1++[10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change Q1++evenTail [5,5,1,4] c0 1 0=X 1++[5] at he
    rw [short_image0 c0 hc0] at he
    have hh : (Q1++[10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry Q1 (C 1)
  have hc1 : c1≤1 :=
    existingGeneralFiveFivePrefixBound X C J hW 1 (by decide) Q1 _ h1
  obtain ⟨Q2,hw1⟩ := odd_window_split Q1 [10,6,5] (C 1) 5
  have h2 : X 2=Q2++[c1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change Q2++oddTail [10,6,5] c1 5=X 2++[10] at he
    rw [short_image1 c1 hc1] at he
    have hh : (Q2++[c1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry Q2 (C 2)
  have hc2 : c2≤1 :=
    existingGeneralFiveFivePrefixBound X C J hW 2 (by decide) Q2 _ h2
  obtain ⟨Q3,hw2⟩ := even_window_split Q2 [13,10] c1 (C 2) 1 0 (J 2)
  have h3 : X 3=Q3++[4+c1,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change Q3++evenTail [c1,13,10] c2 1 0=X 3++[2] at he
    rw [short_image2 c1 c2 hc1 hc2] at he
    have hh : (Q3++[4+c1,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry Q3 (C 3)
  have hc3 : c3≤1 :=
    existingGeneralFiveFivePrefixBound X C J hW 3 (by decide) Q3 _ h3
  let H := 8+2*c1+c3
  obtain ⟨Q4,hw3⟩ := odd_window_split Q3 [4+c1,5] (C 3) 2
  have h4 : X 4=Q4++[H,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change Q4++oddTail [4+c1,5] c3 2=X 4++[4] at he
    rw [short_image3 c1 c3 hc1 hc3] at he
    have hh : (Q4++[H,10])++[4]=X 4++[4] := by
      simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hH : H≤18 := hW.source_bounded 4 (by decide) H (by rw [h4]; simp)
  let c4 := exitCarry Q4 (C 4)
  have hc4 : c4≤1 :=
    existingGeneralFiveFivePrefixBound X C J hW 4 (by decide) Q4 _ h4
  let w := (H+c4)/10+(H+1)%10
  obtain ⟨Q5,hw4⟩ := even_window_split Q4 [10] H (C 4) 0 4 (J 4)
  have h5 : X 5=Q5++[w] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change Q5++evenTail [H,10] c4 0 4=X 5++[5] at he
    rw [short_image4 H c4 hH hc4] at he
    have hh : (Q5++[w])++[5]=X 5++[5] := by
      simpa only [w,List.append_assoc,List.singleton_append] using he
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry Q5 (C 5)
  have hc5 : c5≤1 :=
    existingGeneralFiveFivePrefixBound X C J hW 5 (by decide) Q5 _ h5
  let f := (w+c5)%10+w%10
  let q := (w+c5)/10
  obtain ⟨Q6,hw5⟩ := odd_window_split Q5 [w] (C 5) 5
  have he5 : (Q6++[f])++[10+q]=X 6++[10] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change Q6++oddTail [w] c5 5=X 6++[10] at he
    rw [short_image5] at he
    simpa only [f,q,List.append_assoc,List.singleton_append] using he
  have hlast : 10+q=10 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) he5
    simpa only [List.getLastD_concat] using hh
  have hq0 : q=0 := ten_border_reset q hlast
  have h6row : X 6=Q6++[f] := by
    rw [hq0,Nat.add_zero] at he5
    exact (List.append_cancel_right he5).symm
  have ht := h6 Q6 f h6row
  have selected := short_selection c1 c3 c4 c5 w
    hc1 hc3 hc4 hc5 rfl hq0 ht
  refine ⟨Q1,Q3,Q5,h1,?_,?_,selected.1,selected.2.1,selected.2.2.2⟩
  · simpa only [selected.1,Nat.reduceAdd] using h3
  · simpa only [selected.2.2.1] using h5

/-- The coefficient immediately before the general [5,5,1,4] tail
has eight possible values. Its normalized first image has four values;
the actual phase3, phase5, and moving-crop prefix carries remain linked
to the same original family. -/
theorem returning_full_five_five_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z : Nat)
    (hroot : word 0++R 0=P++[z,5,5,1,4]) :
    z∈[5,6,7,9,14,15,16,18] ∧
      (z+exitCarry P 1)/10+z%10∈[5,6,7,9] ∧ CropProfile R := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[z,5,5,1,4] at hroot
  have hshort : X 0=(P++[z])++[5,5,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hterminal (Q : List Nat) (a : Nat) (hs : X 6=Q++[a]) :
      a=4 ∨ a=13 :=
    existingGeneralFiveFiveTerminalSix k R hk h Q a hs
  obtain ⟨Q1,Q3,Q5,hQ1,hQ3,hQ5,hcQ1,hcQ3,hcQ5⟩ :=
    short_profile X C (fun _ => 9) hW hterminal (P++[z]) hshort
  have hz : z≤18 := hW.source_bounded 0 (by decide) z (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 0 (by decide) P _ hroot
  let a := 5+(z+c0)/10+z%10
  have ha15 : a≤15 := first_bound z c0 a hz hc0 rfl
  obtain ⟨P1,hw0⟩ := even_window_split P [5,5,1,4] z (C 0) 1 0 9
  have h1 : X 1=P1++[a,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [z,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [long_image0 z c0 hz hc0] at he
    have hh : (P1++[a,10,6,5])++[5]=X 1++[5] := by
      simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 1 (by decide) P1 _ h1
  have hp1 : Q1=P1++[a] := by
    have he : Q1++[10,6,5]=(P1++[a])++[10,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right he
  have hcarry1 : (a+c1)/10=1 := by
    rw [hp1,exit_append] at hcQ1
    simpa only [exitCarry,c1] using hcQ1
  let b := (a+c1)%10+(a+1)%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [a,10,6,5] (C 1) 5
  have h2 : X 2=P2++[b,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [a,10,6,5] c1 5=X 2++[10] at he
    rw [long_image1 a c1 hcarry1] at he
    have hh : (P2++[b,1,13,10])++[10]=X 2++[10] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hb : b≤18 := hW.source_bounded 2 (by decide) b (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 2 (by decide) P2 _ h2
  let d := 1+(b+c2)/10+b%10
  have hdpos : 1≤d := third_positive b c2 d rfl
  obtain ⟨P3,hw2⟩ := even_window_split P2 [1,13,10] b (C 2) 1 0 9
  have h3 : X 3=P3++[d,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [b,1,13,10] c2 1 0=X 3++[2] at he
    rw [long_image2 b c2 hb hc2] at he
    have hh : (P3++[d,5,5])++[2]=X 3++[2] := by
      simpa only [d,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 3 (by decide) P3 _ h3
  have hp3 : Q3=P3++[d] := by
    have he : Q3++[5,5]=(P3++[d])++[5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right he
  have hreset3 : (d+c3)/10=0 := by
    rw [hp3,exit_append] at hcQ3
    simpa only [exitCarry,c3] using hcQ3
  have hd9 : d≤9 := reset_bound d c3 hreset3
  let v := 2*d+c3
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [d,5,5] (C 3) 2
  have h4 : X 4=P4++[v,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [d,5,5] c3 2=X 4++[4] at he
    rw [existingNineFiveFiveImage3 d c3 hd9 hreset3] at he
    have hh : (P4++[v,10,10])++[4]=X 4++[4] := by
      simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hv : v≤18 := hW.source_bounded 4 (by decide) v (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 4 (by decide) P4 _ h4
  let e := (v+c4)/10+(v+1)%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [10,10] v (C 4) 0 4 9
  have h5 : X 5=P5++[e,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [v,10,10] c4 0 4=X 5++[5] at he
    rw [existingNineFiveFiveImage4 v c4 hv hc4] at he
    have hh : (P5++[e,2])++[5]=X 5++[5] := by
      simpa only [e,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 5 (by decide) P5 _ h5
  have hp5 : Q5=P5++[e] := by
    have he : Q5++[2]=(P5++[e])++[2] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
    exact List.append_cancel_right he
  have hreset5 : (e+c5)/10=0 := by
    rw [hp5,exit_append] at hcQ5
    simpa only [exitCarry,c5] using hcQ5
  let f := (e+c5)%10+e%10
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [e,2] (C 5) 5
  have h6 : X 6=P6++[f,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [e,2] c5 5=X 6++[10] at he
    rw [existingGeneralFiveFiveResetImage e c5 hreset5] at he
    have hh : (P6++[f,4])++[10]=X 6++[10] := by
      simpa only [f,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hf : f≤18 := hW.source_bounded 6 (by decide) f (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 6 (by decide) P6 _ h6
  let g := 4+(f+c6)/10+f%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [4] f (C 6) 1 0 9
  have h7 : X 7=P7++[g] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [f,4] c6 1 0=X 7++[5] at he
    rw [existingNineFiveFiveImage6 f c6 hf hc6] at he
    have hh : (P7++[g])++[5]=X 7++[5] := by
      simpa only [g,List.append_assoc,List.singleton_append] using he
    exact (List.append_cancel_right hh).symm
  have e7 := existingCorridorActualEdge k R hk h 7 (by decide)
  have e8 := existingCorridorActualEdge k R hk h 8 (by decide)
  have e9 := existingCorridorActualEdge k R hk h 9 (by decide)
  have e10 := existingCorridorActualEdge k R hk h 10 (by decide)
  have hcrop := EightBulkCropPredecessor.first_crop_source_terminal 0
    (R 7) (R 8) (R 9) (R 10) (R 11) P7 g h7 e7 e8 e9 e10
  have hfopts := existingNineFiveFiveLastOptions f c6 g
    (exitCarry P7 (lowInAt 0 7)) hf hc6 rfl hcrop
  have heopts : FifthOptions e c5 :=
    existingNineFiveFiveFifthOptions e c5 f hc5 hreset5 rfl hfopts.1
  have hevalues : e=0 ∨ e=1 ∨ e=5 ∨ e=6 := by
    rcases heopts with h0|h1|h5|h6
    · exact Or.inl h0.1
    · exact Or.inr (Or.inl h1.1)
    · exact Or.inr (Or.inr (Or.inl h5.1))
    · exact Or.inr (Or.inr (Or.inr h6.1))
  have hvopts := existingGeneralFiveFiveFourthOptions v c4 e hv hc4 rfl hevalues
  have hdopts := third_source_options d c3 v hdpos hc3 rfl hvopts
  have hbopts := second_source_options b c2 d hb hc2 rfl (third_values d c3 hdopts)
  have haopts := first_source_options a c1 b ha15 hc1 hcarry1 rfl hbopts
  have hz9 : z=9 → c0=0 := by
    intro h9
    have hr9 : word 0++R 0=P++[9,5,5,1,4] := by
      simpa only [h9] using hroot
    exact EightBulkNineFiveFive.returning_full_nine_five_five_prefix_zero k R hk h P hr9
  have hzopts := original_source_options z c0 a hz hc0 rfl haopts hz9
  have hgopts := crop_zero_values g (exitCarry P7 (lowInAt 0 7)) hfopts.2 hcrop
  refine ⟨hzopts.1,hzopts.2,?_⟩
  exact ⟨P3,P5,P7,d,e,g,h3,hdopts,hreset3,h5,heopts,hreset5,h7,hgopts,hfopts.2⟩

/-- The cap statement keeps the complete eight-cell bulk inside the
prefix used by the actual root carry. -/
theorem returning_cap_five_five_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z : Nat) (hroot : R 0=P++[z,5,5,1,4]) :
    z∈[5,6,7,9,14,15,16,18] ∧
      (z+exitCarry (word 0++P) 1)/10+z%10∈[5,6,7,9] ∧ CropProfile R := by
  apply returning_full_five_five_predecessor_options k R hk h (word 0++P) z
  simpa only [hroot,List.append_assoc]

private theorem root_prefix_nonempty (R0 P : List Nat)
    (hroot : word 0++R0=P++[5,5,1,4]) : P≠[] := by
  intro hz
  have hbulk : (word 0).length=8 := by rfl
  have hl := congrArg List.length hroot
  simp only [hz,List.length_append,hbulk,List.length_cons,List.length_nil] at hl
  omega

/-- Every original full [5,5,1,4] root has a genuine predecessor cell.
The selected value and crop profile belong to that same returned family. -/
theorem returning_full_five_five_predecessor_exists
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[5,5,1,4]) :
    ∃ Q : List Nat, ∃ z : Nat,
      word 0++R 0=Q++[z,5,5,1,4] ∧
      z∈[5,6,7,9,14,15,16,18] ∧
      (z+exitCarry Q 1)/10+z%10∈[5,6,7,9] ∧ CropProfile R := by
  have hne : P≠[] := root_prefix_nonempty (R 0) P hroot
  rcases List.eq_nil_or_concat P with hz|⟨Q,z,hQ⟩
  · exact False.elim (hne hz)
  · rw [List.concat_eq_append] at hQ
    have hs : word 0++R 0=Q++[z,5,5,1,4] := by
      simpa only [hQ,List.append_assoc,List.singleton_append] using hroot
    exact ⟨Q,z,hs,returning_full_five_five_predecessor_options k R hk h Q z hs⟩

#print axioms returning_full_five_five_predecessor_options
#print axioms returning_cap_five_five_predecessor_options
#print axioms returning_full_five_five_predecessor_exists
end NeutralNineCap.EightBulkFiveFivePredecessors
