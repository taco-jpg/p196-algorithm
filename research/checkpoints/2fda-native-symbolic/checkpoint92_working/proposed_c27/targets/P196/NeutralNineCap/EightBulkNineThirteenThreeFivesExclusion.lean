import Lean.PrivateName
import P196.NeutralNineCap.EightBulkZeroThirteenThreeFivesExclusion

/-! The nine predecessor of the original13,5,5,5,1,4 root is impossible.
The same actual opening prefix reaches a phase5 coefficient at most8,
but the retained shorter phase5 profile requires a carry after it. -/
namespace NeutralNineCap.EightBulkNineThirteenThreeFivesExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFiveFivePredecessors
open NeutralNineCap.EightBulkThirteenThreeFivesPredecessors
open NeutralNineCap.EightBulkZeroThirteenThreeFivesExclusion
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem nine_option (c A : Nat) (h : RootOptions 9 c A) :
    c=1 ∧ A=4 := by
  rcases h with h0|h5|h9
  · exact False.elim ((by decide : ¬(9=0)) h0.1)
  · exact False.elim ((by decide : ¬(9=5)) h5.1)
  · exact h9.2

private theorem image0 (v c : Nat) (hq : (v+c)/10=1) :
    evenTail [v,9,13,5,5,5,1,4] c 1 0=
      [(v+1)%10,4,9,10,10,6,5,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem image1 (B c : Nat) (hz : (B+c)/10=0) :
    oddTail [B,4,9,10,10,6,5] c 5=
      [(B+c)%10+B%10,9,9,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hz]

private theorem image2 (I c : Nat) (hz : (I+c)/10=0) :
    evenTail [I,9,9,1,1,13,10] c 1 0=
      [9+I%10,18,10,2,5,5,2] := by
  simp [evenTail,digits,exitCarry,hz]

private theorem reset_mod (a c : Nat) (hz : (a+c)/10=0) : a%10=a := by
  apply Nat.mod_eq_of_lt
  omega

private theorem reset_nine_sum (I c : Nat) (hz : (9+I+c)/10=0) :
    I=0 ∧ c=0 := by
  constructor <;> omega

private theorem image3 :
    oddTail [9,18,10,2,5,5] 0 2=[9,17,1,5,10,10,4] := by
  rfl

private theorem image4 (c : Nat) (hc : c≤1) :
    evenTail [9,17,1,5,10,10] c 0 4=
      [7+(9+c)/10,9,6,6,2,5] := by
  have hq : (9+c)/10≤1 := by omega
  have hd : (17+(9+c)/10)/10=1 := by omega
  have hm : (17+(9+c)/10)%10=7+(9+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem late_carry_impossible (c4 c5 : Nat)
    (hc4 : c4≤1) (hc5 : c5≤1)
    (h : (7+(9+c4)/10+c5)/10=1) : False := by
  have hq : (9+c4)/10≤1 := by omega
  have hsmall : 7+(9+c4)/10+c5<10 := by omega
  have hz : (7+(9+c4)/10+c5)/10=0 := Nat.div_eq_of_lt hsmall
  rw [hz] at h
  exact Nat.noConfusion h

private theorem opening_nine_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : word 0++R 0=P++[v,9,13,5,5,5,1,4]) : False := by
  have hshort : word 0++R 0=(P++[v])++[9,13,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨A,hA,hprofile⟩ :=
    returning_full_thirteen_three_fives_predecessor k R hk h (P++[v]) 9 hshort
  obtain ⟨hprefixcarry,hA4⟩ := nine_option (exitCarry (P++[v]) 1) A hA
  subst A
  rcases hprofile with
    ⟨Q1,Q2,Q3,_,Q5,_,hQ1,hQ1carry,hQ2,hQ2carry,hQ3,hQ3carry,_,hQ5,hQ5carry,_,_⟩
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[v,9,13,5,5,5,1,4] at hroot
  change X 1=Q1++[4,9,10,10,6,5] at hQ1
  change X 2=Q2++[9,9,1,1,13,10] at hQ2
  change X 3=Q3++[18,10,2,5,5] at hQ3
  change X 5=Q5++[9,6,6,2] at hQ5
  let c0 := exitCarry P (C 0)
  have hqv : (v+c0)/10=1 := by
    rw [exit_append] at hprefixcarry
    change (v+c0)/10=1 at hprefixcarry
    exact hprefixcarry
  let B := (v+1)%10
  obtain ⟨P1,hw0⟩ := even_window_split P [9,13,5,5,5,1,4] v (C 0) 1 0 9
  have h1 : X 1=P1++[B,4,9,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [v,9,13,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [image0 v c0 hqv] at he
    have hh : (P1++[B,4,9,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hQ1P : Q1=P1++[B] := by
    have hh : Q1++[4,9,10,10,6,5]=(P1++[B])++[4,9,10,10,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry P1 (C 1)
  have hreset1 : (B+c1)/10=0 := by
    have hh := hQ1carry
    rw [hQ1P,exit_append] at hh
    change (B+c1)/10=0 at hh
    exact hh
  let I := (B+c1)%10+B%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [B,4,9,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[I,9,9,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [B,4,9,10,10,6,5] c1 5=X 2++[10] at he
    rw [image1 B c1 hreset1] at he
    have hh : (P2++[I,9,9,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hQ2P : Q2=P2++[I] := by
    have hh : Q2++[9,9,1,1,13,10]=(P2++[I])++[9,9,1,1,13,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ2.symm.trans h2
    exact List.append_cancel_right hh
  let c2 := exitCarry P2 (C 2)
  have hreset2 : (I+c2)/10=0 := by
    have hh := hQ2carry
    rw [hQ2P,exit_append] at hh
    change (I+c2)/10=0 at hh
    exact hh
  have hImod : I%10=I := reset_mod I c2 hreset2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [9,9,1,1,13,10] I (C 2) 1 0 9
  have h3 : X 3=P3++[9+I,18,10,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [I,9,9,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [image2 I c2 hreset2,hImod] at he
    have hh : (P3++[9+I,18,10,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hQ3P : Q3=P3++[9+I] := by
    have hh : Q3++[18,10,2,5,5]=(P3++[9+I])++[18,10,2,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry P3 (C 3)
  have hreset3 : (9+I+c3)/10=0 := by
    have hh := hQ3carry
    rw [hQ3P,exit_append] at hh
    change (9+I+c3)/10=0 at hh
    exact hh
  obtain ⟨hI0,hc30⟩ := reset_nine_sum I c3 hreset3
  have h3' : X 3=P3++[9,18,10,2,5,5] := by
    simpa only [hI0,Nat.add_zero] using h3
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [9,18,10,2,5,5] (C 3) 2
  have h4 : X 4=P4++[9,17,1,5,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3'] using hW.window3)
    change P4++oddTail [9,18,10,2,5,5] c3 2=X 4++[4] at he
    rw [hc30,image3] at he
    have hh : (P4++[9,17,1,5,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 4 (by decide) P4 _ h4
  let D := 7+(9+c4)/10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [17,1,5,10,10] 9 (C 4) 0 4 9
  have h5 : X 5=P5++[D,9,6,6,2] := by
    have he := hw4.symm.trans (by simpa only [h4,Nat.zero_add] using hW.window4)
    change P5++evenTail [9,17,1,5,10,10] c4 0 4=X 5++[5] at he
    rw [image4 c4 hc4] at he
    have hh : (P5++[D,9,6,6,2])++[5]=X 5++[5] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hQ5P : Q5=P5++[D] := by
    have hh : Q5++[9,6,6,2]=(P5++[D])++[9,6,6,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
    exact List.append_cancel_right hh
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 5 (by decide) P5 _ h5
  have hcarry5 : (D+c5)/10=1 := by
    have hh := hQ5carry
    rw [hQ5P,exit_append] at hh
    change (D+c5)/10=1 at hh
    exact hh
  exact late_carry_impossible c4 c5 hc4 hc5 hcarry5

private theorem root_prefix_nonempty (R0 P : List Nat)
    (hroot : word 0++R0=P++[9,13,5,5,5,1,4]) : 1≤P.length := by
  have hbulk : (word 0).length=8 := by rfl
  have hh := congrArg List.length hroot
  simp only [List.length_append,hbulk,List.length_cons,List.length_nil] at hh
  omega

/-- The longer original opening prefix rules out the nine alternative,
without a new closing-window assumption. -/
theorem no_returning_full_nine_thirteen_three_fives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[9,13,5,5,5,1,4]) : False := by
  have hPpos : 1≤P.length := root_prefix_nonempty (R 0) P hroot
  rcases List.eq_nil_or_concat P with hp0|⟨Q,v,hP⟩
  · rw [hp0] at hPpos
    exact False.elim ((by decide : ¬(1≤0)) hPpos)
  · rw [List.concat_eq_append] at hP
    have hext : word 0++R 0=Q++[v,9,13,5,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    exact opening_nine_impossible k R hk h Q v hext

theorem no_returning_cap_nine_thirteen_three_fives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[9,13,5,5,5,1,4]) : False := by
  apply no_returning_full_nine_thirteen_three_fives k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

/-- The zero and nine exclusions leave the five predecessor together
with its same actual complete opening profile. -/
theorem returning_full_thirteen_three_fives_predecessor_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat)
    (hroot : word 0++R 0=P++[w,13,5,5,5,1,4]) :
    w=5 ∧ OpeningProfile R 9 := by
  have hchoices := returning_full_thirteen_three_fives_nonzero_options k R hk h P w hroot
  rcases hchoices with h5|⟨h9,_,_⟩
  · exact h5
  · have hs : word 0++R 0=P++[9,13,5,5,5,1,4] := by
      simpa only [h9] using hroot
    exact False.elim (no_returning_full_nine_thirteen_three_fives k R hk h P hs)

#print axioms no_returning_full_nine_thirteen_three_fives
#print axioms no_returning_cap_nine_thirteen_three_fives
#print axioms returning_full_thirteen_three_fives_predecessor_five
end NeutralNineCap.EightBulkNineThirteenThreeFivesExclusion
