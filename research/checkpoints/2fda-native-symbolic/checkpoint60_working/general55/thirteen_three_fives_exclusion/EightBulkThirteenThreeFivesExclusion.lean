import P196.NeutralNineCap.EightBulkNineThirteenThreeFivesExclusion

/-! The complete original13,5,5,5,1,4 branch is excluded.
The preceding zero and nine alternatives have already been eliminated.
For the surviving five alternative, its actual phase1 prefix is nonempty
because the original bulk still has eight cells. The two following
windows force the same new coefficient both positive and zero. -/
namespace NeutralNineCap.EightBulkThirteenThreeFivesExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFiveFivePredecessors
open NeutralNineCap.EightBulkThirteenThreeFivesPredecessors
open NeutralNineCap.EightBulkNineThirteenThreeFivesExclusion
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem image1 (B c : Nat) (hz : (B+c)/10=0) :
    oddTail [B,9,9,10,10,6,5] c 5=
      [(B+c)%10+(B+1)%10,9,9,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hz]

private theorem image2 (I c : Nat) (hz : (I+c)/10=0) :
    evenTail [I,9,9,1,1,13,10] c 1 0=
      [9+I%10,18,10,2,5,5,2] := by
  simp [evenTail,digits,exitCarry,hz]

private theorem reset_mod (a c : Nat) (hz : (a+c)/10=0) : a%10=a := by
  apply Nat.mod_eq_of_lt
  omega

private theorem reset_nine_plus (I c : Nat) (hz : (9+I+c)/10=0) : I=0 := by
  omega

private theorem reset_reverse_one_positive (F e : Nat)
    (hz : (F+e)/10=0) : 0<(F+e)%10+(F+1)%10 := by
  have hsum : F+e<10 := by omega
  have hF : F≤9 := by omega
  by_cases hsmall : F≤8
  · have hm : (F+1)%10=F+1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_of_lt hsum,hm]
    omega
  · have h9 : F=9 := by omega
    have hm : (F+1)%10=0 := by rw [h9]
    rw [Nat.mod_eq_of_lt hsum,hm]
    omega

private theorem first_prefix_nonempty (R1 Q1 : List Nat)
    (hrow : word 1++R1=Q1++[9,9,10,10,6,5]) : 1≤Q1.length := by
  have hbulk : (word 1).length=8 := by rfl
  have hh := congrArg List.length hrow
  simp only [List.length_append,hbulk,List.length_cons,List.length_nil] at hh
  omega

private theorem profile_nine_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hprofile : OpeningProfile R 9) : False := by
  rcases hprofile with
    ⟨Q1,Q2,Q3,_,_,_,hQ1,hQ1carry,hQ2,hQ2carry,hQ3,hQ3carry,_,_,_,_,_⟩
  have hQ1pos : 1≤Q1.length := first_prefix_nonempty (R 1) Q1 hQ1
  rcases List.eq_nil_or_concat Q1 with hqnil|⟨P1,B,hQ1P⟩
  · rw [hqnil] at hQ1pos
    exact False.elim ((by decide : ¬(1≤0)) hQ1pos)
  · rw [List.concat_eq_append] at hQ1P
    let X : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hW : OpeningWindows X C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    change X 1=Q1++[9,9,10,10,6,5] at hQ1
    change X 2=Q2++[9,9,1,1,13,10] at hQ2
    change X 3=Q3++[18,10,2,5,5] at hQ3
    have h1 : X 1=P1++[B,9,9,10,10,6,5] := by
      simpa only [hQ1P,List.append_assoc,List.singleton_append] using hQ1
    let c1 := exitCarry P1 (C 1)
    have hreset1 : (B+c1)/10=0 := by
      have hh := hQ1carry
      rw [hQ1P,exit_append] at hh
      change (B+c1)/10=0 at hh
      exact hh
    let I := (B+c1)%10+(B+1)%10
    have hIpos : 0<I := reset_reverse_one_positive B c1 hreset1
    obtain ⟨P2,hw1⟩ := odd_window_split P1 [B,9,9,10,10,6,5] (C 1) 5
    have h2 : X 2=P2++[I,9,9,1,1,13,10] := by
      have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
      change P2++oddTail [B,9,9,10,10,6,5] c1 5=X 2++[10] at he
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
    have hIzero : I=0 := reset_nine_plus I c3 hreset3
    exact (Nat.ne_of_gt hIpos) hIzero

private theorem root_prefix_nonempty (R0 P : List Nat)
    (hroot : word 0++R0=P++[13,5,5,5,1,4]) : 1≤P.length := by
  have hbulk : (word 0).length=8 := by rfl
  have hh := congrArg List.length hroot
  simp only [List.length_append,hbulk,List.length_cons,List.length_nil] at hh
  omega

/-- The entire thirteen predecessor branch of the original three-fives
root is excluded, including every preceding coefficient and prefix. -/
theorem no_returning_full_thirteen_three_fives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[13,5,5,5,1,4]) : False := by
  have hPpos : 1≤P.length := root_prefix_nonempty (R 0) P hroot
  rcases List.eq_nil_or_concat P with hp0|⟨Q,w,hP⟩
  · rw [hp0] at hPpos
    exact False.elim ((by decide : ¬(1≤0)) hPpos)
  · rw [List.concat_eq_append] at hP
    have hext : word 0++R 0=Q++[w,13,5,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    obtain ⟨_,hprofile⟩ :=
      returning_full_thirteen_three_fives_predecessor_five k R hk h Q w hext
    exact profile_nine_impossible k R hk h hprofile

theorem no_returning_cap_thirteen_three_fives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[13,5,5,5,1,4]) : False := by
  apply no_returning_full_thirteen_three_fives k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

/-- The retained actual two-crop profile now belongs only to twelve;
the ten branch remains a separate unresolved alternative. -/
theorem returning_three_fives_crop_routes_ten_or_twelve
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u : Nat)
    (hroot : word 0++R 0=P++[u,5,5,5,1,4]) :
    u=10 ∨
      (u=12 ∧ ∃ P3 P5 P7 : List Nat,
        word 3++R 3=P3++[10,2,5,5] ∧ exitCarry P3 0=1 ∧
        word 5++R 5=P5++[6,6,2] ∧ exitCarry P5 0=1 ∧
        word 7++R 7=P7++[7,7] ∧ exitCarry P7 0=0) := by
  have hroute :=
    EightBulkFiveFiveTwoCrop.returning_three_fives_crop_routes k R hk h P u hroot
  rcases hroute with h10|⟨hchoice,hprofile⟩
  · exact Or.inl h10
  · rcases hchoice with h12|h13
    · exact Or.inr ⟨h12,hprofile⟩
    · have hs : word 0++R 0=P++[13,5,5,5,1,4] := by
        simpa only [h13] using hroot
      exact False.elim (no_returning_full_thirteen_three_fives k R hk h P hs)

#print axioms no_returning_full_thirteen_three_fives
#print axioms no_returning_cap_thirteen_three_fives
#print axioms returning_three_fives_crop_routes_ten_or_twelve
end NeutralNineCap.EightBulkThirteenThreeFivesExclusion
