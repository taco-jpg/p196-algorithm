import Lean.PrivateName
import P196.NeutralNineCap.Moving
import P196.NeutralNineCap.EightBulkFourThirteenNonzero

/-! Exclude the residual root predecessor9 before13 in the unchanged
positive304*k family. The physical first five windows force two actual
zero prefix exits. A reflected auxiliary neutral collar then invokes
the existing Moving.accepted_nonnine_carry_flip_le theorem. No
first-defect induction, scalar table, or returned row is replaced. -/
namespace NeutralNineCap.EightBulkNineThirteenTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform
open N76UniformCapGluing N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkFourThirteenOneTwo
open NeutralNineCap.EightBulkFourThirteenNonzero

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingNineThirteenImageZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image0))
macro "existingNineThirteenImageOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image1))
macro "existingNineThirteenImageTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image2))
macro "existingNineThirteenImageThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image3))
macro "existingNineThirteenImageFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image4))

private def neutralWindow (P : List Nat) : List Nat :=
  window P 1 1 [9] [9] []

private theorem neutral_window_length (P : List Nat) :
    (neutralWindow P).length=P.length+1 := by
  simp [neutralWindow,window,digits_length,Nat.add_comm]

private theorem neutral_window_reverse (P : List Nat) :
    neutralWindow P.reverse=(neutralWindow P).reverse := by
  simp only [neutralWindow,window,List.append_nil,List.reverse_reverse]
  rw [List.reverse_zipWith (by simp [digits_length,Nat.add_comm])]
  simp only [List.reverse_append,List.reverse_reverse,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append]
  rw [List.zipWith_comm]
  simp only [Nat.add_comm]

/-- This auxiliary frame is used only inside the old local carry theorem.
Its target is one coefficient longer; no Shape or returning-family claim
is asserted for this auxiliary edge. -/
private def reflectedFrame : CapFrame :=
  ⟨1,1,0,[9],[9],[],true,true,[9],[9],[],true,true,[],[]⟩

private theorem collared_reflection (P : List Nat) (hP : exitCarry P 1=0) :
    frameWindow reflectedFrame ([9,9]++P.reverse)=
      [9,9]++(neutralWindow P).reverse := by
  have hlo : digits ([9,9]++P.reverse) 1=[0,0]++digits P.reverse 1 := by
    simp [digits]
  have hhi : (digits ([9,9]++P.reverse).reverse 1).reverse=
      [9,9]++(digits P 1).reverse := by
    simp [List.reverse_append,digits_append,hP,digits]
  rw [←neutral_window_reverse P]
  simp only [frameWindow,reflectedFrame,ite_self,neutralWindow,window,
    List.append_nil,List.reverse_reverse,hlo,hhi,List.cons_append,
    List.nil_append,List.zipWith_cons_cons,Nat.zero_add]

/-- A reflected use of the already proved length-inequality carry flip.
The bounded target is the exact raw prefix window, not an independent
choice of its normalization carry. -/
theorem neutral_prefix_window_exit_one (P : List Nat)
    (hP : bounded P) (hzero : exitCarry P 1=0)
    (hB : bounded (window P 1 1 [9] [9] [])) :
    exitCarry (window P 1 1 [9] [9] []) 0=1 := by
  have hnonnine : P.reverse≠List.replicate P.reverse.length 9 := by
    intro he
    have hp : P=List.replicate P.length 9 := by
      simpa only [List.reverse_reverse,List.reverse_replicate,List.length_reverse] using
        congrArg List.reverse he
    have hz := hzero
    rw [hp,exit_rep 9 1 P.length (by decide)] at hz
    omega
  have htarget : bounded (neutralWindow P).reverse := by
    intro a ha
    exact hB a (List.mem_reverse.mp ha)
  have hlen : P.reverse.length≤(neutralWindow P).reverse.length := by
    simp only [List.length_reverse,neutral_window_length]
    omega
  have hlocal : Accept reflectedFrame ([9,9]++P.reverse)
      ([9,9]++(neutralWindow P).reverse) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a ha
      simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at ha
      rcases ha with h9|hrest
      · rcases h9 with h9|h9 <;> omega
      · exact hP a (List.mem_reverse.mp hrest)
    · simp only [reflectedFrame,ite_self]
    · simpa only [reflectedFrame,List.nil_append,List.append_nil] using
        collared_reflection P hzero
    · simp only [reflectedFrame,ite_self]
  have hlocal' : Accept (rightFrame reflectedFrame 1 (9*1) 9)
      ([9,9]++P.reverse) ([9,9]++(neutralWindow P).reverse) := by
    change Accept reflectedFrame ([9,9]++P.reverse) ([9,9]++(neutralWindow P).reverse)
    exact hlocal
  have hf := NeutralNineCap.accepted_nonnine_carry_flip_le reflectedFrame 1 0
    P.reverse (neutralWindow P).reverse (by decide) (by decide) (by decide)
    (by rfl) (by rfl) hlen htarget hnonnine hlocal'
  simpa only [List.reverse_reverse,neutralWindow] using hf

private theorem nine_route_exits (c0 c1 c2 c3 c4 s t b v w : Nat)
    (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1) (hc4 : c4≤1)
    (hv18 : v≤18)
    (hs : s=3+c0) (ht : t=2*s+c1)
    (hb : b=(t+c2)/10+(t+1)%10)
    (hv : v=2*b+c3) (hw : w=(v+c4)/10+(v+1)%10)
    (hwopts : w=0 ∨ w=5 ∨ w=6) :
    c0=0 ∧ c1=0 := by
  have hc0bits : c0=0 ∨ c0=1 := by omega
  have hc1bits : c1=0 ∨ c1=1 := by omega
  rcases hc0bits with h0|h0 <;> rcases hc1bits with h1|h1
  · exact ⟨h0,h1⟩
  · have ht7 : t=7 := by omega
    have hd : (t+c2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (t+1)%10=8 := by omega
    have hb8 : b=8 := by omega
    have hdv : (v+c4)/10=1 := by omega
    have hmv : (v+1)%10=v-9 := by omega
    rcases hwopts with hz|h5|h6 <;> omega
  · have ht8 : t=8 := by omega
    have hd : (t+c2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (t+1)%10=9 := by omega
    have hb9 : b=9 := by omega
    have hv18' : v=18 := by omega
    have hdv : (v+c4)/10=1 := by omega
    have hmv : (v+1)%10=9 := by omega
    rcases hwopts with hz|h5|h6 <;> omega
  · have ht9 : t=9 := by omega
    have hd : (t+c2)/10=c2 := by omega
    have hm : (t+1)%10=0 := by omega
    have hb2 : b=c2 := by omega
    have hv3 : v≤3 := by omega
    have hdv : (v+c4)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmv : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    rcases hwopts with hz|h5|h6 <;> omega

/-- This is the already established physical0..4 extraction with the
initial two actual exits retained. Its five raw suffix identities are
imported unchanged from FourThirteenPredecessors. -/
private theorem nine_thirteen_entry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,13,1,1,4]) :
    exitCarry P 1=0 ∧
      ∃ P1, word 1++R 1=P1++[3,5,2,5] ∧ exitCarry P1 0=0 := by
  let a : Nat := 9
  let j : Nat := 1
  have hj : j≤1 := by decide
  change word 0++R 0=P++[a,4+9*j,1,1,4] at hroot
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have bound (t : Nat) (ht : t<7) (Q S : List Nat)
      (hX : X t=Q++S) : exitCarry Q (C t)≤1 :=
    exit_bound Q (C t) (hW.low_binary t ht) (by
      intro z hz
      apply hW.source_bounded t ht z
      rw [hX]
      exact List.mem_append_left S hz)
  have hs0 : word 0++R 0=(P++[a])++[4+9*j,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hd : 4+9*j=4+0 ∨ 4+9*j=13+0 := by omega
  have hr := EightBulkFourThirteenCorridor.returning_full_remaining_fourth_corridor
    k R hk h (P++[a]) (4+9*j) 0 (by decide) hd hs0
  obtain ⟨Q1,_,Q3,_,_,_,hQ1,_,hQ3,_,_,_,hcQ1,hcQ3,_⟩ := hr.route
  change X 1=Q1++[5,2,5] at hQ1
  change X 3=Q3++[5,5] at hQ3
  change X 0=P++[a,4+9*j,1,1,4] at hroot
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := bound 0 (by decide) P [a,4+9*j,1,1,4] hroot
  let s := 4-j+(a+c0)/10+(a+j)%10
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [4+9*j,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=P1++[s,5,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [a,4+9*j,1,1,4] c0 1 0=X 1++[5] at he
    rw [existingNineThirteenImageZero a j c0 ha hj hc0] at he
    have hh : (P1++[s,5,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := bound 1 (by decide) P1 [s,5,2,5] h1
  have hp1 : Q1=P1++[s] := by
    have he : Q1++[5,2,5]=(P1++[s])++[5,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right he
  have hz1 : (s+c1)/10=0 := by
    rw [hp1,exit_append] at hcQ1
    simpa only [exitCarry,c1,C] using hcQ1
  have hs : s≤9 := by omega
  let t := 2*s+c1
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [s,5,2,5] (C 1) 5
  have h2 : X 2=P2++[t,10,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [s,5,2,5] c1 5=X 2++[10] at he
    rw [existingNineThirteenImageOne s c1 hs hz1] at he
    have hh : (P2++[t,10,4,10])++[10]=X 2++[10] := by
      simpa only [t,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have ht : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := bound 2 (by decide) P2 [t,10,4,10] h2
  let b := (t+c2)/10+(t+1)%10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [10,4,10] t (C 2) 1 0 9
  have h3 : X 3=P3++[b,5,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,10,4,10] c2 1 0=X 3++[2] at he
    rw [existingNineThirteenImageTwo t c2 ht hc2] at he
    have hh : (P3++[b,5,5])++[2]=X 3++[2] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := bound 3 (by decide) P3 [b,5,5] h3
  have hp3 : Q3=P3++[b] := by
    have he : Q3++[5,5]=(P3++[b])++[5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right he
  have hz3 : (b+c3)/10=0 := by
    rw [hp3,exit_append] at hcQ3
    simpa only [exitCarry,c3,C] using hcQ3
  have hb : b≤9 := by omega
  let v := 2*b+c3
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [b,5,5] (C 3) 2
  have h4 : X 4=P4++[v,10,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [b,5,5] c3 2=X 4++[4] at he
    rw [existingNineThirteenImageThree b c3 hb hz3] at he
    have hh : (P4++[v,10,10])++[4]=X 4++[4] := by
      simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hv : v≤18 := hW.source_bounded 4 (by decide) v (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := bound 4 (by decide) P4 [v,10,10] h4
  let w := (v+c4)/10+(v+1)%10
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [10,10] v (C 4) 0 4 9
  have h5 : X 5=P5++[w,2] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [v,10,10] c4 0 4=X 5++[5] at he
    rw [existingNineThirteenImageFour v c4 hv hc4] at he
    have hh : (P5++[w,2])++[5]=X 5++[5] := by
      simpa only [w,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  obtain ⟨_,V5,w',hV5,hw',_⟩ :=
    returning_full_four_thirteen_options k R hk h P a j hj hroot
  have he5 : (P5++[w])++[2]=(V5++[w'])++[2] := by
    simpa only [List.append_assoc,List.singleton_append] using h5.symm.trans hV5
  have hw_eq : w=w' := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) (List.append_cancel_right he5)
  have hwopts : w=0 ∨ w=5 ∨ w=6 := by
    rcases hw' with h0|h5|h6 <;> omega
  have hs0' : s=3+c0 := by
    have hd0 : (9+c0)/10=c0 := by omega
    dsimp only [s,a,j]
    rw [hd0] <;> omega
  have hc01 := nine_route_exits c0 c1 c2 c3 c4 s t b v w
    hc0 hc1 hc2 hc3 hc4 hv hs0' rfl rfl rfl rfl hwopts
  have hs3 : s=3 := by omega
  refine ⟨hc01.1,P1,?_,hc01.2⟩
  simpa only [hs3] using h1

private theorem nine_thirteen_window (P : List Nat) (hP : exitCarry P 1=0) :
    window (P++[9,13,1,1,4]) 1 1
      [exitCarry (P++[9,13,1,1,4]) 1] [9] [] =
      neutralWindow P++[3,5,2,5,5] := by
  have he : exitCarry (P++[9,13,1,1,4]) 1=0 := by
    simp [exit_append,hP,exitCarry]
  have hlo : digits (P++[9,13,1,1,4]) 1=
      digits P 1++[9,3,2,1,4] := by
    simp [digits_append,hP,digits]
  have hhi : (digits (P++[9,13,1,1,4]).reverse 1).reverse=
      (digits P.reverse 1).reverse++[0,3,1,1,5] := by
    simp [List.reverse_append,digits_append,exitCarry,digits]
  have hz := zip_uniform_join
    (digits P 1++[9]) ([9]++(digits P.reverse 1).reverse)
    [3,2,1,4,0] [0,3,1,1,5] 0 0 (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·) (digits P 1++[9,3,2,1,4,0])
      ([9]++((digits P.reverse 1).reverse++[0,3,1,1,5])) =
      neutralWindow P++[3,5,2,5,5] := by
    simpa [neutralWindow,window,List.append_assoc] using hz
  simpa only [window,he,hlo,hhi,List.append_nil,List.append_assoc,
    List.cons_append,List.nil_append] using hz'

/-- An arbitrary complete source prefix is allowed. Both conflicting
prefix exits come from the same original returned family. -/
theorem returning_full_not_nine_thirteen_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,13,1,1,4]) : False := by
  obtain ⟨hc0,P1,hs1,hc1⟩ := nine_thirteen_entry k R hk h P hroot
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hw0 : window (word 0++R 0) 1 1 [exitCarry (word 0++R 0) 1] [9] [] =
      (word 1++R 1)++[5] := by
    simpa only [Nat.zero_add] using hW.window0
  rw [hroot,nine_thirteen_window P hc0,hs1] at hw0
  have hcat : neutralWindow P++[3,5,2,5,5]=P1++[3,5,2,5,5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw0
  have hprefix : neutralWindow P=P1 := List.append_cancel_right hcat
  have hP : bounded P := by
    intro a ha
    apply hW.source_bounded 0 (by decide) a
    change a∈word 0++R 0
    rw [hroot]
    exact List.mem_append_left [9,13,1,1,4] ha
  have hB : bounded (window P 1 1 [9] [9] []) := by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    change a∈word 1++R 1
    rw [hs1,←hprefix]
    exact List.mem_append_left [3,5,2,5] ha
  have hf := neutral_prefix_window_exit_one P hP hc0 hB
  change exitCarry (neutralWindow P) 0=1 at hf
  rw [hprefix] at hf
  omega

theorem returning_cap_not_nine_thirteen_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[9,13,1,1,4]) : False := by
  apply returning_full_not_nine_thirteen_tail k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

/-- The former exceptional ninth predecessor before13 has been excluded.
This conclusion concerns the unchanged positive304*k family at phase0. -/
theorem returning_full_four_thirteen_six_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a j : Nat) (hj : j≤1)
    (hroot : word 0++R 0=P++[a,4+9*j,1,1,4]) :
    a∈[1,2,3,10,11,12] := by
  have ho := returning_full_four_thirteen_refined_options k R hk h P a j hj hroot
  rcases ho.1 with hlo|hhi|h9
  · simp only [List.mem_cons,List.mem_nil_iff,or_false]
    omega
  · simp only [List.mem_cons,List.mem_nil_iff,or_false]
    omega
  · have hs : word 0++R 0=P++[9,13,1,1,4] := by
      simpa only [h9.1,h9.2,Nat.reduceMul,Nat.reduceAdd] using hroot
    exact False.elim (returning_full_not_nine_thirteen_tail k R hk h P hs)

theorem returning_cap_four_thirteen_six_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a j : Nat) (hj : j≤1)
    (hroot : R 0=P++[a,4+9*j,1,1,4]) :
    a∈[1,2,3,10,11,12] := by
  apply returning_full_four_thirteen_six_options k R hk h (word 0++P) a j hj
  rw [hroot,List.append_assoc]

#print axioms neutral_prefix_window_exit_one
#print axioms returning_full_not_nine_thirteen_tail
#print axioms returning_cap_not_nine_thirteen_tail
#print axioms returning_full_four_thirteen_six_options
#print axioms returning_cap_four_thirteen_six_options
end NeutralNineCap.EightBulkNineThirteenTail
