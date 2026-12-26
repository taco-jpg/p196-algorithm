import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSixteenTwelvePredecessors

/-! The original [2,16,12,1,4] branch has a unique extended closing
profile, including actual carries before its last five and four cells. -/
namespace NeutralNineCap.EightBulkTwoSixteenTwelveClosing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTwoSixteenEvenFormula" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixteenTwelvePredecessors
    `NeutralNineCap.EightBulkSixteenTwelvePredecessors.extended_even_image))
macro "existingTwoSixteenOddFormula" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixteenTwelvePredecessors
    `NeutralNineCap.EightBulkSixteenTwelvePredecessors.extended_odd_image))

private theorem closing_two_profile (a z l D n : Nat)
    (ha : a=1 ∨ a=10) (hz : z≤18) (hl : l≤1) (hn : n≤1)
    (hD : D≤11) (hcarry : (D+n)/10=1)
    (hvalue : 2=(D+n)%10+D%10)
    (he : D=(a+(z+l)/10)%10+(z+a/10)%10) :
    a=1 ∧ z=9 ∧ l=1 ∧ D=11 ∧ n=0 := by
  have hD11 : D=11 := by omega
  have hn0 : n=0 := by omega
  have hp : (z+l)/10≤1 := by omega
  rcases ha with ha1|ha10
  · have hm : (1+(z+l)/10)%10=1+(z+l)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have he' : D=1+(z+l)/10+z%10 := by
      simpa only [ha1,Nat.reduceDiv,Nat.add_zero,hm] using he
    have hz9 : z=9 := by omega
    have hl1 : l=1 := by omega
    exact ⟨ha1,hz9,hl1,hD11,hn0⟩
  · have hm : (10+(z+l)/10)%10=(z+l)/10 := by omega
    have he' : D=(z+l)/10+(z+1)%10 := by
      simpa only [ha10,Nat.reduceDiv,hm] using he
    have hmod : (z+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

theorem returning_full_two_sixteen_twelve_closing
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[2,16,12,1,4]) :
    ∃ Q V,
      word (304*k-2)++R (304*k-2)=Q++[9,1,6,9,10] ∧
      exitCarry Q 1=1 ∧
      word (304*k-1)++R (304*k-1)=V++[11,7,16,0] ∧
      exitCarry V 0=0 := by
  obtain ⟨hXb,hYb,_,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨P,W,a,hX,hY,haopts,hW1⟩ :=
    EightBulkSixteenTwelveClosing.returning_full_sixteen_twelve_closing_profile
      k R hk h (P0++[2]) (by
        simpa only [List.append_assoc,List.singleton_append] using hroot)
  change X=P++[a,6,9,10] at hX
  change Y=W++[7,16,0] at hY
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm : (304*k-2)%304=302 := by omega
    simp only [word,shift,phase,hm] <;> rfl
  have hlen8 : 8≤X.length := by
    dsimp only [X]
    rw [hw]
    simp
  have hPb : bounded P := by
    intro t ht
    apply hXb t
    change t∈X
    rw [hX]
    exact List.mem_append_left _ ht
  have hPn : P≠[] := by
    intro hz
    have hh := congrArg List.length hX
    simp only [hz,List.nil_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨Q,z,hP⟩ : ∃ Q z, P=Q++[z] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,z,hP⟩
    · exact False.elim (hPn hz)
    · exact ⟨Q,z,by simpa only [List.concat_eq_append] using hP⟩
  have hQb : bounded Q := by
    intro t ht
    apply hPb t
    rw [hP]
    exact List.mem_append_left _ ht
  have hz : z≤18 := hPb z (by rw [hP]; simp)
  let l := exitCarry Q 1
  have hl : l≤1 := exit_bound Q 1 (by decide) hQb
  have hX5 : X=Q++[z,a,6,9,10] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hX
  let D := (a+(z+l)/10)%10+(z+a/10)%10
  have hD : D≤11 := existingSixteenTwelveMiddleBound a z l D haopts hz hl rfl
  obtain ⟨V,hwE⟩ := even_window_split Q [a,6,9,10] z 1 1 0 (highA 302)
  have hY4 : Y=V++[D,7,16,0] := by
    have hh := hwE.symm.trans (by simpa only [hX5,Nat.zero_add] using he)
    change V++evenTail [z,a,6,9,10] l 1 0=Y++[2] at hh
    rw [existingTwoSixteenEvenFormula z a l hz hl haopts] at hh
    have hh' : (V++[D,7,16,0])++[2]=Y++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[D] := by
    have hh : W++[7,16,0]=(V++[D])++[7,16,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY.symm.trans hY4
    exact List.append_cancel_right hh
  have hVb : bounded V := by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY4]
    exact List.mem_append_left _ ht
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) hVb
  have hcarry : (D+n)/10=1 := by
    rw [hWV,exit_append] at hW1
    exact hW1
  obtain ⟨U,hwO⟩ := odd_window_split V [D,7,16,0] 0 2
  have hraw : U++[(D+n)%10+D%10,16,12,1,4]=[9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY4] using ho)
    change U++oddTail [D,7,16,0] n 2=[9]++(word 0++R 0) at hh
    rw [existingTwoSixteenOddFormula D n hcarry] at hh
    exact hh
  have hs : 2=(D+n)%10+D%10 := by
    have hh : (U++[(D+n)%10+D%10])++[16,12,1,4]=
        (([9]++P0)++[2])++[16,12,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    have hp := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hlast.symm
  obtain ⟨ha1,hz9,hl1,hD11,hn0⟩ := closing_two_profile
    a z l D n haopts hz hl hn hD hcarry hs rfl
  refine ⟨Q,V,?_,hl1,?_,hn0⟩
  · simpa only [hz9,ha1] using hX5
  · simpa only [hD11] using hY4

theorem returning_cap_two_sixteen_twelve_closing
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[2,16,12,1,4]) :
    ∃ Q V,
      word (304*k-2)++R (304*k-2)=Q++[9,1,6,9,10] ∧
      exitCarry Q 1=1 ∧
      word (304*k-1)++R (304*k-1)=V++[11,7,16,0] ∧
      exitCarry V 0=0 := by
  apply returning_full_two_sixteen_twelve_closing k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_two_sixteen_twelve_closing
#print axioms returning_cap_two_sixteen_twelve_closing
end NeutralNineCap.EightBulkTwoSixteenTwelveClosing
