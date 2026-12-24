import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFourThirteenCorridor
import P196.N152CarrySeparation.RepairedUniform

/-! The exceptional root [9,10,1,4] is propagated through its actual
opening windows. Its first target prefix is explicit, including the
source-dependent low pad. No returned row or clock is replaced. -/
namespace NeutralNineCap.EightBulkNineTenCorridor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingNineTenImage3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenCorridor
    `NeutralNineCap.EightBulkFourThirteenCorridor.image3))
macro "existingNineTenImage5" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenCorridor
    `NeutralNineCap.EightBulkFourThirteenCorridor.image5_raw))
macro "existingNineTenImage6" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenCorridor
    `NeutralNineCap.EightBulkFourThirteenCorridor.image6))
macro "existingNineTenTerminalSix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenCorridor
    `NeutralNineCap.EightBulkFourThirteenCorridor.phase_six_terminal_options))

def firstPrefix (P : List Nat) (c J : Nat) : List Nat :=
  window P c 1 [(9+exitCarry P c)%10] [J] []

/-- Exact complete first-window decomposition, with the actual source
exit retained in the low pad of the first target prefix. -/
theorem first_window (P : List Nat) (c J : Nat)
    (he : exitCarry P c≤1) :
    window (P++[9,10,1,4]) c 1
      [exitCarry (P++[9,10,1,4]) c] [J] [] =
      firstPrefix P c J++[exitCarry P c,2,5,5] := by
  have h9 : (9+exitCarry P c)/10=exitCarry P c := by omega
  have h10 : (10+exitCarry P c)/10=1 := by omega
  have hm10 : (10+exitCarry P c)%10=exitCarry P c := by omega
  have hx : exitCarry (P++[9,10,1,4]) c=0 := by
    simp [exit_append,exitCarry,h9,h10]
  have hlo : digits (P++[9,10,1,4]) c=
      digits P c++[(9+exitCarry P c)%10,exitCarry P c,2,4] := by
    simp [digits_append,digits,h9,h10,hm10]
  have hhi : (digits (P++[9,10,1,4]).reverse 1).reverse=
      (digits P.reverse 1).reverse++[0,0,1,5] := by
    simp [List.reverse_append,digits_append,exitCarry,digits]
  have hz := N76UniformCapGluing.zip_uniform_join
    (digits P c++[(9+exitCarry P c)%10])
    ([J]++(digits P.reverse 1).reverse)
    [exitCarry P c,2,4,0] [0,0,1,5] 0 0
    (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·)
      (digits P c++[(9+exitCarry P c)%10,exitCarry P c,2,4,0])
      ([J]++((digits P.reverse 1).reverse++[0,0,1,5])) =
      firstPrefix P c J++[exitCarry P c,2,5,5] := by
    simpa [firstPrefix,window,List.append_assoc] using hz
  simpa only [window,hx,hlo,hhi,List.append_nil,List.append_assoc,
    List.cons_append,List.nil_append] using hz'

structure Corridor (X : Nat → List Nat) (C J : Nat → Nat)
    (P : List Nat) : Prop where
  first_bounded : bounded (firstPrefix P (C 0) (J 0))
  first_carry : exitCarry (firstPrefix P (C 0) (J 0)) (C 1)=1
  route :
    let e := exitCarry P (C 0)
    ∃ P2 P3 P4 P5 P6 : List Nat,
      X 1=firstPrefix P (C 0) (J 0)++[e,2,5] ∧
      X 2=P2++[2*e+1,4,10] ∧
      X 3=P3++[5+2*e,5] ∧
      X 4=P4++[10+4*e,10] ∧
      X 5=P5++[2+4*e] ∧
      X 6=P6++[4+9*e] ∧
      exitCarry P3 (C 3)=0 ∧ exitCarry P5 (C 5)=e

private theorem image1 (e c : Nat) (he : e≤1) (hc : c≤1) :
    oddTail [e,2,5] c 5=[2*e+c,4,10,10] := by
  have hd : (e+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (e+c)%10=e+c := Nat.mod_eq_of_lt (by omega)
  have he0 : e%10=e := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,he0] <;> omega

private theorem image2 (e c j : Nat)
    (he : e≤1) (hc : c≤1) (hj : j≤1) :
    evenTail [2*e+c,4,10] j 1 0=[4+2*e+c,5,2] := by
  have hd : (2*e+c+j)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2*e+c)%10=2*e+c := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem image4_raw (q c : Nat) (hq : q≤18) (hc : c≤1) :
    evenTail [q,10] c 0 4=[(q+c)/10+(q+1)%10,5] := by
  have hb : (q+c)/10≤1 := by omega
  have hm : (10+(q+c)/10)%10=(q+c)/10 := by omega
  have hd : (10+(q+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem image4_bound (q c : Nat)
    (hq : 8≤q ∧ q≤15) (hc : c≤1) :
    (q+c)/10+(q+1)%10≤9 := by
  by_cases hlow : q≤8
  · have hd : (q+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : q=9
    · have hm : (q+1)%10=0 := by omega
      have hd : (q+c)/10≤1 := by omega
      omega
    · have hd : (q+c)/10=1 := by omega
      have hm : (q+1)%10=q-9 := by omega
      omega

private theorem selected_carries (e c1 c3 c4 c5 q b a : Nat)
    (he : e≤1) (h1 : c1≤1) (h3 : c3≤1)
    (h4 : c4≤1) (h5 : c5≤1)
    (hq : q=8+4*e+2*c1+c3)
    (hb : b=(q+c4)/10+(q+1)%10)
    (ha : a=2*b+c5) (ht : a=4 ∨ a=13) :
    c1=1 ∧ c3=0 ∧ c5=e ∧ q=10+4*e ∧ b=2+4*e ∧ a=4+9*e := by
  have hqb : 8≤q ∧ q≤15 := by omega
  have hq10 : 10≤q := by
    by_cases hlow : q≤8
    · have hd : (q+c4)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
      rcases ht with h4a|h13a <;> omega
    · by_cases h9 : q=9
      · have hm : (q+1)%10=0 := by omega
        have hd : (q+c4)/10≤1 := by omega
        rcases ht with h4a|h13a <;> omega
      · omega
  have hd : (q+c4)/10=1 := by omega
  have hm : (q+1)%10=q-9 := by omega
  have hb' : b=q-8 := by omega
  have hebits : e=0 ∨ e=1 := by omega
  rcases hebits with he0|he1 <;> rcases ht with h4a|h13a <;> omega

/-- The seven complete opening windows determine the first target
prefix and all three selected odd-prefix exits. -/
theorem opening_nine_ten_corridor
    (X : Nat → List Nat) (C J : Nat → Nat)
    (hW : OpeningWindows X C J) (P : List Nat)
    (hroot : X 0=P++[9,10,1,4]) : Corridor X C J P := by
  have prefix_bound (t : Nat) (ht : t<7) (Q S : List Nat)
      (hX : X t=Q++S) : exitCarry Q (C t)≤1 :=
    exit_bound Q (C t) (hW.low_binary t ht) (by
      intro z hz
      apply hW.source_bounded t ht z
      rw [hX]
      exact List.mem_append_left S hz)
  let e := exitCarry P (C 0)
  have he : e≤1 := prefix_bound 0 (by decide) P [9,10,1,4] hroot
  let F := firstPrefix P (C 0) (J 0)
  have hw0 : window (P++[9,10,1,4]) (C 0) 1
      [exitCarry (P++[9,10,1,4]) (C 0)] [J 0] []=X 1++[5] := by
    simpa only [hroot,Nat.zero_add] using hW.window0
  rw [first_window P (C 0) (J 0) he] at hw0
  have h1 : X 1=F++[e,2,5] := by
    have hh : (F++[e,2,5])++[5]=X 1++[5] := by
      simpa only [F,e,List.append_assoc,List.cons_append,List.nil_append] using hw0
    exact (List.append_cancel_right hh).symm
  have hF : bounded F := by
    intro z hz
    apply hW.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left [e,2,5] hz
  let c1 := exitCarry F (C 1)
  have hc1 : c1≤1 := prefix_bound 1 (by decide) F [e,2,5] h1
  obtain ⟨P2,hw1⟩ := odd_window_split F [e,2,5] (C 1) 5
  have h2 : X 2=P2++[2*e+c1,4,10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [e,2,5] c1 5=X 2++[10] at hh
    rw [image1 e c1 he hc1] at hh
    have hh' : (P2++[2*e+c1,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [4,10] (2*e+c1) (C 2) 1 0 (J 2)
  have h3 : X 3=P3++[4+2*e+c1,5] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [2*e+c1,4,10] c2 1 0=X 3++[2] at hh
    rw [image2 e c1 c2 he hc1 hc2] at hh
    have hh' : (P3++[4+2*e+c1,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound 3 (by decide) P3 _ h3
  let q := 8+4*e+2*c1+c3
  have hqb : 8≤q ∧ q≤15 := by dsimp only [q]; omega
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [4+2*e+c1,5] (C 3) 2
  have h4 : X 4=P4++[q,10] := by
    have hh := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [4+2*e+c1,5] c3 2=X 4++[4] at hh
    rw [existingNineTenImage3 (4+2*e+c1) c3 (by omega) hc3] at hh
    have hqeq : 2*(4+2*e+c1)+c3=q := by dsimp only [q]; omega
    have hh' : (P4++[q,10])++[4]=X 4++[4] := by
      simpa only [hqeq,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound 4 (by decide) P4 _ h4
  let b := (q+c4)/10+(q+1)%10
  have hb9 : b≤9 := image4_bound q c4 hqb hc4
  obtain ⟨P5,hw4⟩ := even_window_split P4 [10] q (C 4) 0 4 (J 4)
  have h5 : X 5=P5++[b] := by
    have hh := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [q,10] c4 0 4=X 5++[5] at hh
    rw [image4_raw q c4 (by omega) hc4] at hh
    have hh' : (P5++[b])++[5]=X 5++[5] := by
      simpa only [b,List.append_assoc,List.singleton_append] using hh
    exact (List.append_cancel_right hh').symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound 5 (by decide) P5 _ h5
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [b] (C 5) 5
  have he5 : (P6++[(b+c5)%10+b])++[10+(b+c5)/10]=X 6++[10] := by
    have hh := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [b] c5 5=X 6++[10] at hh
    rw [existingNineTenImage5 b c5 hb9] at hh
    simpa only [List.append_assoc,List.singleton_append] using hh
  have hborder5 : 10+(b+c5)/10=10 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) he5
    simpa only [List.getLastD_concat] using hh
  have hreset5 : (b+c5)/10=0 := by omega
  have hmod5 : (b+c5)%10=b+c5 := Nat.mod_eq_of_lt (by omega)
  let a := 2*b+c5
  have h6 : X 6=P6++[a] := by
    have heq : (b+c5)%10+b=a := by dsimp only [a]; omega
    have hh : (P6++[a])++[10]=X 6++[10] := by
      simpa only [heq,hborder5] using he5
    exact (List.append_cancel_right hh).symm
  have ha : a≤18 := hW.source_bounded 6 (by decide) a (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound 6 (by decide) P6 _ h6
  obtain ⟨P7,hw6⟩ := even_window_split P6 [] a (C 6) 1 0 (J 6)
  have he6 : P7++[(a+c6)/10+(a+1)%10]=X 7++[5] := by
    have hh := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [a] c6 1 0=X 7++[5] at hh
    simpa only [existingNineTenImage6 a c6] using hh
  have hterminal : (a+c6)/10+(a+1)%10=5 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) he6
    simpa only [List.getLastD_concat] using hh
  have hopts := existingNineTenTerminalSix a c6 ha hc6 hterminal
  have hselect := selected_carries e c1 c3 c4 c5 q b a
    he hc1 hc3 hc4 hc5 rfl rfl rfl hopts
  rcases hselect with ⟨hc11,hc30,hc5e,hqeq,hbeq,haeq⟩
  refine ⟨hF,hc11,P2,P3,P4,P5,P6,h1,?_,?_,?_,?_,?_,hc30,hc5e⟩
  · simpa only [hc11] using h2
  · have hp : 4+2*e+c1=5+2*e := by omega
    simpa only [hp] using h3
  · simpa only [hqeq] using h4
  · simpa only [hbeq] using h5
  · simpa only [haeq] using h6

/-- The explicit first prefix and its exit1 belong to the original
positive whole-clock returned family. -/
theorem returning_full_nine_ten_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,10,1,4]) :
    Corridor (fun t => word t++R t)
      (fun t => if t%2=0 then 1 else 0) (fun _ => 9) P :=
  opening_nine_ten_corridor _ _ _
    (existingSevenTailOpeningWindows k R hk h) P hroot

/-- The free-cap statement retains the complete eight-cell collar. -/
theorem returning_cap_nine_ten_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[9,10,1,4]) :
    Corridor (fun t => word t++R t)
      (fun t => if t%2=0 then 1 else 0) (fun _ => 9) (word 0++P) := by
  apply returning_full_nine_ten_corridor k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms first_window
#print axioms opening_nine_ten_corridor
#print axioms returning_full_nine_ten_corridor
#print axioms returning_cap_nine_ten_corridor
end NeutralNineCap.EightBulkNineTenCorridor
