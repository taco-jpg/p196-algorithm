import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFourteenOneOpening

/-! Refine the surviving original [15,14,1,4] branch.
The six opening windows force three actual prefix carries and every
displayed suffix. This strengthens the existing x=15 selection while
keeping the same rows and the same positive304*k family.
Strict compilation remains pending until the successor gate. -/
namespace NeutralNineCap.EightBulkFourteenOneProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFourteenProfileFirst" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneOpening
    `NeutralNineCap.EightBulkFourteenOneOpening.first_formula))
macro "existingFourteenProfileSecond" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneOpening
    `NeutralNineCap.EightBulkFourteenOneOpening.second_formula))
macro "existingFourteenProfileThird" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneOpening
    `NeutralNineCap.EightBulkFourteenOneOpening.third_formula))
macro "existingFourteenProfileFourth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneOpening
    `NeutralNineCap.EightBulkFourteenOneOpening.fourth_formula))
macro "existingFourteenProfileFifth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneOpening
    `NeutralNineCap.EightBulkFourteenOneOpening.fifth_formula))
macro "existingFourteenProfileSixth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneOpening
    `NeutralNineCap.EightBulkFourteenOneOpening.sixth_formula))

private theorem profile_L (c L : Nat) (hc : c≤1)
    (h : L=4+(15+c)/10+(15+1)%10) : L=11 := by omega

private theorem profile_q (c : Nat) (hc : c≤1) :
    (11+c)/10=1 := by omega

private theorem profile_z (c z : Nat) (hc : c≤1)
    (h : z=(11+c)%10+11%10) : z=2+c := by omega

private theorem profile_U (c d U : Nat) (hc : c≤1) (hd : d≤1)
    (h : U=(13+(2+c+d)/10)%10+(2+c+1)%10) : U=6+c := by omega

private theorem profile_V (c d V : Nat) (hc : c≤1) (hd : d≤1)
    (h : V=(10+(13+(2+c+d)/10)/10)%10+4) : V=5 := by omega

private theorem profile_K (c d K : Nat) (hc : c≤1) (hd : d≤1)
    (h : K=(6+c+d)%10+(6+c)%10) : K=12+2*c+d := by omega

private theorem profile_H (c d H : Nat) (hc : c≤1) (hd : d≤1)
    (h : H=(5+(6+c+d)/10)%10+5) : H=10 := by omega

private theorem profile_A (c d e A : Nat)
    (hc : c≤1) (hd : d≤1) (he : e≤1)
    (h : A=(10+(12+2*c+d+e)/10)%10+(12+2*c+d+1)%10) :
    A=4+2*c+d := by omega

private theorem profile_terminal (c d e : Nat)
    (hc : c≤1) (hd : d≤1) (he : e≤1)
    (h : (4+2*c+d+e)%10+(4+2*c+d)%10=4 ∨
         (4+2*c+d+e)%10+(4+2*c+d)%10=13) :
    c=1 ∧ d=0 ∧ e=1 := by omega

/-- The terminal condition fixes the three carries; no independent
choice of a normalization carry is introduced. -/
theorem opening_fifteen_scalar_profile
    (c0 L c1 z c2 U V c3 K H c4 A c5 : Nat)
    (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1)
    (hc3 : c3≤1) (hc4 : c4≤1) (hc5 : c5≤1)
    (hL : L=4+(15+c0)/10+(15+1)%10)
    (hz : z=(L+c1)%10+L%10)
    (hU : U=(12+(L+c1)/10+(z+c2)/10)%10+
      (z+(13+(L+c1)/10)/10)%10)
    (hV : V=(10+(12+(L+c1)/10+(z+c2)/10)/10)%10+
      (13+(L+c1)/10)%10)
    (hK : K=(U+c3)%10+(U+V/10)%10)
    (hH : H=(V+(U+c3)/10)%10+V%10)
    (hA : A=(H+(K+c4)/10)%10+(K+H/10)%10)
    (hterminal : (A+c5)%10+A%10=4 ∨ (A+c5)%10+A%10=13) :
    L=11 ∧ z=3 ∧ U=7 ∧ V=5 ∧ K=14 ∧ H=10 ∧ A=6 ∧
    c1=1 ∧ c3=0 ∧ c5=1 := by
  have hl11 : L=11 := profile_L c0 L hc0 hL
  have hq1 : (L+c1)/10=1 := by
    simpa only [hl11] using profile_q c1 hc1
  have hzlin : z=2+c1 := profile_z c1 z hc1
    (by simpa only [hl11] using hz)
  have hulin : U=6+c1 := profile_U c1 c2 U hc1 hc2
    (by simpa only [hq1,hzlin,Nat.reduceAdd,Nat.reduceDiv] using hU)
  have hv5 : V=5 := profile_V c1 c2 V hc1 hc2
    (by simpa only [hq1,hzlin,Nat.reduceAdd,Nat.reduceMod] using hV)
  have hklin : K=12+2*c1+c3 := profile_K c1 c3 K hc1 hc3
    (by simpa only [hulin,hv5,Nat.reduceDiv,Nat.add_zero] using hK)
  have hh10 : H=10 := profile_H c1 c3 H hc1 hc3
    (by simpa only [hulin,hv5,Nat.reduceMod] using hH)
  have halin : A=4+2*c1+c3 := profile_A c1 c3 c4 A hc1 hc3 hc4
    (by simpa only [hh10,hklin,Nat.reduceDiv] using hA)
  obtain ⟨hc11,hc30,hc51⟩ := profile_terminal c1 c3 c5 hc1 hc3 hc5
    (by simpa only [halin] using hterminal)
  refine ⟨hl11,?_,?_,hv5,?_,hh10,?_,hc11,hc30,hc51⟩
  · simpa only [hc11,Nat.reduceAdd] using hzlin
  · simpa only [hc11,Nat.reduceAdd] using hulin
  · simpa only [hc11,hc30,Nat.reduceMul,Nat.reduceAdd] using hklin
  · simpa only [hc11,hc30,Nat.reduceMul,Nat.reduceAdd] using halin

/-- Six suffixes and three actual prefix exits on one unchanged clock. -/
def OpeningProfile (X : Nat → List Nat) (C : Nat → Nat) : Prop :=
  ∃ P1 P2 P3 P4 P5 P6 : List Nat,
    X 1=P1++[11,6,5] ∧ X 2=P2++[3,13,10] ∧
    X 3=P3++[7,5] ∧ X 4=P4++[14,10] ∧
    X 5=P5++[6] ∧ X 6=P6++[13] ∧
    exitCarry P1 (C 1)=1 ∧ exitCarry P3 (C 3)=0 ∧
    exitCarry P5 (C 5)=1

private theorem opening_fifteen_profile
    (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J)
    (h6 : ∀ P6 t, X 6=P6++[t] → t=4 ∨ t=13)
    (P : List Nat) (hroot : X 0=P++[15,14,1,4]) :
    OpeningProfile X C := by
  have hx : (15 : Nat)≤18 := by decide
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (h.low_binary 0 (by decide)) (by
    intro z hz
    apply h.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left _ hz)
  let L := 4+(15+c0)/10+(15+1)%10
  have hLfixed : L=11 := profile_L c0 L hc0 rfl
  have hL : L≤14 := by rw [hLfixed]; decide
  obtain ⟨P1,hw0⟩ := even_window_split P [14,1,4] 15 (C 0) 1 0 (J 0)
  have hf0 : evenTail [15,14,1,4] c0 1 0=[L,6,5,5] := existingFourteenProfileFirst 15 c0 hx hc0
  have he0 : (P1++[L,6,5])++[5]=X 1++[5] := by
    have hh := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using h.window0)
    change P1++evenTail [15,14,1,4] c0 1 0=X 1++[5] at hh
    simpa only [hf0,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h1 : X 1=P1++[L,6,5] := (List.append_cancel_right he0).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (h.low_binary 1 (by decide)) (by
    intro z hz
    apply h.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left _ hz)
  let q := (L+c1)/10
  let z := (L+c1)%10+L%10
  have hq : q≤1 := by
    dsimp only [q]
    rw [hLfixed]
    exact Nat.le_of_eq (profile_q c1 hc1)
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [L,6,5] (C 1) 5
  have hf1 : oddTail [L,6,5] c1 5=[z,12+q,10,10] := existingFourteenProfileSecond L c1 hL hc1
  have he1 : (P2++[z,12+q,10])++[10]=X 2++[10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using h.window1)
    change P2++oddTail [L,6,5] c1 5=X 2++[10] at hh
    simpa only [hf1,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h2 : X 2=P2++[z,12+q,10] := (List.append_cancel_right he1).symm
  have hz : z≤18 := h.source_bounded 2 (by decide) z (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (h.low_binary 2 (by decide)) (by
    intro v hv
    apply h.source_bounded 2 (by decide) v
    rw [h2]
    exact List.mem_append_left _ hv)
  let U := (12+q+(z+c2)/10)%10+(z+(13+q)/10)%10
  let V := (10+(12+q+(z+c2)/10)/10)%10+(13+q)%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [12+q,10] z (C 2) 1 0 (J 2)
  have hf2 : evenTail [z,12+q,10] c2 1 0=[U,V,2] := existingFourteenProfileThird z q c2 hz hq hc2
  have he2 : (P3++[U,V])++[2]=X 3++[2] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using h.window2)
    change P3++evenTail [z,12+q,10] c2 1 0=X 3++[2] at hh
    simpa only [hf2,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h3 : X 3=P3++[U,V] := (List.append_cancel_right he2).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (h.low_binary 3 (by decide)) (by
    intro v hv
    apply h.source_bounded 3 (by decide) v
    rw [h3]
    exact List.mem_append_left _ hv)
  let K := (U+c3)%10+(U+V/10)%10
  let H := (V+(U+c3)/10)%10+V%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [U,V] (C 3) 2
  have hf3 : oddTail [U,V] c3 2=[K,H,4+(V+(U+c3)/10)/10] :=
    existingFourteenProfileFourth U V c3
  have he3 : (P4++[K,H])++[4+(V+(U+c3)/10)/10]=X 4++[4] := by
    have hh := hw3.symm.trans (by simpa only [h3] using h.window3)
    change P4++oddTail [U,V] c3 2=X 4++[4] at hh
    simpa only [hf3,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hb3 : (V+(U+c3)/10)/10=0 := by
    have hh := congrArg (fun T : List Nat => T.getLastD 0) he3
    simp only [List.getLastD_concat] at hh
    exact Nat.add_left_cancel (hh.trans (Nat.add_zero 4).symm)
  have h4 : X 4=P4++[K,H] := by
    have hh : (P4++[K,H])++[4]=X 4++[4] := by
      simpa only [hb3,Nat.add_zero] using he3
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (h.low_binary 4 (by decide)) (by
    intro v hv
    apply h.source_bounded 4 (by decide) v
    rw [h4]
    exact List.mem_append_left _ hv)
  let A := (H+(K+c4)/10)%10+(K+H/10)%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [H] K (C 4) 0 4 (J 4)
  have hf4 : evenTail [K,H] c4 0 4=[A,4+(H+(K+c4)/10)/10+H%10] :=
    existingFourteenProfileFifth K H c4
  have he4 : (P5++[A])++[4+(H+(K+c4)/10)/10+H%10]=X 5++[5] := by
    have hh := hw4.symm.trans (by simpa only [h4] using h.window4)
    change P5++evenTail [K,H] c4 0 4=X 5++[5] at hh
    simpa only [hf4,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hb4 : 4+(H+(K+c4)/10)/10+H%10=5 := by
    have hh := congrArg (fun T : List Nat => T.getLastD 0) he4
    simpa only [List.getLastD_concat] using hh
  have h5 : X 5=P5++[A] := by
    have hh : (P5++[A])++[5]=X 5++[5] := by simpa only [hb4] using he4
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := exit_bound P5 (C 5) (h.low_binary 5 (by decide)) (by
    intro v hv
    apply h.source_bounded 5 (by decide) v
    rw [h5]
    exact List.mem_append_left _ hv)
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [A] (C 5) 5
  have hf5 : oddTail [A] c5 5=[(A+c5)%10+A%10,10+(A+c5)/10] :=
    existingFourteenProfileSixth A c5
  have he5 : (P6++[(A+c5)%10+A%10])++[10+(A+c5)/10]=X 6++[10] := by
    have hh := hw5.symm.trans (by simpa only [h5] using h.window5)
    change P6++oddTail [A] c5 5=X 6++[10] at hh
    simpa only [hf5,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hb5 : (A+c5)/10=0 := by
    have hh := congrArg (fun T : List Nat => T.getLastD 0) he5
    simp only [List.getLastD_concat] at hh
    exact Nat.add_left_cancel (hh.trans (Nat.add_zero 10).symm)
  have h6s : X 6=P6++[(A+c5)%10+A%10] := by
    have hh : (P6++[(A+c5)%10+A%10])++[10]=X 6++[10] := by
      simpa only [hb5,Nat.add_zero] using he5
    exact (List.append_cancel_right hh).symm
  obtain ⟨hL11,hz3,hU7,hV5,hK14,hH10,hA6,hc11,hc30,hc51⟩ :=
    opening_fifteen_scalar_profile c0 L c1 z c2 U V c3 K H c4 A c5
      hc0 hc1 hc2 hc3 hc4 hc5 rfl rfl rfl rfl rfl rfl rfl
      (h6 P6 ((A+c5)%10+A%10) h6s)
  refine ⟨P1,P2,P3,P4,P5,P6,?_,?_,?_,?_,?_,?_,hc11,hc30,hc51⟩
  · simpa only [hL11] using h1
  · have hq1 : q=1 := by
      dsimp only [q]
      simpa only [hL11] using profile_q c1 hc1
    simpa only [hz3,hq1,Nat.reduceAdd] using h2
  · simpa only [hU7,hV5] using h3
  · simpa only [hK14,hH10] using h4
  · simpa only [hA6] using h5
  · simpa only [hA6,hc51,Nat.reduceAdd,Nat.reduceMod] using h6s


/-- The original return fixes all six opening suffixes and three odd-row
prefix carries. The supplied root prefix still contains the full bulk. -/
theorem returning_full_fourteen_one_opening_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : word 0++R 0=P++[x,14,1,4]) :
    x=15 ∧ ∃ P1 P2 P3 P4 P5 P6 : List Nat,
      word 1++R 1=P1++[11,6,5] ∧ word 2++R 2=P2++[3,13,10] ∧
      word 3++R 3=P3++[7,5] ∧ word 4++R 4=P4++[14,10] ∧
      word 5++R 5=P5++[6] ∧ word 6++R 6=P6++[13] ∧
      exitCarry P1 0=1 ∧ exitCarry P3 0=0 ∧ exitCarry P5 0=1 := by
  have hx15 := EightBulkFourteenOneOpening.returning_full_fourteen_one_fourth_eq_fifteen
    k R hk h P x hroot
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingClosingOpeningWindows k R hk h
  have hterminal6 : ∀ P6 t, X 6=P6++[t] → t=4 ∨ t=13 := by
    intro P6 t hs
    change word 6++R 6=P6++[t] at hs
    have hstep := h 6 (by omega)
    have hm : (6+1)%(304*k)=7 := Nat.mod_eq_of_lt (by omega)
    have ha : Accept (rightFrameAt 6) (P6++[t]) (word 7++R 7) := by
      simpa only [hm,existingEightTailWordNext,hs,Nat.reduceAdd] using hstep
    have hf : N76LiteralBridge.TerminalRightEnd.Fields
        (rightFrameAt 6) (highA 6) (highA 6) := by
      exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact N76LiteralBridge.TerminalRightEnd.last_coefficient
      (rightFrameAt 6) (highA 6) (highA 6) hf P6 (word 7++R 7) t ha
  have hs : X 0=P++[15,14,1,4] := by
    simpa only [hx15] using hroot
  obtain ⟨P1,P2,P3,P4,P5,P6,h1,h2,h3,h4,h5,h6,hc1,hc3,hc5⟩ :=
    opening_fifteen_profile X C (fun _ => 9) hW hterminal6 P hs
  exact ⟨hx15,P1,P2,P3,P4,P5,P6,h1,h2,h3,h4,h5,h6,hc1,hc3,hc5⟩

/-- The free-cap statement retains the complete collar in every actual row. -/
theorem returning_cap_fourteen_one_opening_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : R 0=P++[x,14,1,4]) :
    x=15 ∧ ∃ P1 P2 P3 P4 P5 P6 : List Nat,
      word 1++R 1=P1++[11,6,5] ∧ word 2++R 2=P2++[3,13,10] ∧
      word 3++R 3=P3++[7,5] ∧ word 4++R 4=P4++[14,10] ∧
      word 5++R 5=P5++[6] ∧ word 6++R 6=P6++[13] ∧
      exitCarry P1 0=1 ∧ exitCarry P3 0=0 ∧ exitCarry P5 0=1 := by
  apply returning_full_fourteen_one_opening_profile k R hk h (word 0++P) x
  simp only [hroot,List.append_assoc]

#print axioms opening_fifteen_scalar_profile
#print axioms returning_full_fourteen_one_opening_profile
#print axioms returning_cap_fourteen_one_opening_profile
end NeutralNineCap.EightBulkFourteenOneProfile
