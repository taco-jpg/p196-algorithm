import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTwelveOneTerminalProfile
import P196.NeutralNineCap.EightBulkTwelveOneOpening
import P196.NeutralNineCap.EightBulkClosingFiveCorridor

/-! Correlated actual prefix carries in the original third12 branch. -/
namespace NeutralNineCap.EightBulkTwelveOnePrefixProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PrefixProfile (X : Nat → List Nat) (C : Nat → Nat) (x : Nat) : Prop :=
  (x=16 ∧ ∃ P1 P3, X 1=P1++[10,4,5] ∧ exitCarry P1 (C 1)=0 ∧
    X 3=P3++[10,0] ∧ exitCarry P3 (C 3)=1) ∨
  (x=17 ∧ ∃ P1 P3, X 1=P1++[11,4,5] ∧ exitCarry P1 (C 1)=0 ∧
    X 3=P3++[12,0] ∧ exitCarry P3 (C 3)=1) ∨
  (x=18 ∧ ∃ P1 P3, X 1=P1++[12,4,5] ∧ exitCarry P1 (C 1)=1 ∧
    X 3=P3++[15,0] ∧ exitCarry P3 (C 3)=0)

macro "existingTwelveProfile_first" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveOneOpening
    `NeutralNineCap.EightBulkTwelveOneOpening.first_formula))

macro "existingTwelveProfile_second" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveOneOpening
    `NeutralNineCap.EightBulkTwelveOneOpening.second_formula))

macro "existingTwelveProfile_third" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveOneOpening
    `NeutralNineCap.EightBulkTwelveOneOpening.third_formula))

macro "existingTwelveProfile_fourth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveOneOpening
    `NeutralNineCap.EightBulkTwelveOneOpening.fourth_formula))

macro "existingTwelveProfile_fifth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveOneOpening
    `NeutralNineCap.EightBulkTwelveOneOpening.fifth_formula))

macro "existingTwelveProfile_sixth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveOneOpening
    `NeutralNineCap.EightBulkTwelveOneOpening.sixth_formula))

private theorem opening_twelve_prefix_profile
    (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J)
    (h6 : ∀ P6 t, X 6=P6++[t] → t=4 ∨ t=13)
    (P : List Nat) (x : Nat) (hxopts : x=16 ∨ x=17 ∨ x=18)
    (hroot : X 0=P++[x,12,1,4]) : PrefixProfile X C x := by
  have hx : x≤18 := h.source_bounded 0 (by decide) x (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (h.low_binary 0 (by decide)) (by
    intro z hz
    apply h.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left _ hz)
  let L := 2+(x+c0)/10+(x+1)%10
  have hL : L≤12 := by dsimp only [L]; omega
  obtain ⟨P1,hw0⟩ := even_window_split P [12,1,4] x (C 0) 1 0 (J 0)
  have hf0 : evenTail [x,12,1,4] c0 1 0=[L,4,5,5] := existingTwelveProfile_first x c0 hx hc0
  have he0 : (P1++[L,4,5])++[5]=X 1++[5] := by
    have hh := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using h.window0)
    change P1++evenTail [x,12,1,4] c0 1 0=X 1++[5] at hh
    simpa only [hf0,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h1 : X 1=P1++[L,4,5] := (List.append_cancel_right he0).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (h.low_binary 1 (by decide)) (by
    intro z hz
    apply h.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left _ hz)
  let q := (L+c1)/10
  let z := (L+c1)%10+L%10
  have hq : q≤1 := by dsimp only [q]; omega
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [L,4,5] (C 1) 5
  have hf1 : oddTail [L,4,5] c1 5=[z,8+q,10,10] := existingTwelveProfile_second L c1 hL hc1
  have he1 : (P2++[z,8+q,10])++[10]=X 2++[10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using h.window1)
    change P2++oddTail [L,4,5] c1 5=X 2++[10] at hh
    simpa only [hf1,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h2 : X 2=P2++[z,8+q,10] := (List.append_cancel_right he1).symm
  have hz : z≤18 := h.source_bounded 2 (by decide) z (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (h.low_binary 2 (by decide)) (by
    intro v hv
    apply h.source_bounded 2 (by decide) v
    rw [h2]
    exact List.mem_append_left _ hv)
  let U := (8+q+(z+c2)/10)%10+(z+(9+q)/10)%10
  let V := (10+(8+q+(z+c2)/10)/10)%10+(9+q)%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [8+q,10] z (C 2) 1 0 (J 2)
  have hf2 : evenTail [z,8+q,10] c2 1 0=[U,V,2] := existingTwelveProfile_third z q c2 hz hq hc2
  have he2 : (P3++[U,V])++[2]=X 3++[2] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using h.window2)
    change P3++evenTail [z,8+q,10] c2 1 0=X 3++[2] at hh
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
    existingTwelveProfile_fourth U V c3
  have he3 : (P4++[K,H])++[4+(V+(U+c3)/10)/10]=X 4++[4] := by
    have hh := hw3.symm.trans (by simpa only [h3] using h.window3)
    change P4++oddTail [U,V] c3 2=X 4++[4] at hh
    simpa only [hf3,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hb3 : (V+(U+c3)/10)/10=0 := by
    have hh := congrArg (fun T : List Nat => T.getLastD 0) he3
    simp only [List.getLastD_concat] at hh
    omega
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
    existingTwelveProfile_fifth K H c4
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
    existingTwelveProfile_sixth A c5
  have he5 : (P6++[(A+c5)%10+A%10])++[10+(A+c5)/10]=X 6++[10] := by
    have hh := hw5.symm.trans (by simpa only [h5] using h.window5)
    change P6++oddTail [A] c5 5=X 6++[10] at hh
    simpa only [hf5,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hb5 : (A+c5)/10=0 := by
    have hh := congrArg (fun T : List Nat => T.getLastD 0) he5
    simp only [List.getLastD_concat] at hh
    omega
  have h6row : X 6=P6++[(A+c5)%10+A%10] := by
    have hh : (P6++[(A+c5)%10+A%10])++[10]=X 6++[10] := by
      simpa only [hb5,Nat.add_zero] using he5
    exact (List.append_cancel_right hh).symm
  have ht := h6 P6 ((A+c5)%10+A%10) h6row
  have hp := EightBulkTwelveOneTerminalProfile.terminal_profile
    x c0 L c1 z c2 U V c3 K H c4 A c5 hc0 hc1 hc2 hc3 hc4 hc5 hxopts
    rfl rfl rfl rfl rfl rfl rfl hb5 ht
  unfold PrefixProfile
  rcases hp with ⟨hxv,hLv,hUv,hVv,_,hc1v,hc3v,_⟩|
    ⟨hxv,hLv,hUv,hVv,_,hc1v,hc3v,_⟩|⟨hxv,hLv,hUv,hVv,_,hc1v,hc3v,_⟩
  · left
    refine ⟨hxv,P1,P3,?_,hc1v,?_,hc3v⟩
    · simpa only [hLv] using h1
    · simpa only [hUv,hVv] using h3
  · right
    left
    refine ⟨hxv,P1,P3,?_,hc1v,?_,hc3v⟩
    · simpa only [hLv] using h1
    · simpa only [hUv,hVv] using h3
  · right
    right
    refine ⟨hxv,P1,P3,?_,hc1v,?_,hc3v⟩
    · simpa only [hLv] using h1
    · simpa only [hUv,hVv] using h3

theorem returning_full_twelve_one_prefix_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : word 0++R 0=P++[x,12,1,4]) :
    PrefixProfile (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) x := by
  have hxopts := EightBulkTwelveOneOpening.returning_full_twelve_one_fourth_options
    k R hk h P x hroot
  have hterminal6 : ∀ P6 t, word 6++R 6=P6++[t] → t=4 ∨ t=13 := by
    intro P6 t hs
    have hstep := h 6 (by omega)
    have hm : (6+1)%(304*k)=7 := Nat.mod_eq_of_lt (by omega)
    have ha : Accept (rightFrameAt 6) (P6++[t]) (word 7++R 7) := by
      simpa only [hm,existingEightTailWordNext,hs,Nat.reduceAdd] using hstep
    have hf : N76LiteralBridge.TerminalRightEnd.Fields
        (rightFrameAt 6) (highA 6) (highA 6) := by
      exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact N76LiteralBridge.TerminalRightEnd.last_coefficient
      (rightFrameAt 6) (highA 6) (highA 6) hf P6 (word 7++R 7) t ha
  exact opening_twelve_prefix_profile _ _ _
    (existingClosingOpeningWindows k R hk h) hterminal6 P x hxopts hroot

theorem returning_cap_twelve_one_prefix_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : R 0=P++[x,12,1,4]) :
    PrefixProfile (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) x := by
  apply returning_full_twelve_one_prefix_profile k R hk h (word 0++P) x
  simp only [hroot,List.append_assoc]

#print axioms returning_full_twelve_one_prefix_profile
#print axioms returning_cap_twelve_one_prefix_profile
end NeutralNineCap.EightBulkTwelveOnePrefixProfile
