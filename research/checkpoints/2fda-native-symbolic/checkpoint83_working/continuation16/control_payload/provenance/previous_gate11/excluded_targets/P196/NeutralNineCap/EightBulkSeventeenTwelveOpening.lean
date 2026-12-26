import P196.NeutralNineCap.EightBulkTwelveOnePrefixProfile
import P196.NeutralNineCap.EightBulkSeventeenTwelvePredecessors
import P196.NeutralNineCap.EightBulkSeventeenTwelveOpeningArithmetic
import P196.NeutralNineCap.EightBulkCropPredecessor

/-! Seven original opening windows and the actual first crop sharpen the
closing predecessor bound for [17,12,1,4]. Every prefix and carry below
belongs to the original positive304*k returned family. -/
namespace NeutralNineCap.EightBulkSeventeenTwelveOpening
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def CarryProfile (X : Nat → List Nat) (C : Nat → Nat) : Prop :=
  ∃ P2 P5 G W, X 2=P2++[G,2,9,10] ∧ exitCarry P2 (C 2)=1 ∧
    X 5=P5++[W,6] ∧ exitCarry P5 (C 5)=1

private theorem first_formula (s c : Nat) (hs : s≤18) (hc : c≤1) :
    evenTail [s,17,12,1,4] c 1 0=
      [7+(s+c)/10+(s+1)%10,11,4,5,5] := by
  have hq : (s+c)/10≤1 := by omega
  have hd : (17+(s+c)/10)/10=1 := by omega
  have hm : (17+(s+c)/10)%10=7+(s+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem second_formula (F c : Nat) (hq : (F+c)/10=0) :
    oddTail [F,11,4,5] c 5=
      [(F+c)%10+(F+1)%10,2,9,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem third_formula (G c : Nat) (hG : G≤18) (hc : c≤1) :
    evenTail [G,2,9,10] c 1 0=
      [2+(G+c)/10+G%10,12,0,2] := by
  have hq : (G+c)/10≤1 := by omega
  have hd : (2+(G+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+(G+c)/10)%10=2+(G+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem fourth_formula (J c : Nat) (hq : (J+c)/10=1) :
    oddTail [J,12,0] c 2=[(J+c)%10+(J+1)%10,5,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem fifth_formula (K c : Nat) (hK : K≤18) (hc : c≤1) :
    evenTail [K,5,1] c 0 4=[5+(K+c)/10+K%10,6,5] := by
  have hq : (K+c)/10≤1 := by omega
  have hd : (5+(K+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+(K+c)/10)%10=5+(K+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem sixth_formula (W c : Nat) (hW : W≤18) (hc : c≤1) :
    oddTail [W,6] c 5=[(W+c)%10+W%10,12+(W+c)/10,10] := by
  have hq : (W+c)/10≤1 := by omega
  have hd : (6+(W+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+(W+c)/10)%10=6+(W+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hs : (6+(W+c)/10)+6=12+(W+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hs]

private theorem seventh_formula (T c : Nat) (hT : T≤18) (hc : c≤1) :
    evenTail [T,13] c 1 0=[3+(T+c)/10+(T+1)%10,5] := by
  have hq : (T+c)/10≤1 := by omega
  have hd : (13+(T+c)/10)/10=1 := by omega
  have hm : (13+(T+c)/10)%10=3+(T+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem opening_seventeen_profile
    (X : Nat → List Nat) (C H : Nat → Nat)
    (h : OpeningWindows X C H)
    (hterminal6 : ∀ P6 t, X 6=P6++[t] → t=4 ∨ t=13)
    (hterminal7 : ∀ P7 g, X 7=P7++[g] → g=0 ∨ g=2 ∨ g=5 ∨ g=7)
    (P : List Nat) (s : Nat) (hsmin : 2≤s)
    (hroot : X 0=P++[s,17,12,1,4])
    (hprofile : EightBulkTwelveOnePrefixProfile.PrefixProfile X C 17) :
    s=10 ∧ CarryProfile X C := by
  obtain ⟨Q1,Q3,hQ1,hQ1carry,hQ3,hQ3carry⟩ :
      ∃ Q1 Q3, X 1=Q1++[11,4,5] ∧ exitCarry Q1 (C 1)=0 ∧
        X 3=Q3++[12,0] ∧ exitCarry Q3 (C 3)=1 := by
    unfold EightBulkTwelveOnePrefixProfile.PrefixProfile at hprofile
    rcases hprofile with ⟨hf,_⟩|⟨_,hp⟩|⟨hf,_⟩
    · omega
    · exact hp
    · omega
  have hs : s≤18 := h.source_bounded 0 (by decide) s (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (h.low_binary 0 (by decide)) (by
    intro z hz
    apply h.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left _ hz)
  let F := 7+(s+c0)/10+(s+1)%10
  obtain ⟨P1,hw0⟩ := even_window_split P [17,12,1,4] s (C 0) 1 0 (H 0)
  have h1 : X 1=P1++[F,11,4,5] := by
    have hh := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using h.window0)
    change P1++evenTail [s,17,12,1,4] c0 1 0=X 1++[5] at hh
    rw [first_formula s c0 hs hc0] at hh
    have hh' : (P1++[F,11,4,5])++[5]=X 1++[5] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hQ1eq : Q1=P1++[F] := by
    have hh : Q1++[11,4,5]=(P1++[F])++[11,4,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (h.low_binary 1 (by decide)) (by
    intro z hz
    apply h.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left _ hz)
  have hcarry1 : (F+c1)/10=0 := by
    rw [hQ1eq,exit_append] at hQ1carry
    exact hQ1carry
  let G := (F+c1)%10+(F+1)%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [F,11,4,5] (C 1) 5
  have h2 : X 2=P2++[G,2,9,10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using h.window1)
    change P2++oddTail [F,11,4,5] c1 5=X 2++[10] at hh
    rw [second_formula F c1 hcarry1] at hh
    have hh' : (P2++[G,2,9,10])++[10]=X 2++[10] := by
      simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hG : G≤18 := h.source_bounded 2 (by decide) G (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (h.low_binary 2 (by decide)) (by
    intro z hz
    apply h.source_bounded 2 (by decide) z
    rw [h2]
    exact List.mem_append_left _ hz)
  let J := 2+(G+c2)/10+G%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [2,9,10] G (C 2) 1 0 (H 2)
  have h3 : X 3=P3++[J,12,0] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using h.window2)
    change P3++evenTail [G,2,9,10] c2 1 0=X 3++[2] at hh
    rw [third_formula G c2 hG hc2] at hh
    have hh' : (P3++[J,12,0])++[2]=X 3++[2] := by
      simpa only [J,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hQ3eq : Q3=P3++[J] := by
    have hh : Q3++[12,0]=(P3++[J])++[12,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (h.low_binary 3 (by decide)) (by
    intro z hz
    apply h.source_bounded 3 (by decide) z
    rw [h3]
    exact List.mem_append_left _ hz)
  have hcarry3 : (J+c3)/10=1 := by
    rw [hQ3eq,exit_append] at hQ3carry
    exact hQ3carry
  let K := (J+c3)%10+(J+1)%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [J,12,0] (C 3) 2
  have h4 : X 4=P4++[K,5,1] := by
    have hh := hw3.symm.trans (by simpa only [h3] using h.window3)
    change P4++oddTail [J,12,0] c3 2=X 4++[4] at hh
    rw [fourth_formula J c3 hcarry3] at hh
    have hh' : (P4++[K,5,1])++[4]=X 4++[4] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hK : K≤18 := h.source_bounded 4 (by decide) K (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (h.low_binary 4 (by decide)) (by
    intro z hz
    apply h.source_bounded 4 (by decide) z
    rw [h4]
    exact List.mem_append_left _ hz)
  let W := 5+(K+c4)/10+K%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [5,1] K (C 4) 0 4 (H 4)
  have h5 : X 5=P5++[W,6] := by
    have hh := hw4.symm.trans (by simpa only [h4] using h.window4)
    change P5++evenTail [K,5,1] c4 0 4=X 5++[5] at hh
    rw [fifth_formula K c4 hK hc4] at hh
    have hh' : (P5++[W,6])++[5]=X 5++[5] := by
      simpa only [W,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hW : W≤18 := h.source_bounded 5 (by decide) W (by rw [h5]; simp)
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := exit_bound P5 (C 5) (h.low_binary 5 (by decide)) (by
    intro z hz
    apply h.source_bounded 5 (by decide) z
    rw [h5]
    exact List.mem_append_left _ hz)
  let q5 := (W+c5)/10
  let T := (W+c5)%10+W%10
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [W,6] (C 5) 5
  have h6 : X 6=P6++[T,12+q5] := by
    have hh := hw5.symm.trans (by simpa only [h5] using h.window5)
    change P6++oddTail [W,6] c5 5=X 6++[10] at hh
    rw [sixth_formula W c5 hW hc5] at hh
    have hh' : (P6++[T,12+q5])++[10]=X 6++[10] := by
      simpa only [T,q5,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have ht6 := hterminal6 (P6++[T]) (12+q5) (by
    simpa only [List.append_assoc,List.singleton_append] using h6)
  have hq5one : q5=1 := by
    rcases ht6 with ht6|ht6 <;> omega
  have h6' : X 6=P6++[T,13] := by
    simpa only [hq5one,Nat.reduceAdd] using h6
  have hT : T≤18 := h.source_bounded 6 (by decide) T (by rw [h6']; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := exit_bound P6 (C 6) (h.low_binary 6 (by decide)) (by
    intro z hz
    apply h.source_bounded 6 (by decide) z
    rw [h6']
    exact List.mem_append_left _ hz)
  let g := 3+(T+c6)/10+(T+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [13] T (C 6) 1 0 (H 6)
  have h7 : X 7=P7++[g] := by
    have hh := hw6.symm.trans (by simpa only [h6',Nat.zero_add] using h.window6)
    change P7++evenTail [T,13] c6 1 0=X 7++[5] at hh
    rw [seventh_formula T c6 hT hc6] at hh
    have hh' : (P7++[g])++[5]=X 7++[5] := by
      simpa only [g,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hgopts := hterminal7 P7 g h7
  obtain ⟨hs10,hc21,hc51⟩ :=
    EightBulkSeventeenTwelveOpeningArithmetic.opening_selection
      s c0 c1 c2 c3 c4 c5 c6 F G J K W T g
      ⟨hsmin,hs⟩ hc0 hc1 hc2 hc3 hc4 hc5 hc6
      rfl rfl rfl rfl rfl rfl rfl hcarry1 hcarry3 hq5one hgopts
  exact ⟨hs10,P2,P5,G,W,h2,hc21,h5,hc51⟩

private theorem original_cut_zero_edge
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t : Nat) (ht : t<11) :
    Accept (EightBulkCuts.rightFrameAtCut 0 t)
      (EightBulkCuts.wordAt 0 t++R t)
      (EightBulkCuts.wordAt 0 (t+1)++R (t+1)) := by
  have he := h t (by omega)
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt (by omega)
  have ha : Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
    simpa only [hm,existingEightTailWordNext] using he
  simpa only [EightBulkCuts.wordAt_time,EightBulkCuts.right_frame_time,
    EightBulkCuts.cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using ha

/-- The original returned family forces predecessor10 and retains the
actual phase2 and phase5 prefixes, both with exit carry1. -/
theorem returning_full_seventeen_twelve_predecessor_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (s : Nat)
    (hroot : word 0++R 0=P++[s,17,12,1,4]) :
    s=10 ∧ CarryProfile (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) := by
  have hsmin :=
    EightBulkSeventeenTwelvePredecessors.returning_full_seventeen_twelve_predecessor_ge_two
      k R hk h P s hroot
  have hshort : word 0++R 0=(P++[s])++[17,12,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hprofile := EightBulkTwelveOnePrefixProfile.returning_full_twelve_one_prefix_profile
    k R hk h (P++[s]) 17 hshort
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
  have hterminal7 : ∀ P7 g, word 7++R 7=P7++[g] → g=0 ∨ g=2 ∨ g=5 ∨ g=7 := by
    intro P7 g hs
    have hroot7 : EightBulkCuts.wordAt 0 7++R 7=P7++[g] := by
      simpa only [EightBulkCuts.wordAt_time,EightBulkCuts.cutShift,
        Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hs
    have hopts := EightBulkCropPredecessor.first_crop_source_terminal
      0 (R 7) (R 8) (R 9) (R 10) (R 11) P7 g hroot7
      (original_cut_zero_edge k R hk h 7 (by decide))
      (original_cut_zero_edge k R hk h 8 (by decide))
      (original_cut_zero_edge k R hk h 9 (by decide))
      (original_cut_zero_edge k R hk h 10 (by decide))
    rcases hopts with ⟨hg,_⟩|⟨hg,_⟩|⟨hg,_⟩|⟨hg,_⟩
    · exact Or.inl hg
    · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr (Or.inl hg))
    · exact Or.inr (Or.inr (Or.inr hg))
  exact opening_seventeen_profile _ _ _
    (existingClosingOpeningWindows k R hk h) hterminal6 hterminal7 P s hsmin hroot hprofile

theorem returning_cap_seventeen_twelve_predecessor_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (s : Nat) (hroot : R 0=P++[s,17,12,1,4]) :
    s=10 ∧ CarryProfile (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) := by
  apply returning_full_seventeen_twelve_predecessor_ten k R hk h (word 0++P) s
  simp only [hroot,List.append_assoc]

#print axioms returning_full_seventeen_twelve_predecessor_ten
#print axioms returning_cap_seventeen_twelve_predecessor_ten
end NeutralNineCap.EightBulkSeventeenTwelveOpening
