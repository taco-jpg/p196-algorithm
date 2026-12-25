import P196.NeutralNineCap.EightBulkTwelveOnePrefixProfile
import P196.NeutralNineCap.EightBulkEighteenTwelvePredecessors
import P196.NeutralNineCap.EightBulkCropPredecessor
import P196.NeutralNineCap.EightBulkFourThirteenPredecessors

/-! Opening and first-crop restrictions on the original [s,18,12,1,4]
branch. All carries are attached to the actual shared prefixes. -/
namespace NeutralNineCap.EightBulkEighteenTwelveOpening
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem first_extended_formula (s c : Nat) (hs : s≤18) (hc : c≤1) :
    evenTail [s,18,12,1,4] c 1 0=
      [8+(s+c)/10+(s+1)%10,12,4,5,5] := by
  have hq : (s+c)/10≤1 := by omega
  have hd : (18+(s+c)/10)/10=1 := by omega
  have hm : (18+(s+c)/10)%10=8+(s+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem second_extended_formula (L c : Nat)
    (hq : (L+c)/10=1) :
    oddTail [L,12,4,5] c 5=
      [(L+c)%10+(L+1)%10,5,9,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem third_extended_formula (A c : Nat) (hA : A≤18) (hc : c≤1) :
    evenTail [A,5,9,10] c 1 0=
      [5+(A+c)/10+A%10,15,0,2] := by
  have hq : (A+c)/10≤1 := by omega
  have hd : (5+(A+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+(A+c)/10)%10=5+(A+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem fourth_extended_formula (B c : Nat)
    (hq : (B+c)/10=0) :
    oddTail [B,15,0] c 2=
      [(B+c)%10+(B+1)%10,10,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem fifth_extended_formula (K c : Nat) (hK : K≤18) (hc : c≤1) :
    evenTail [K,10,1] c 0 4=
      [(K+c)/10+(K+1)%10,2,5] := by
  have hq : (K+c)/10≤1 := by omega
  have hd : (10+(K+c)/10)/10=1 := by omega
  have hm : (10+(K+c)/10)%10=(K+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem sixth_extended_formula (W c : Nat) (hW : W≤18) (hc : c≤1) :
    oddTail [W,2] c 5=
      [(W+c)%10+W%10,4+(W+c)/10,10] := by
  have hq : (W+c)/10≤1 := by omega
  have hd : (2+(W+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+(W+c)/10)%10=2+(W+c)/10 := Nat.mod_eq_of_lt (by omega)
  have he : (2+(W+c)/10)+2=4+(W+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,he]

macro "existingEighteenTwelveSeventhFormula" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image6))

private theorem crop_fifth_options
    (W c5 T c6 g : Nat) (hc5 : c5≤1) (hc6 : c6≤1)
    (hcarry : (W+c5)/10=0)
    (hT : T=(W+c5)%10+W%10)
    (hg : g=4+(T+c6)/10+T%10)
    (hopts : g=0 ∨ g=2 ∨ g=5 ∨ g=7) :
    W=0 ∨ W=1 ∨ W=5 ∨ W=6 := by
  have hsmall : W+c5<10 := by omega
  have hW : W<10 := by omega
  have hT' : T=2*W+c5 := by
    rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hW] at hT
    omega
  rcases hopts with h0|h2|h5|h7 <;> omega

private theorem zero_middle_impossible
    (B K W c2 c3 c4 : Nat)
    (hc2 : c2≤1) (hc3 : c3≤1) (hc4 : c4≤1)
    (hB : B=5+(0+c2)/10+0%10)
    (hK : K=(B+c3)%10+(B+1)%10)
    (hW : W=(K+c4)/10+(K+1)%10)
    (hWopts : W=0 ∨ W=1 ∨ W=5 ∨ W=6) : False := by
  have hB5 : B=5 := by omega
  have hm : (B+c3)%10=5+c3 := by omega
  have hm' : (B+1)%10=6 := by omega
  have hK' : K=11+c3 := by omega
  have hd : (K+c4)/10=1 := by omega
  have hmK : (K+1)%10=2+c3 := by omega
  have hW' : W=3+c3 := by omega
  rcases hWopts with h0|h1|h5|h6 <;> omega

private theorem opening_selection
    (s c0 c1 c2 c3 c4 L A B K W : Nat)
    (hsopts : s≤5 ∨ s=9)
    (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1) (hc4 : c4≤1)
    (hL : L=8+(s+c0)/10+(s+1)%10)
    (hcarry1 : (L+c1)/10=1)
    (hA : A=(L+c1)%10+(L+1)%10)
    (hB : B=5+(A+c2)/10+A%10)
    (hcarry3 : (B+c3)/10=0)
    (hK : K=(B+c3)%10+(B+1)%10)
    (hW : W=(K+c4)/10+(K+1)%10)
    (hWopts : W=0 ∨ W=1 ∨ W=5 ∨ W=6) :
    s=1 ∨ s=2 ∨ s=5 := by
  have hBsmall : B+c3<10 := by omega
  have hz : A≠0 := by
    intro hA0
    exact zero_middle_impossible B K W c2 c3 c4 hc2 hc3 hc4
      (by simpa only [hA0] using hB) hK hW hWopts
  rcases hsopts with hs|hs
  · have hq0 : (s+c0)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm0 : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
    have hLs : L=s+9 := by omega
    have hs0 : s≠0 := by
      intro he
      have hL9 : L=9 := by omega
      have hc11 : c1=1 := by omega
      have hA0 : A=0 := by omega
      exact hz hA0
    have hs3 : s≠3 := by
      intro he
      have hL12 : L=12 := by omega
      have hm1 : (L+c1)%10=2+c1 := by omega
      have hm2 : (L+1)%10=3 := by omega
      have hA' : A=5+c1 := by omega
      have hd : (A+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : A%10=A := Nat.mod_eq_of_lt (by omega)
      omega
    have hs4 : s≠4 := by
      intro he
      have hL13 : L=13 := by omega
      have hm1 : (L+c1)%10=3+c1 := by omega
      have hm2 : (L+1)%10=4 := by omega
      have hA' : A=7+c1 := by omega
      have hd : (A+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : A%10=A := Nat.mod_eq_of_lt (by omega)
      omega
    omega
  · have hq0 : (s+c0)/10=c0 := by omega
    have hm0 : (s+1)%10=0 := by omega
    have hL' : L=8+c0 := by omega
    have hc01 : c0=1 := by omega
    have hc11 : c1=1 := by omega
    have hL9 : L=9 := by omega
    have hA0 : A=0 := by omega
    exact False.elim (hz hA0)

/-- This opening argument keeps the closing alternatives explicit. -/
private theorem opening_predecessor_one_two_or_five
    (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J)
    (hterminal6 : ∀ P6 t, X 6=P6++[t] → t=4 ∨ t=13)
    (hcrop : ∀ P7 g, X 7=P7++[g] → g=0 ∨ g=2 ∨ g=5 ∨ g=7)
    (P : List Nat) (s : Nat) (hsopts : s≤5 ∨ s=9)
    (hroot : X 0=P++[s,18,12,1,4])
    (hprofile : EightBulkTwelveOnePrefixProfile.PrefixProfile X C 18) :
    s=1 ∨ s=2 ∨ s=5 := by
  obtain ⟨Q1,Q3,hQ1,hQ1carry,hQ3,hQ3carry⟩ :
      ∃ Q1 Q3, X 1=Q1++[12,4,5] ∧ exitCarry Q1 (C 1)=1 ∧
        X 3=Q3++[15,0] ∧ exitCarry Q3 (C 3)=0 := by
    unfold EightBulkTwelveOnePrefixProfile.PrefixProfile at hprofile
    rcases hprofile with ⟨hf,_⟩|⟨hf,_⟩|⟨_,hp⟩
    · omega
    · omega
    · exact hp
  have hs : s≤18 := h.source_bounded 0 (by decide) s (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (h.low_binary 0 (by decide)) (by
    intro z hz
    apply h.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left _ hz)
  let L := 8+(s+c0)/10+(s+1)%10
  obtain ⟨P1,hw0⟩ := even_window_split P [18,12,1,4] s (C 0) 1 0 (J 0)
  have h1 : X 1=P1++[L,12,4,5] := by
    have hh := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using h.window0)
    change P1++evenTail [s,18,12,1,4] c0 1 0=X 1++[5] at hh
    rw [first_extended_formula s c0 hs hc0] at hh
    have hh' : (P1++[L,12,4,5])++[5]=X 1++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hQ1eq : Q1=P1++[L] := by
    have hh : Q1++[12,4,5]=(P1++[L])++[12,4,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (h.low_binary 1 (by decide)) (by
    intro z hz
    apply h.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left _ hz)
  have hcarry1 : (L+c1)/10=1 := by
    rw [hQ1eq,exit_append] at hQ1carry
    exact hQ1carry
  let A := (L+c1)%10+(L+1)%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [L,12,4,5] (C 1) 5
  have h2 : X 2=P2++[A,5,9,10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using h.window1)
    change P2++oddTail [L,12,4,5] c1 5=X 2++[10] at hh
    rw [second_extended_formula L c1 hcarry1] at hh
    have hh' : (P2++[A,5,9,10])++[10]=X 2++[10] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hA : A≤18 := h.source_bounded 2 (by decide) A (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (h.low_binary 2 (by decide)) (by
    intro z hz
    apply h.source_bounded 2 (by decide) z
    rw [h2]
    exact List.mem_append_left _ hz)
  let B := 5+(A+c2)/10+A%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [5,9,10] A (C 2) 1 0 (J 2)
  have h3 : X 3=P3++[B,15,0] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using h.window2)
    change P3++evenTail [A,5,9,10] c2 1 0=X 3++[2] at hh
    rw [third_extended_formula A c2 hA hc2] at hh
    have hh' : (P3++[B,15,0])++[2]=X 3++[2] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hQ3eq : Q3=P3++[B] := by
    have hh : Q3++[15,0]=(P3++[B])++[15,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (h.low_binary 3 (by decide)) (by
    intro z hz
    apply h.source_bounded 3 (by decide) z
    rw [h3]
    exact List.mem_append_left _ hz)
  have hcarry3 : (B+c3)/10=0 := by
    rw [hQ3eq,exit_append] at hQ3carry
    exact hQ3carry
  let K := (B+c3)%10+(B+1)%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [B,15,0] (C 3) 2
  have h4 : X 4=P4++[K,10,1] := by
    have hh := hw3.symm.trans (by simpa only [h3] using h.window3)
    change P4++oddTail [B,15,0] c3 2=X 4++[4] at hh
    rw [fourth_extended_formula B c3 hcarry3] at hh
    have hh' : (P4++[K,10,1])++[4]=X 4++[4] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hK : K≤18 := h.source_bounded 4 (by decide) K (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (h.low_binary 4 (by decide)) (by
    intro z hz
    apply h.source_bounded 4 (by decide) z
    rw [h4]
    exact List.mem_append_left _ hz)
  let W := (K+c4)/10+(K+1)%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [10,1] K (C 4) 0 4 (J 4)
  have h5 : X 5=P5++[W,2] := by
    have hh := hw4.symm.trans (by simpa only [h4] using h.window4)
    change P5++evenTail [K,10,1] c4 0 4=X 5++[5] at hh
    rw [fifth_extended_formula K c4 hK hc4] at hh
    have hh' : (P5++[W,2])++[5]=X 5++[5] := by
      simpa only [W,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hW : W≤18 := h.source_bounded 5 (by decide) W (by rw [h5]; simp)
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := exit_bound P5 (C 5) (h.low_binary 5 (by decide)) (by
    intro z hz
    apply h.source_bounded 5 (by decide) z
    rw [h5]
    exact List.mem_append_left _ hz)
  let T := (W+c5)%10+W%10
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [W,2] (C 5) 5
  have h6raw : X 6=P6++[T,4+(W+c5)/10] := by
    have hh := hw5.symm.trans (by simpa only [h5] using h.window5)
    change P6++oddTail [W,2] c5 5=X 6++[10] at hh
    rw [sixth_extended_formula W c5 hW hc5] at hh
    have hh' : (P6++[T,4+(W+c5)/10])++[10]=X 6++[10] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hterminal := hterminal6 (P6++[T]) (4+(W+c5)/10) (by
    simpa only [List.append_assoc,List.singleton_append] using h6raw)
  have hcarry5 : (W+c5)/10=0 := by
    have hq : (W+c5)/10≤1 := by omega
    rcases hterminal with h4|h13 <;> omega
  have h6row : X 6=P6++[T,4] := by
    simpa only [hcarry5,Nat.add_zero] using h6raw
  have hT : T≤18 := h.source_bounded 6 (by decide) T (by rw [h6row]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := exit_bound P6 (C 6) (h.low_binary 6 (by decide)) (by
    intro z hz
    apply h.source_bounded 6 (by decide) z
    rw [h6row]
    exact List.mem_append_left _ hz)
  let g := 4+(T+c6)/10+T%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [4] T (C 6) 1 0 (J 6)
  have h7row : X 7=P7++[g] := by
    have hh := hw6.symm.trans (by simpa only [h6row,Nat.zero_add] using h.window6)
    change P7++evenTail [T,4] c6 1 0=X 7++[5] at hh
    rw [existingEighteenTwelveSeventhFormula T c6 hT hc6] at hh
    have hh' : (P7++[g])++[5]=X 7++[5] := by
      simpa only [g,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWopts := crop_fifth_options W c5 T c6 g hc5 hc6 hcarry5 rfl rfl
    (hcrop P7 g h7row)
  exact opening_selection s c0 c1 c2 c3 c4 L A B K W hsopts
    hc0 hc1 hc2 hc3 hc4 rfl hcarry1 rfl rfl hcarry3 rfl rfl hWopts

theorem returning_full_eighteen_twelve_predecessor_one_two_or_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (s : Nat)
    (hroot : word 0++R 0=P++[s,18,12,1,4]) : s=1 ∨ s=2 ∨ s=5 := by
  have hsopts :=
    EightBulkEighteenTwelvePredecessors.returning_full_eighteen_twelve_predecessor_options
      k R hk h P s hroot
  have hshort : word 0++R 0=(P++[s])++[18,12,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hprofile := EightBulkTwelveOnePrefixProfile.returning_full_twelve_one_prefix_profile
    k R hk h (P++[s]) 18 hshort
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
  have hcrop : ∀ P7 g, word 7++R 7=P7++[g] → g=0 ∨ g=2 ∨ g=5 ∨ g=7 := by
    intro P7 g hrow
    have e7 := existingCorridorActualEdge k R hk h 7 (by decide)
    have e8 := existingCorridorActualEdge k R hk h 8 (by decide)
    have e9 := existingCorridorActualEdge k R hk h 9 (by decide)
    have e10 := existingCorridorActualEdge k R hk h 10 (by decide)
    have hh := EightBulkCropPredecessor.first_crop_source_terminal 0
      (R 7) (R 8) (R 9) (R 10) (R 11) P7 g hrow e7 e8 e9 e10
    rcases hh with h0|h2|h5|h7 <;> omega
  exact opening_predecessor_one_two_or_five _ _ _
    (existingClosingOpeningWindows k R hk h) hterminal6 hcrop P s hsopts hroot hprofile

theorem returning_cap_eighteen_twelve_predecessor_one_two_or_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (s : Nat) (hroot : R 0=P++[s,18,12,1,4]) :
    s=1 ∨ s=2 ∨ s=5 := by
  apply returning_full_eighteen_twelve_predecessor_one_two_or_five k R hk h (word 0++P) s
  simp only [hroot,List.append_assoc]

#print axioms returning_full_eighteen_twelve_predecessor_one_two_or_five
#print axioms returning_cap_eighteen_twelve_predecessor_one_two_or_five
end NeutralNineCap.EightBulkEighteenTwelveOpening
