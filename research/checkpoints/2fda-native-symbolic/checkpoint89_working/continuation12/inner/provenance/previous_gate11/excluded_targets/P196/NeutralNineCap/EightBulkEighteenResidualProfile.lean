import P196.NeutralNineCap.EightBulkTwoEighteenTwelveExclusion

/-! The two remaining original eighteen-tail predecessors share one physical
opening profile. Both phase5 alternatives retain their actual prefix carry0.
All rows and carries are supplied by the original return. -/
namespace NeutralNineCap.EightBulkEighteenResidualProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def ResidualRows (X : Nat → List Nat) (C : Nat → Nat) : Prop :=
  ∃ P3 P4 P5 P6 P7 c, c≤1 ∧
    X 3=P3++[6,15,0] ∧ exitCarry P3 (C 3)=c ∧
    X 4=P4++[13+c,10,1] ∧
    X 5=P5++[5+c,2] ∧ exitCarry P5 (C 5)=0 ∧
    X 6=P6++[10+2*c,4] ∧ X 7=P7++[5+2*c]

private theorem residual_head
    (s c0 c1 c2 c3 c4 L A B K W : Nat)
    (hs : s=1 ∨ s=5)
    (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1)
    (hc3 : c3≤1) (hc4 : c4≤1)
    (hL : L=8+(s+c0)/10+(s+1)%10)
    (hA : A=(L+c1)%10+(L+1)%10)
    (hB : B=5+(A+c2)/10+A%10)
    (hcarry3 : (B+c3)/10=0)
    (hK : K=(B+c3)%10+(B+1)%10)
    (hW : W=(K+c4)/10+(K+1)%10)
    (hWopts : W=0 ∨ W=1 ∨ W=5 ∨ W=6) : B=6 := by
  rcases hs with rfl|rfl
  · have hq0 : (1+c0)/10=0 := by omega
    have hL10 : L=10 := by omega
    have hA' : A=1+c1 := by omega
    have hq2 : (A+c2)/10=0 := by omega
    have hm2 : A%10=A := by omega
    have hB' : B=6+c1 := by omega
    have hm3 : (B+c3)%10=B+c3 := by omega
    have hm31 : (B+1)%10=B+1 := by omega
    have hK' : K=13+2*c1+c3 := by omega
    have hq4 : (K+c4)/10=1 := by omega
    have hm4 : (K+1)%10=4+2*c1+c3 := by omega
    have hW' : W=5+2*c1+c3 := by omega
    have hc10 : c1=0 := by
      rcases hWopts with h0|h1|h5|h6 <;> omega
    omega
  · have hq0 : (5+c0)/10=0 := by omega
    have hL14 : L=14 := by omega
    have hA' : A=9+c1 := by omega
    have hc11 : c1=1 := by
      apply Classical.byContradiction
      intro hn
      have hc10 : c1=0 := by omega
      have hA9 : A=9 := by omega
      have hm2 : A%10=9 := by omega
      have hB14 : 14≤B := by omega
      omega
    have hA10 : A=10 := by omega
    have hq2 : (A+c2)/10=1 := by omega
    have hm2 : A%10=0 := by omega
    omega

private theorem residual_tail
    (B K W T g c3 c4 c5 c6 : Nat)
    (hB : B=6) (hc3 : c3≤1) (hc4 : c4≤1)
    (hc5 : c5≤1) (hc6 : c6≤1)
    (hK : K=(B+c3)%10+(B+1)%10)
    (hW : W=(K+c4)/10+(K+1)%10)
    (hT : T=(W+c5)%10+W%10)
    (hg : g=4+(T+c6)/10+T%10)
    (hgo : g=0 ∨ g=2 ∨ g=5 ∨ g=7) :
    K=13+c3 ∧ W=5+c3 ∧ c5=0 ∧ T=10+2*c3 ∧ g=5+2*c3 := by
  have hm3 : (B+c3)%10=6+c3 := by omega
  have hm31 : (B+1)%10=7 := by omega
  have hK' : K=13+c3 := by omega
  have hq4 : (K+c4)/10=1 := by omega
  have hm4 : (K+1)%10=4+c3 := by omega
  have hW' : W=5+c3 := by omega
  have hm5 : (W+c5)%10=W+c5 := by omega
  have hm50 : W%10=W := by omega
  have hT' : T=10+2*c3+c5 := by omega
  have hq6 : (T+c6)/10=1 := by omega
  have hm6 : T%10=2*c3+c5 := by omega
  have hg' : g=5+2*c3+c5 := by omega
  have hc50 : c5=0 := by
    rcases hgo with h0|h2|h5|h7 <;> omega
  exact ⟨hK',hW',hc50,by omega,by omega⟩

private theorem opening_residual_profile
    (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J)
    (hterminal6 : ∀ P6 t, X 6=P6++[t] → t=4 ∨ t=13)
    (hcrop : ∀ P7 g, X 7=P7++[g] → g=0 ∨ g=2 ∨ g=5 ∨ g=7)
    (P : List Nat) (s : Nat) (hsopts : s=1 ∨ s=5)
    (hroot : X 0=P++[s,18,12,1,4])
    (hprofile : EightBulkTwelveOnePrefixProfile.PrefixProfile X C 18) :
    ResidualRows X C := by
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
    rw [existingTwoEighteenFormula0 s c0 hs hc0] at hh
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
    rw [existingTwoEighteenFormula1 L c1 hcarry1] at hh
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
    rw [existingTwoEighteenFormula2 A c2 hA hc2] at hh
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
    rw [existingTwoEighteenFormula3 B c3 hcarry3] at hh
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
    rw [existingTwoEighteenFormula4 K c4 hK hc4] at hh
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
    rw [existingTwoEighteenFormula5 W c5 hW hc5] at hh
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
  have hWopts := existingTwoEighteenFormula6 W c5 T c6 g hc5 hc6 hcarry5 rfl rfl
    (hcrop P7 g h7row)
  have hB6 := residual_head s c0 c1 c2 c3 c4 L A B K W hsopts
    hc0 hc1 hc2 hc3 hc4 rfl rfl rfl hcarry3 rfl rfl hWopts
  obtain ⟨hK',hW',hc50,hT',hg'⟩ :=
    residual_tail B K W T g c3 c4 c5 c6 hB6 hc3 hc4 hc5 hc6
      rfl rfl rfl rfl (hcrop P7 g h7row)
  refine ⟨P3,P4,P5,P6,P7,c3,hc3,?_,rfl,?_,?_,hc50,?_,?_⟩
  · simpa only [hB6] using h3
  · simpa only [hK'] using h4
  · simpa only [hW'] using h5
  · simpa only [hT'] using h6row
  · simpa only [hg'] using h7row

theorem returning_full_one_or_five_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (s : Nat) (hsopts : s=1 ∨ s=5)
    (hroot : word 0++R 0=P++[s,18,12,1,4]) :
    ResidualRows (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) := by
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
  exact opening_residual_profile _ _ _
    (existingClosingOpeningWindows k R hk h) hterminal6 hcrop P s hsopts hroot hprofile

theorem returning_cap_one_or_five_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (s : Nat) (hsopts : s=1 ∨ s=5)
    (hroot : R 0=P++[s,18,12,1,4]) :
    ResidualRows (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) := by
  apply returning_full_one_or_five_profile k R hk h (word 0++P) s hsopts
  simp only [hroot,List.append_assoc]

/-- The earlier exclusion of predecessor2 leaves the same two actual rows
for every original eighteen-tail return, without choosing a new family. -/
theorem returning_full_eighteen_tail_residual_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[18,12,1,4]) :
    ResidualRows (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) := by
  have hne : P0≠[] := by
    intro hnil
    have hl := congrArg List.length hroot
    have hbulk : (word 0).length=8 := by rfl
    simp only [hnil,List.length_append,hbulk,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P0 with hnil|⟨P,s,hP⟩
  · exact False.elim (hne hnil)
  · rw [List.concat_eq_append] at hP
    have hs0 : word 0++R 0=P++[s,18,12,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have hs := EightBulkEighteenTwelveOpening.returning_full_eighteen_twelve_predecessor_one_two_or_five
      k R hk h P s hs0
    rcases hs with h1|h2|h5
    · exact returning_full_one_or_five_profile k R hk h P s (Or.inl h1) hs0
    · have hh : word 0++R 0=P++[2,18,12,1,4] := by simpa only [h2] using hs0
      exact False.elim (EightBulkTwoEighteenTwelveExclusion.returning_full_not_two_eighteen_twelve
        k R hk h P hh)
    · exact returning_full_one_or_five_profile k R hk h P s (Or.inr h5) hs0

theorem returning_cap_eighteen_tail_residual_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[18,12,1,4]) :
    ResidualRows (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) := by
  apply returning_full_eighteen_tail_residual_profile k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_one_or_five_profile
#print axioms returning_cap_one_or_five_profile
#print axioms returning_full_eighteen_tail_residual_profile
#print axioms returning_cap_eighteen_tail_residual_profile
end NeutralNineCap.EightBulkEighteenResidualProfile
