import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The SAME C=4,9,D phase14 source fixes the phase19 residual
head4 through the complete phase14/16/18 maps. The second
phase16 low inlet is0. Source/image carries remain separate.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537CFourNinePhaseNineteen

def B537CFourNineEarlyData (D B E : List Nat) : Prop :=
  ∃ V W : List Nat, ∃ u v : Nat,
    B=0::u::V ∧ E=6::(2*u+v+1)::W ∧
    u=exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 0).reverse 0 ∧ u≤1 ∧
    v=exitCarry V.reverse 1 ∧ v≤1 ∧ bounded V ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) ∧
    bounded W ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 0 0)
      1 0 ((9+u)%10) 8=V++[16] ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned V 0 1)
      0 1
      (2*u+v+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 1) 4=W

/-- The exact existing two-map prefix proof, exposed with both complete cuts. -/
theorem b537_c_four_nine_phase14_16_complete_cut
    (D B E : List Nat)
    (hD : bounded D) (hB : bounded B) (hE : bounded E)
    (hImage14 : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0))
    (hImage16 : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hDReverse : exitCarry D.reverse 0=1)
    (h14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0)
      0 0 0 8=B++[16])
    (h16 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
      0 1
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1)
      4=E) :
    B537CFourNineEarlyData D B E := by
  let G := N152CarrySeparation.NeutralRunInverse.aligned D 0 0
  have hAlign14 :
      N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0=10::9::G := by
    simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hDReverse,G,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hG : bounded G := fun z hz => hImage14 z
    (by rw [hAlign14]; exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 9 hz))
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hExpanded14 :
      0::u::paddedScan G 1 0 ((9+u)%10) 8=B++[16] := by
    have hh := h14
    rw [hAlign14] at hh
    have hBits : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by
      change u=0 ∨ u=1
      omega
    rcases hBits with hPort|hPort <;>
      simpa only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        u,hPort,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero] using hh
  have hBSize : 2≤B.length := by
    have hh := congrArg List.length h14
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [List.length_cons,List.length_append,List.length_nil] at hh
    omega
  obtain ⟨V,hBWord,h14Tail⟩ :
      ∃ V : List Nat, B=0::u::V ∧
        paddedScan G 1 0 ((9+u)%10) 8=V++[16] := by
    cases B with
    | nil =>
        simp only [List.length_nil] at hBSize
        omega
    | cons b B0 =>
        cases B0 with
        | nil =>
            simp only [List.length_cons,List.length_nil] at hBSize
            omega
        | cons c V =>
            have hh : 0::u::paddedScan G 1 0 ((9+u)%10) 8=
                b::c::(V++[16]) := by
              simpa only [List.cons_append] using hExpanded14
            have hb : 0=b := (List.cons.inj hh).1
            have hc : u=c := (List.cons.inj (List.cons.inj hh).2).1
            subst b
            subst c
            exact ⟨V,rfl,(List.cons.inj (List.cons.inj hh).2).2⟩
  have hV : bounded V := fun z hz => hB z
    (by rw [hBWord]; exact List.mem_cons_of_mem 0 (List.mem_cons_of_mem u hz))
  let v := exitCarry V.reverse 1
  have hv : v≤1 := exit_bound V.reverse 1 (by decide)
    (fun z hz => hV z (List.mem_reverse.mp hz))
  have hBFollowing : exitCarry (u::V).reverse 1=0 := by
    have hh : (u+v)/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,v] using hh
  let g := u%10+(u+v)%10
  let I := N152CarrySeparation.NeutralRunInverse.aligned V 0 1
  have huDiv : u/10=0 := by omega
  have hInner :
      N152CarrySeparation.NeutralRunInverse.aligned (u::V) 0 1=g::I := by
    simp only [aligned_cons,Nat.add_zero,huDiv,g,I,v]
  have hOuter : N152CarrySeparation.NeutralRunInverse.aligned B 1 1=
      1::N152CarrySeparation.NeutralRunInverse.aligned (u::V) 0 1 := by
    simpa only [hBWord,hBFollowing,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using aligned_cons 0 (u::V) 1 1
  have hAlign16 : N152CarrySeparation.NeutralRunInverse.aligned B 1 1=1::g::I :=
    hOuter.trans (congrArg (List.cons 1) hInner)
  have hI : bounded I := fun z hz => hImage16 z
    (by rw [hAlign16]; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem g hz))
  let q := exitCarry I.reverse 1
  have hq : q≤1 := exit_bound I.reverse 1 (by decide)
    (fun z hz => hI z (List.mem_reverse.mp hz))
  have hg : g=2*u+v := by dsimp only [g]; omega
  have hgUpper : g≤3 := by omega
  have hImageReverse16 : exitCarry (1::g::I).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (1+(g+q)/10)/10=0
    omega
  have hgMod : g%10=g := by omega
  have hgDiv : g/10=0 := by omega
  have hgqMod : (g+q)%10=g+q := by omega
  have hgqDiv : (g+q)/10=0 := by omega
  have hExpanded16 : 6::(g+1)::paddedScan I 0 1 (g+q) 4=E := by
    have hh := h16
    rw [hAlign16,hImageReverse16] at hh
    simpa only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      q,hgqDiv,hgMod,hgDiv,hgqMod,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hh
  let W := paddedScan I 0 1 (g+q) 4
  have hEWord : E=6::(g+1)::W := hExpanded16.symm
  have hW : bounded W := fun z hz => hE z
    (by rw [hEWord]; exact List.mem_cons_of_mem 6 (List.mem_cons_of_mem (g+1) hz))
  refine ⟨V,W,u,v,hBWord,?_,rfl,hu,rfl,hv,hV,hI,hW,h14Tail,?_⟩
  · simpa only [hg] using hEWord
  · change paddedScan I 0 1 (2*u+v+q) 4=W
    simpa only [hg] using (rfl : paddedScan I 0 1 (g+q) 4=W)

theorem b537_c_four_nine_phase19_head_four
    (D B E R : List Nat)
    (hD : bounded D) (hB : bounded B) (hE : bounded E) (hR : bounded R)
    (hImage14 : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0))
    (hImage16 : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hImage18 : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 0 1))
    (hDReverse : exitCarry D.reverse 0=1)
    (h14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0)
      0 0 0 8=B++[16])
    (h16 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
      0 1
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1)
      4=E)
    (h18 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 0 1)
      1 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 0 1).reverse 0)
      2=R++[4]) :
    R.headD 0=4 := by
  obtain ⟨V,W,u,v,hBWord,hEWord,huDef,hu,hvDef,hv,hV,hI,hW,h14Tail,h16Tail⟩ :=
    b537_c_four_nine_phase14_16_complete_cut D B E hD hB hE
      hImage14 hImage16 hDReverse h14 h16
  let g := 2*u+v
  have hgUpper : g≤3 := by dsimp only [g]; omega
  have hWBit : exitCarry W.reverse 1≤1 := exit_bound W.reverse 1 (by decide)
    (fun z hz => hW z (List.mem_reverse.mp hz))
  let F := (g+1)::W
  have hFReverse : exitCarry F.reverse 1=0 := by
    have hh : ((g+1)+exitCarry W.reverse 1)/10=0 := by omega
    simpa only [F,List.reverse_cons,exit_append,exitCarry] using hh
  let J := N152CarrySeparation.NeutralRunInverse.aligned F 0 1
  have hE6 : E=6::F := hEWord
  have hAlign18 : N152CarrySeparation.NeutralRunInverse.aligned E 0 1=12::J := by
    simp only [hE6,aligned_cons,hFReverse,J,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hJ : bounded J := fun z hz => hImage18 z
    (by rw [hAlign18]; exact List.mem_cons_of_mem 12 hz)
  let j := exitCarry J.reverse 0
  have hj : j≤1 := exit_bound J.reverse 0 (by decide)
    (fun z hz => hJ z (List.mem_reverse.mp hz))
  have hRNe : R≠[] := by
    intro hn
    have hh := congrArg List.length h18
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hEWord,hn,List.length_cons,List.length_append,List.length_nil] at hh
    omega
  obtain ⟨r,S,hRWord⟩ : ∃ r S, R=r::S := by
    cases R with
    | nil => exact False.elim (hRNe rfl)
    | cons r S => exact ⟨r,S,rfl⟩
  have hCell : (12+1)%10+(12+j)/10=r := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h18
    rw [hAlign18,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,j] using hh
  have hr : r=4 := by omega
  simpa only [hRWord,List.headD_cons] using hr

#print axioms b537_c_four_nine_phase14_16_complete_cut
#print axioms b537_c_four_nine_phase19_head_four
end B537CFourNinePhaseNineteen
end UniformCapLeftTailDynamics
