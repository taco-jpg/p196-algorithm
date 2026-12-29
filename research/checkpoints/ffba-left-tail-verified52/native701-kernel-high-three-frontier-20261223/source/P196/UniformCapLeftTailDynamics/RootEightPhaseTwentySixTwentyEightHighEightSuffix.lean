import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Complete residual constraints for the same high-eight phase27 word.
The source and reflected inlets differ from the high-nine cut. The
two branches retain their original phase26/28 maps and actual suffixes.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightHighEightSuffix

abbrev HighEightPhase26Cut (W Y : List Nat) (z : Nat) : Prop :=
  (z=1 ∧ exitCarry W.reverse 0=0 ∧
    Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0
      (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0)) ∨
  (z=5 ∧ exitCarry W.reverse 0=1 ∧
    Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0))

theorem phase28_high_eight_suffix
    (Y R : List Nat) (hY : bounded Y)
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1))
    (h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::8::Y) 1 1)
      0 1 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::8::Y) 1 1).reverse 1) 4=
      (10::6::5::4::5::6::6::12::R)++[10]) :
    exitCarry Y.reverse 1=1 ∧
      R++[10]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) 1 1
        (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 1) 4 := by
  have hrb := exit_bound Y.reverse 1 (by decide)
    (fun a ha => hY a (List.mem_reverse.mp ha))
  have hsb := exit_bound
    (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 1 (by decide)
    (fun a ha => hK a (List.mem_reverse.mp ha))
  have hr : exitCarry Y.reverse 1=0 ∨ exitCarry Y.reverse 1=1 := by omega
  have hs : exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 1=0 ∨
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 1=1 := by omega
  rcases hr with hr0|hr1
  · rcases hs with hs0|hs1
    · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h28
      have hb : (11:Nat)=12 := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
          List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
          List.tail_cons,List.headD_cons,hr0,hs0] using hc
      omega
    · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h28
      have hb : (11:Nat)=12 := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
          List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
          List.tail_cons,List.headD_cons,hr0,hs1] using hc
      omega
  · rcases hs with hs0|hs1
    · refine ⟨hr1,?_⟩
      have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h28
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs0] using ht.symm
    · refine ⟨hr1,?_⟩
      have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h28
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs1] using ht.symm

theorem phase26_high_one_five_suffix
    (W Y : List Nat) (z : Nat) (hz : z=1 ∨ z=5)
    (hW : bounded W)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0))
    (h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (7::12::12::9::7::7::3::z::W) 0 0)
      0 0 0 8=(5::11::10::15::5::11::11::8::Y)++[16]) :
    HighEightPhase26Cut W Y z ∧ Terminal16State Y 2 := by
  have hrb := exit_bound W.reverse 0 (by decide)
    (fun a ha => hW a (List.mem_reverse.mp ha))
  have hsb := exit_bound
    (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  have hr : exitCarry W.reverse 0=0 ∨ exitCarry W.reverse 0=1 := by omega
  have hs : exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0=0 ∨
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0=1 := by omega
  rcases hz with rfl|rfl
  · rcases hr with hr0|hr1
    · rcases hs with hs0|hs1
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 0
            (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
            List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
            List.tail_cons,List.headD_cons,hr0,hs0] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0
            (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        exact ⟨Or.inl ⟨rfl,hr0,hm'⟩,
          ⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,0,
            2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,
            hN,by decide,by omega,hm'⟩⟩
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 0
            (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
            List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
            List.tail_cons,List.headD_cons,hr0,hs1] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0
            (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        exact ⟨Or.inl ⟨rfl,hr0,hm'⟩,
          ⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,0,
            2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,
            hN,by decide,by omega,hm'⟩⟩
    · rcases hs with hs0|hs1
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (9:Nat)=8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
            List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
            List.tail_cons,List.headD_cons,hr1,hs0] using hc
        omega
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (9:Nat)=8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
            List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
            List.tail_cons,List.headD_cons,hr1,hs1] using hc
        omega
  · rcases hr with hr0|hr1
    · rcases hs with hs0|hs1
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (7:Nat)=8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
            List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
            List.tail_cons,List.headD_cons,hr0,hs0] using hc
        omega
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (7:Nat)=8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
            List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
            List.tail_cons,List.headD_cons,hr0,hs1] using hc
        omega
    · rcases hs with hs0|hs1
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 0
            (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
            List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
            List.tail_cons,List.headD_cons,hr1,hs0] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1
            (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        exact ⟨Or.inr ⟨rfl,hr1,hm'⟩,
          ⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,1,
            1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,
            hN,by decide,by omega,hm'⟩⟩
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 0
            (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
            List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
            List.tail_cons,List.headD_cons,hr1,hs1] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1
            (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        exact ⟨Or.inr ⟨rfl,hr1,hm'⟩,
          ⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,1,
            1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,
            hN,by decide,by omega,hm'⟩⟩

private theorem high_one_head_scalar
    (w s g n y : Nat) (hw : w≤18) (hs : s≤1) (hg : g≤18) (hn : n≤1)
    (hlo : 9≤y) (hhi : y≤12) (hr : (w+s)/10=0)
    (himage : g=w%10+(w+s)%10)
    (hhead : y=g%10+(2+(g+n)/10)) :
    w=3 ∨ w=4 ∨ w=8 ∨ w=9 := by
  have hwq : w/10≤1 := by omega
  have hgq : (g+n)/10≤1 := by omega
  omega

private theorem high_five_head_scalar
    (w s g n y : Nat) (hw : w≤18) (hs : s≤1) (hg : g≤18) (hn : n≤1)
    (hlo : 9≤y) (hhi : y≤12) (hr : (w+s)/10=1)
    (himage : g=w%10+(w+s)%10)
    (hhead : y=(g+1)%10+(1+(g+n)/10)) :
    (w=13 ∨ w=14 ∨ w=18) ∧ (y=9 ∨ y=10) := by
  have hwq : w/10≤1 := by omega
  have hgq : (g+n)/10≤1 := by omega
  have hgf : (g+1)/10≤1 := by omega
  omega

abbrev HighEightHeadRows (W Y : List Nat) (z : Nat) : Prop :=
  (z=1 ∧ (W.headD 0=3 ∨ W.headD 0=4 ∨ W.headD 0=8 ∨ W.headD 0=9)) ∨
  (z=5 ∧ (W.headD 0=13 ∨ W.headD 0=14 ∨ W.headD 0=18) ∧
    (Y.headD 0=9 ∨ Y.headD 0=10))

theorem high_eight_source_head_rows
    (W Y : List Nat) (z : Nat)
    (hW : bounded W) (hY : bounded Y)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0))
    (hYr : exitCarry Y.reverse 1=1) (hState : Terminal16State Y 2)
    (hCut : HighEightPhase26Cut W Y z) :
    W≠[] ∧ Y≠[] ∧ 9≤Y.headD 0 ∧ Y.headD 0≤12 ∧ HighEightHeadRows W Y z := by
  have hUpper := (terminal16_head_bounds Y 2 hState).2
  have hYne : Y≠[] := by
    intro hnil
    have hh : (16:Nat)≤12 := by
      simpa only [hnil,List.nil_append,List.headD_cons,Nat.reduceAdd] using hUpper
    omega
  have hWne : W≠[] := by
    intro hnil
    subst W
    rcases hCut with ⟨_,_,hm⟩|⟨_,hr,_⟩
    · have hl := congrArg List.length hm
      have hlen : Y.length+1=1 := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned,phase38Scan,
          List.reverse_nil,digits,exitCarry,List.zipWith_nil_left,
          List.nil_append,List.zipWith_cons_cons,List.length_append,
          List.length_cons,List.length_nil,Nat.reduceAdd] using hl
      have hy0 : Y.length=0 := by omega
      exact hYne (List.length_eq_zero.mp hy0)
    · have hh : (0:Nat)=1 := by
        simpa only [List.reverse_nil,exitCarry] using hr
      omega
  cases Y with
  | nil => exact False.elim (hYne rfl)
  | cons y C =>
    have hC : bounded C := fun a ha => hY a (List.mem_cons_of_mem y ha)
    have hcbit := exit_bound C.reverse 1 (by decide)
      (fun a ha => hC a (List.mem_reverse.mp ha))
    have hyr : (y+exitCarry C.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hYr
    have hylo : 9≤y := by omega
    have hyhi : y≤12 := by
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hUpper
    cases W with
    | nil => exact False.elim (hWne rfl)
    | cons w A =>
      have hw : w≤18 := hW w List.mem_cons_self
      have hA : bounded A := fun a ha => hW a (List.mem_cons_of_mem w ha)
      have hs := exit_bound A.reverse 0 (by decide)
        (fun a ha => hA a (List.mem_reverse.mp ha))
      let G := N152CarrySeparation.NeutralRunInverse.aligned A (w/10) 0
      let g := w%10+(w+exitCarry A.reverse 0)%10
      have hNcons :
          N152CarrySeparation.NeutralRunInverse.aligned (w::A) 0 0=g::G := by
        simpa only [Nat.add_zero] using
          (N152CarrySeparation.NeutralRunInverse.aligned_cons w A 0 0)
      have hg : g≤18 := hN g (by
        rw [hNcons]
        exact List.mem_cons_self)
      have hG : bounded G := by
        intro a ha
        apply hN a
        rw [hNcons]
        exact List.mem_cons_of_mem g ha
      have hn := exit_bound G.reverse 0 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      refine ⟨hWne,hYne,hylo,hyhi,?_⟩
      rcases hCut with ⟨hz,hr,hm⟩|⟨hz,hr,hm⟩
      · have hwr : (w+exitCarry A.reverse 0)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hr
        have hy : y=g%10+(2+(g+exitCarry G.reverse 0)/10) := by
          have hh := congrArg (fun L : List Nat => L.headD 0) hm
          simpa only [List.cons_append,List.headD_cons,hNcons,phase38_scan_cons,
            List.reverse_cons,exit_append,exitCarry,Nat.add_zero] using hh
        have hwrow := high_one_head_scalar w (exitCarry A.reverse 0) g
          (exitCarry G.reverse 0) y hw hs hg hn hylo hyhi hwr rfl hy
        exact Or.inl ⟨hz,hwrow⟩
      · have hwr : (w+exitCarry A.reverse 0)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hr
        have hy : y=(g+1)%10+(1+(g+exitCarry G.reverse 0)/10) := by
          have hh := congrArg (fun L : List Nat => L.headD 0) hm
          simpa only [List.cons_append,List.headD_cons,hNcons,phase38_scan_cons,
            List.reverse_cons,exit_append,exitCarry] using hh
        have hrow := high_five_head_scalar w (exitCarry A.reverse 0) g
          (exitCarry G.reverse 0) y hw hs hg hn hylo hyhi hwr rfl hy
        exact Or.inr ⟨hz,hrow.1,hrow.2⟩

abbrev HighEightCompleteSuffix (W Y R : List Nat) (z : Nat) : Prop :=
  (paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned (7::12::12::9::7::7::3::z::W) 0 0)
    0 0 0 8=(5::11::10::15::5::11::11::8::Y)++[16]) ∧
  (paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::8::Y) 1 1)
    0 1 (7+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::8::Y) 1 1).reverse 1) 4=
    (10::6::5::4::5::6::6::12::R)++[10]) ∧
  exitCarry Y.reverse 1=1 ∧ W≠[] ∧ Y≠[] ∧ 9≤Y.headD 0 ∧ Y.headD 0≤12 ∧
  Terminal16State Y 2 ∧
  (R++[10]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) 1 1
    (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 1) 4) ∧
  HighEightPhase26Cut W Y z ∧ HighEightHeadRows W Y z

theorem phase26_phase28_high_one_five_complete_suffix
    (W Y R : List Nat) (z : Nat) (hz : z=1 ∨ z=5)
    (hW : bounded W) (hY : bounded Y)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0))
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1))
    (h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (7::12::12::9::7::7::3::z::W) 0 0)
      0 0 0 8=(5::11::10::15::5::11::11::8::Y)++[16])
    (h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::8::Y) 1 1)
      0 1 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::8::Y) 1 1).reverse 1) 4=
      (10::6::5::4::5::6::6::12::R)++[10]) :
    HighEightCompleteSuffix W Y R z := by
  obtain ⟨hCut,hState⟩ := phase26_high_one_five_suffix W Y z hz hW hN h26
  obtain ⟨hYr,hRmap⟩ := phase28_high_eight_suffix Y R hY hK h28
  obtain ⟨hWne,hYne,hYlo,hYhi,hHeads⟩ :=
    high_eight_source_head_rows W Y z hW hY hN hYr hState hCut
  exact ⟨h26,h28,hYr,hWne,hYne,hYlo,hYhi,hState,hRmap,hCut,hHeads⟩

#print axioms phase28_high_eight_suffix
#print axioms phase26_high_one_five_suffix
#print axioms high_one_head_scalar
#print axioms high_five_head_scalar
#print axioms high_eight_source_head_rows
#print axioms phase26_phase28_high_one_five_complete_suffix
end PhaseTwentySixTwentyEightHighEightSuffix
end UniformCapLeftTailDynamics
