import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoThirtyEightNineEightObstruction

/-! Necessary same-word sources for the remaining K10/output8 source16 arm.
Every terminal-bearing equation and both reflected inlets are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFiveOnePullback PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtyFourThirtyEightElevenEightObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourThirtyEightSixteenEightSources

theorem phase34_sixteen_following_lower
    (X C : List Nat) (b : Nat) (hX : bounded X)
    (h34 : phase34AfterCell 18 X=(16::b::C)++[10]) :
    phase34AfterCell 18 X=(16::b::C)++[10] ∧ 6≤b := by
  refine ⟨h34,?_⟩
  cases X with
  | nil =>
    have hbad : ([] : List Nat)=(b::C)++[10] := by
      simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.cons_append,List.tail_cons] using congrArg List.tail h34
    have hlen := congrArg List.length hbad
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen
    omega
  | cons x Y =>
    have hx : x≤18 := hX x List.mem_cons_self
    have hY : bounded Y := fun y hy => hX y (List.mem_cons_of_mem x hy)
    have hr : exitCarry Y.reverse 1≤1 := exit_bound Y.reverse 1 (by decide)
      (fun y hy => hY y (List.mem_reverse.mp hy))
    have hq : (x+exitCarry Y.reverse 1)/10≤1 := by omega
    have hi : (x+1)/10≤1 := by omega
    have hpad : (18+(x+exitCarry Y.reverse 1)/10)%10=
        8+(x+exitCarry Y.reverse 1)/10 := by omega
    have hScan : phase34AfterCell 18 (x::Y)=
        paddedScan (x::Y) 1 1 (8+(x+exitCarry Y.reverse 1)/10) 4 := by
      simp only [phase34AfterCell,paddedScan,Nat.reduceDiv,
        List.reverse_cons,exit_append,exitCarry,hpad]
    have hFull : paddedScan (x::Y) 1 1
        (8+(x+exitCarry Y.reverse 1)/10) 4=16::((b::C)++[10]) := by
      simpa only [List.cons_append] using hScan.symm.trans h34
    have hCells := List.cons.inj
      ((padded_scan_cons x Y 1 1
        (8+(x+exitCarry Y.reverse 1)/10) 4).symm.trans hFull)
    have hNext := nine_eight_normal_cell x 1 (exitCarry Y.reverse 1)
      (8+(x+exitCarry Y.reverse 1)/10) 9 16 hx (by decide) hr
      (by omega) hCells.1 (by decide) (by decide)
    simp only [Nat.reduceSub] at hNext
    cases Y with
    | nil =>
      have hLast := congrArg (fun W : List Nat => W.headD 0) hCells.2
      simp only [paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.cons_append,List.headD_cons] at hLast
      simp only [List.reverse_nil,exitCarry] at hNext
      omega
    | cons y Y =>
      have hFirst : (y+(x+1)/10)%10+
          (x+exitCarry (y::Y).reverse 1)%10=b := by
        simpa only [padded_scan_cons,List.cons_append,List.headD_cons] using
          congrArg (fun W : List Nat => W.headD 0) hCells.2
      omega

theorem phase38_eight_high_source_exact
    (D R V : List Nat) (hD : bounded D) (hR : bounded R)
    (hDr : exitCarry D.reverse 0=1) (hUpper : D.headD 0≤14)
    (hRword : R=N152CarrySeparation.NeutralRunInverse.aligned D 0 0)
    (h38 : phase38Scan R 1 ((15+exitCarry R.reverse 0)%10)=8::V) :
    phase38Scan R 1 ((15+exitCarry R.reverse 0)%10)=8::V ∧
      ∃ A, D=11::A ∧ bounded A ∧ exitCarry A.reverse 0=0 ∧
        R=2::N152CarrySeparation.NeutralRunInverse.aligned A 1 0 := by
  refine ⟨h38,?_⟩
  have hLower := phase38_eight_high_source_lower D R V hD hR hDr hRword h38
  cases D with
  | nil =>
    have hz : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hDr
    exact False.elim ((by decide : (0:Nat)≠1) hz)
  | cons d A =>
    have hd11 : 11≤d := by simpa only [List.headD_cons] using hLower
    have hd14 : d≤14 := by simpa only [List.headD_cons] using hUpper
    have hA : bounded A := fun x hx => hD x (List.mem_cons_of_mem d hx)
    have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    let v := d%10+(d+exitCarry A.reverse 0)%10
    let Y := N152CarrySeparation.NeutralRunInverse.aligned A (d/10) 0
    have hRshape : R=v::Y := by
      simpa only [aligned_cons,Nat.add_zero,v,Y] using hRword
    have hm : d%10=d-10 := by omega
    have hmr : (d+exitCarry A.reverse 0)%10=d+exitCarry A.reverse 0-10 := by
      omega
    have hv : v=2*d+exitCarry A.reverse 0-20 := by
      simp only [v,hm,hmr]
      omega
    have hv9 : v≤9 := by omega
    have hY : bounded Y := fun x hx => hR x
      (by rw [hRshape]; exact List.mem_cons_of_mem v hx)
    have hrY : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
    have hHead : (v+1)%10+(15+(v+exitCarry Y.reverse 0)/10)%10=8 := by
      simpa only [hRshape,phase38_scan_cons,List.headD_cons,
        List.reverse_cons,exit_append,exitCarry] using
          congrArg (fun W : List Nat => W.headD 0) h38
    have hv8 : v≤8 := by
      by_cases hn : v=9
      · have hq9 : (9+exitCarry Y.reverse 0)/10≤1 := by omega
        have hpad : (15+(9+exitCarry Y.reverse 0)/10)%10=
            5+(9+exitCarry Y.reverse 0)/10 := by omega
        rw [hn] at hHead
        simp only [Nat.reduceAdd,Nat.reduceMod,hpad] at hHead
        omega
      · omega
    have hzero : (v+exitCarry Y.reverse 0)/10=0 :=
      Nat.div_eq_of_lt (by omega)
    have hmod : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    rw [hzero,hmod] at hHead
    simp only [Nat.reduceAdd,Nat.reduceMod] at hHead
    have hv2 : v=2 := by omega
    have hd : d=11 := by omega
    have hr0 : exitCarry A.reverse 0=0 := by omega
    refine ⟨A,by simpa only [hd],hA,hr0,?_⟩
    simpa only [hv2,Y,hd,Nat.reduceDiv] using hRshape

theorem phase34_phase36_phase38_sixteen_eight_sources
    (X B H D R V : List Nat)
    (hX : bounded X) (hB : bounded B) (hH : bounded H)
    (hD : bounded D) (hR : bounded R) (hBne : B≠[])
    (hBr : exitCarry B.reverse 1=0)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (hDr : exitCarry D.reverse 0=1) (hDupper : D.headD 0≤14)
    (hRword : R=N152CarrySeparation.NeutralRunInverse.aligned D 0 0)
    (h34 : phase34AfterCell 18 X=(16::B)++[10])
    (h36 : D++[4]=phase36Scan H 1 ((13+exitCarry H.reverse 0)%10))
    (h38 : phase38Scan R 1 ((15+exitCarry R.reverse 0)%10)=8::V) :
    ∃ C A Y Z,
      B=7::C ∧ D=11::A ∧ H=16::Y ∧ R=2::Z ∧
      bounded C ∧ bounded A ∧ bounded Y ∧ bounded Z ∧
      exitCarry C.reverse 1=1 ∧ exitCarry A.reverse 0=0 ∧
      Y=N152CarrySeparation.NeutralRunInverse.aligned C 0 1 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned A 1 0 ∧
      phase34AfterCell 18 X=(16::7::C)++[10] ∧
      A++[4]=phase36Scan Y 1 ((16+exitCarry Y.reverse 0)%10) ∧
      V=phase38Scan Z 0 ((2+exitCarry Z.reverse 0)%10) := by
  obtain ⟨h38keep,A,hDword,hA,hAr,hRshape⟩ :=
    phase38_eight_high_source_exact D R V hD hR hDr hDupper hRword h38
  cases B with
  | nil => exact False.elim (hBne rfl)
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem b hx)
    have hr : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hSource : (b+exitCarry C.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hBr
    have hb9 : b≤9 := by omega
    have hb6 : 6≤b :=
      (phase34_sixteen_following_lower X C b hX h34).2
    let v := (b+1)%10+(b+exitCarry C.reverse 1)%10
    let Y := N152CarrySeparation.NeutralRunInverse.aligned C ((b+1)/10) 1
    have hHshape : H=v::Y := by
      simpa only [aligned_cons,v,Y] using hHword
    have hY : bounded Y := fun x hx => hH x
      (by rw [hHshape]; exact List.mem_cons_of_mem v hx)
    have hrY : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
    have hv18 : v≤18 := by
      have h1 := Nat.mod_lt (b+1) (by decide : 0<10)
      have h2 := Nat.mod_lt (b+exitCarry C.reverse 1) (by decide : 0<10)
      dsimp only [v]
      omega
    have hq : (v+exitCarry Y.reverse 0)/10≤1 := by omega
    have hpad : (13+(v+exitCarry Y.reverse 0)/10)%10=
        3+(v+exitCarry Y.reverse 0)/10 := by omega
    have hHead : (v+1)%10+(13+(v+exitCarry Y.reverse 0)/10)%10=11 := by
      simpa only [hDword,List.cons_append,hHshape,phase36_scan_cons,
        List.headD_cons,List.reverse_cons,exit_append,exitCarry] using
          (congrArg (fun W : List Nat => W.headD 0) h36).symm
    rw [hpad] at hHead
    have hb8 : b≤8 := by
      by_cases hn : b=9
      · have hr0 : exitCarry C.reverse 1=0 := by omega
        have hv9 : v=9 := by
          simp only [v,hn,hr0,Nat.reduceAdd,Nat.reduceMod]
        rw [hv9] at hHead
        simp only [Nat.reduceAdd,Nat.reduceMod] at hHead
        have hq9 : (9+exitCarry Y.reverse 0)/10≤1 := by omega
        omega
      · omega
    have hm : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
    have hmr : (b+exitCarry C.reverse 1)%10=b+exitCarry C.reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hv : v=2*b+1+exitCarry C.reverse 1 := by
      simp only [v,hm,hmr]
      omega
    have hqcases : (v+exitCarry Y.reverse 0)/10=0 ∨
        (v+exitCarry Y.reverse 0)/10=1 := by omega
    have hSelected : b=7 ∧ exitCarry C.reverse 1=1 ∧ v=16 := by
      rcases hqcases with hq0 | hq1
      · have hv7 : v=7 := by omega
        omega
      · have hv16 : v=16 := by omega
        have hb7 : b=7 := by omega
        have hr1 : exitCarry C.reverse 1=1 := by omega
        exact ⟨hb7,hr1,hv16⟩
    rcases hSelected with ⟨hb7,hCr,hv16⟩
    have hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned C 0 1 := by
      simp only [Y,hb7,Nat.reduceAdd,Nat.reduceDiv]
    have hHword16 : H=16::Y := by simpa only [hv16] using hHshape
    let Z := N152CarrySeparation.NeutralRunInverse.aligned A 1 0
    have hRword2 : R=2::Z := hRshape
    have hZ : bounded Z := fun x hx => hR x
      (by rw [hRword2]; exact List.mem_cons_of_mem 2 hx)
    have h34full : phase34AfterCell 18 X=(16::7::C)++[10] := by
      simpa only [hb7] using h34
    have h36full : A++[4]=phase36Scan Y 1 ((16+exitCarry Y.reverse 0)%10) := by
      simpa only [hDword,hHword16,phase36_scan_cons,List.cons_append,
        List.tail_cons,Nat.reduceAdd,Nat.reduceDiv] using congrArg List.tail h36
    have h38full : V=phase38Scan Z 0 ((2+exitCarry Z.reverse 0)%10) := by
      simpa only [hRword2,phase38_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv] using (congrArg List.tail h38).symm
    exact ⟨C,A,Y,Z,by simpa only [hb7],hDword,hHword16,hRword2,
      hC,hA,hY,hZ,hCr,hAr,hYword,rfl,h34full,h36full,h38full⟩

#print axioms phase34_sixteen_following_lower
#print axioms phase38_eight_high_source_exact
#print axioms phase34_phase36_phase38_sixteen_eight_sources

end PhaseThirtyFourThirtyEightSixteenEightSources
end UniformCapLeftTailDynamics
