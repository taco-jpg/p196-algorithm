import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtyEightElevenEightObstruction
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoTenEighteenNineUpper
import Lean.PrivateName

/-! The complete K10/output8 equations exclude phase35 source9.
The same phase34 source is pulled back to9,14, contradicting the
complete phase32 terminal16 bound. All original pads and inlets remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFiveOnePullback PhaseThirtyThreeTwelvePreimage
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtyFourThirtyEightElevenEightObstruction
open PhaseThirtyTwoTenEighteenNineUpper
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "nine_eight_aligned_linear" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveTerminalSources.aligned_terminal_linear))
macro "nine_eight_normal_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.normal_cell_state))

namespace PhaseThirtyTwoThirtyEightNineEightObstruction

theorem phase34_nine_phase36_phase38_eight_source
    (X B H D R V : List Nat)
    (hX : bounded X) (hB : bounded B) (hH : bounded H)
    (hD : bounded D) (hR : bounded R) (hBne : B≠[]) (hDne : D≠[])
    (hBr : exitCarry B.reverse 1=1)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (hDr : exitCarry D.reverse 0=0)
    (hRword : R=N152CarrySeparation.NeutralRunInverse.aligned D 0 0)
    (h34 : phase34AfterCell 18 X=(9::B)++[10])
    (h36 : D++[4]=phase36Scan H 0 (exitCarry H.reverse 0%10))
    (h38 : phase38Scan R 0 ((6+exitCarry R.reverse 0)%10)=8::V) :
    ∃ C, B=10::C ∧ bounded C ∧ exitCarry C.reverse 1=0 := by
  cases B with
  | nil => exact False.elim (hBne rfl)
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem b hx)
    have hrC : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hb10 : b≤10 := by
      have hu := (phase34_eighteen_normal_following_upper X C 9 b hX
        (by decide) (by decide) h34).2
      simpa only [Nat.reduceAdd] using hu
    have hSource : (b+exitCarry C.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hBr
    let v := (b+1)%10+(b+exitCarry C.reverse 1)%10
    let Y := N152CarrySeparation.NeutralRunInverse.aligned C ((b+1)/10) 1
    have hHshape : H=v::Y := by
      simpa only [aligned_cons,v,Y] using hHword
    have hLinear := nine_eight_aligned_linear b (exitCarry C.reverse 1)
      hb hrC hSource
    have hv2 : v≤2 := by
      rcases hLinear with h9 | hHigh
      · have hz : v=0 := by simpa only [v,Nat.add_comm] using h9.2.2
        omega
      · have he : v=2*b+exitCarry C.reverse 1-19 := by
          simpa only [v,Nat.add_comm] using hHigh.2
        have hbLow := hHigh.1
        omega
    have hY : bounded Y := fun x hx => hH x
      (by rw [hHshape]; exact List.mem_cons_of_mem v hx)
    have hrY : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
    have hHrev : exitCarry H.reverse 0=0 := by
      have hz : (v+exitCarry Y.reverse 0)/10=0 :=
        Nat.div_eq_of_lt (by omega)
      simpa only [hHshape,List.reverse_cons,exit_append,exitCarry] using hz
    have h36zero : D++[4]=phase36Scan H 0 0 := by
      simpa only [hHrev,Nat.reduceMod] using h36
    have hvm : v%10=v := Nat.mod_eq_of_lt (by omega)
    cases D with
    | nil => exact False.elim (hDne rfl)
    | cons d A =>
      have hdv : d=v := by
        simpa only [List.cons_append,hHshape,phase36_scan_cons,
          List.headD_cons,Nat.add_zero,hvm] using
          congrArg (fun W : List Nat => W.headD 0) h36zero
      have hA : bounded A := fun x hx => hD x (List.mem_cons_of_mem d hx)
      have hrA : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
      let w := d%10+(d+exitCarry A.reverse 0)%10
      let Z := N152CarrySeparation.NeutralRunInverse.aligned A (d/10) 0
      have hRshape : R=w::Z := by
        simpa only [aligned_cons,Nat.add_zero,w,Z] using hRword
      have hdm : d%10=d := Nat.mod_eq_of_lt (by omega)
      have hdrm : (d+exitCarry A.reverse 0)%10=d+exitCarry A.reverse 0 :=
        Nat.mod_eq_of_lt (by omega)
      have hw : w=2*d+exitCarry A.reverse 0 := by
        simp only [w,hdm,hdrm]
        omega
      have hw5 : w≤5 := by omega
      have hZ : bounded Z := fun x hx => hR x
        (by rw [hRshape]; exact List.mem_cons_of_mem w hx)
      have hrZ : exitCarry Z.reverse 0≤1 := exit_bound Z.reverse 0 (by decide)
        (fun x hx => hZ x (List.mem_reverse.mp hx))
      have hRrev : exitCarry R.reverse 0=0 := by
        have hz : (w+exitCarry Z.reverse 0)/10=0 :=
          Nat.div_eq_of_lt (by omega)
        simpa only [hRshape,List.reverse_cons,exit_append,exitCarry] using hz
      have h38low : phase38Scan R 0 6=8::V := by
        simpa only [hRrev,Nat.reduceAdd,Nat.reduceMod] using h38
      have hwm : w%10=w := Nat.mod_eq_of_lt (by omega)
      have hcell : w+6=8 := by
        simpa only [hRshape,phase38_scan_cons,List.headD_cons,
          Nat.add_zero,hwm] using
          congrArg (fun W : List Nat => W.headD 0) h38low
      have hv1 : v=1 := by omega
      rcases hLinear with h9 | hHigh
      · have hz : v=0 := by simpa only [v,Nat.add_comm] using h9.2.2
        omega
      · have he : v=2*b+exitCarry C.reverse 1-19 := by
          simpa only [v,Nat.add_comm] using hHigh.2
        have hbLow := hHigh.1
        have hbEq : b=10 := by omega
        have hr0 : exitCarry C.reverse 1=0 := by omega
        exact ⟨C,by simpa only [hbEq],hC,hr0⟩

theorem phase34_nine_ten_aligned_sources
    (S X C : List Nat) (hS : bounded S) (hX : bounded X)
    (hSr : exitCarry S.reverse 1=1)
    (hXword : X=N152CarrySeparation.NeutralRunInverse.aligned S 1 1)
    (h34 : phase34AfterCell 18 X=(9::10::C)++[10]) :
    ∃ Z, S=9::14::Z ∧ bounded Z ∧ exitCarry Z.reverse 1=0 := by
  cases X with
  | nil =>
    have hbad : ([] : List Nat)=(10::C)++[10] := by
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
    have hpad : (18+(x+exitCarry Y.reverse 1)/10)%10=
        8+(x+exitCarry Y.reverse 1)/10 := by omega
    have hScan : phase34AfterCell 18 (x::Y)=
        paddedScan (x::Y) 1 1 (8+(x+exitCarry Y.reverse 1)/10) 4 := by
      simp only [phase34AfterCell,paddedScan,Nat.reduceDiv,
        List.reverse_cons,exit_append,exitCarry,hpad]
    have hFull : paddedScan (x::Y) 1 1
        (8+(x+exitCarry Y.reverse 1)/10) 4=9::((10::C)++[10]) := by
      simpa only [List.cons_append] using hScan.symm.trans h34
    have hCells := List.cons.inj
      ((padded_scan_cons x Y 1 1
        (8+(x+exitCarry Y.reverse 1)/10) 4).symm.trans hFull)
    have hNext := nine_eight_normal_cell x 1 (exitCarry Y.reverse 1)
      (8+(x+exitCarry Y.reverse 1)/10) 9 9 hx (by decide) hr
      (by omega) hCells.1 (by decide) (by decide)
    simp only [Nat.sub_self,Nat.zero_add] at hNext
    cases Y with
    | nil =>
      have hLast := congrArg (fun W : List Nat => W.headD 0) hCells.2
      simp only [paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.cons_append,List.headD_cons] at hLast
      simp only [List.reverse_nil,exitCarry] at hNext
      omega
    | cons y Y =>
      have hy : y≤18 := hY y List.mem_cons_self
      have hFirst : (y+(x+1)/10)%10+
          (x+exitCarry (y::Y).reverse 1)%10=10 := by
        simpa only [padded_scan_cons,List.cons_append,List.headD_cons] using
          congrArg (fun W : List Nat => W.headD 0) hCells.2
      have hDigit : (y+(x+1)/10)%10<10 := Nat.mod_lt _ (by decide)
      have hInlet : (x+1)/10=0 := by omega
      have hPort : exitCarry (y::Y).reverse 1=1 := by omega
      have hRemainder : (x+exitCarry (y::Y).reverse 1)%10=1 := by omega
      have hx8 : x≤8 := by omega
      have hzero : (x+exitCarry (y::Y).reverse 1)/10=0 :=
        Nat.div_eq_of_lt (by omega)
      have hmod : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
      have hx0 : x=0 := by
        have hh := hCells.1
        rw [hzero,hmod] at hh
        omega
      have hy9 : y=9 := by
        rw [hInlet,hRemainder] at hFirst
        simp only [Nat.add_zero] at hFirst
        omega
      have hXS : N152CarrySeparation.NeutralRunInverse.aligned S 1 1=
          0::9::Y := by
        simpa only [hx0,hy9] using hXword.symm
      cases S with
      | nil =>
        have hbad : ([] : List Nat)=0::9::Y := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
            List.reverse_nil,List.zipWith_nil_left] using hXS
        cases hbad
      | cons s T =>
        have hs : s≤18 := hS s List.mem_cons_self
        have hT : bounded T := fun z hz => hS z (List.mem_cons_of_mem s hz)
        have hrT : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
          (fun z hz => hT z (List.mem_reverse.mp hz))
        have hSource : (s+exitCarry T.reverse 1)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hSr
        have hAlignedHead : (s+1)%10+(s+exitCarry T.reverse 1)%10=0 := by
          simpa only [aligned_cons,List.headD_cons] using
            congrArg (fun W : List Nat => W.headD 0) hXS
        have hLinear := nine_eight_aligned_linear s (exitCarry T.reverse 1)
          hs hrT hSource
        have hsRow : s=9 ∧ exitCarry T.reverse 1=1 := by
          rcases hLinear with h9 | hHigh
          · exact ⟨h9.1,h9.2.1⟩
          · have hSum : (s+exitCarry T.reverse 1)%10+(s+1)%10=0 := by
              simpa only [Nat.add_comm] using hAlignedHead
            have hsLow := hHigh.1
            have he := hHigh.2
            omega
        have hTail : N152CarrySeparation.NeutralRunInverse.aligned T 1 1=
            9::Y := by
          simpa only [aligned_cons,List.tail_cons,hsRow.1,
            Nat.reduceAdd,Nat.reduceDiv] using congrArg List.tail hXS
        cases T with
        | nil =>
          have hbad : ([] : List Nat)=9::Y := by
            simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
              List.reverse_nil,List.zipWith_nil_left] using hTail
          cases hbad
        | cons t Z =>
          have ht : t≤18 := hT t List.mem_cons_self
          have hZ : bounded Z := fun z hz => hT z (List.mem_cons_of_mem t hz)
          have hrZ : exitCarry Z.reverse 1≤1 := exit_bound Z.reverse 1 (by decide)
            (fun z hz => hZ z (List.mem_reverse.mp hz))
          have hSourceT : (t+exitCarry Z.reverse 1)/10=1 := by
            simpa only [List.reverse_cons,exit_append,exitCarry] using hsRow.2
          have hAlignedHeadT :
              (t+1)%10+(t+exitCarry Z.reverse 1)%10=9 := by
            simpa only [aligned_cons,List.headD_cons] using
              congrArg (fun W : List Nat => W.headD 0) hTail
          have hLinearT := nine_eight_aligned_linear t (exitCarry Z.reverse 1)
            ht hrZ hSourceT
          rcases hLinearT with h9 | hHigh
          · have hSum : (t+exitCarry Z.reverse 1)%10+(t+1)%10=9 := by
              simpa only [Nat.add_comm] using hAlignedHeadT
            have hz := h9.2.2
            omega
          · have hSum : (t+exitCarry Z.reverse 1)%10+(t+1)%10=9 := by
              simpa only [Nat.add_comm] using hAlignedHeadT
            have htLow := hHigh.1
            have he := hHigh.2
            have ht14 : t=14 := by omega
            have hr0 : exitCarry Z.reverse 1=0 := by omega
            exact ⟨Z,by simp only [hsRow.1,ht14],hZ,hr0⟩

theorem phase32_phase34_phase36_phase38_nine_eight_impossible
    (L S X B H D R V : List Nat) (u i : Nat)
    (hL : bounded L) (hS : bounded S) (hX : bounded X)
    (hB : bounded B) (hH : bounded H) (hD : bounded D) (hR : bounded R)
    (hBne : B≠[]) (hDne : D≠[])
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hSr : exitCarry S.reverse 1=1)
    (hXword : X=N152CarrySeparation.NeutralRunInverse.aligned S 1 1)
    (hBr : exitCarry B.reverse 1=1)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (hDr : exitCarry D.reverse 0=0)
    (hRword : R=N152CarrySeparation.NeutralRunInverse.aligned D 0 0)
    (h32 : phase32AfterSecond L u i=(10::18::S)++[16])
    (h34 : phase34AfterCell 18 X=(9::B)++[10])
    (h36 : D++[4]=phase36Scan H 0 (exitCarry H.reverse 0%10))
    (h38 : phase38Scan R 0 ((6+exitCarry R.reverse 0)%10)=8::V) :
    False := by
  obtain ⟨C,hBword,hC,hCr⟩ := phase34_nine_phase36_phase38_eight_source
    X B H D R V hX hB hH hD hR hBne hDne hBr hHword hDr hRword h34 h36 h38
  have h34full : phase34AfterCell 18 X=(9::10::C)++[10] := by
    simpa only [hBword] using h34
  obtain ⟨Z,hSword,hZ,hZr⟩ :=
    phase34_nine_ten_aligned_sources S X C hS hX hSr hXword h34full
  have h32full : phase32AfterSecond L u i=(10::18::9::14::Z)++[16] := by
    simpa only [hSword] using h32
  have hUpper := (phase32_ten_eighteen_nine_following_upper
    L Z u i 14 hL hui h32full).2
  omega

#print axioms phase34_nine_phase36_phase38_eight_source
#print axioms phase34_nine_ten_aligned_sources
#print axioms phase32_phase34_phase36_phase38_nine_eight_impossible

end PhaseThirtyTwoThirtyEightNineEightObstruction
end UniformCapLeftTailDynamics
