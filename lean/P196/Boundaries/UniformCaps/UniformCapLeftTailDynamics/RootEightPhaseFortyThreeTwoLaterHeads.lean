import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixLaterHeads

/-! Continue the actual phase43 second2 producer through the SAME U=7::W.
Only the accepted raw phase46/48 lemmas are used. The conditional physical
K6 wrapper is not applied to this branch. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeTwoSources PhaseFortyThreeSixLaterHeads
open PhaseThirtyNineFiveSixSources PhaseFortyThreeSixSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortySixFiftyComplete
open PhaseFortySevenFollowingPorts PhaseFiftyHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoLaterHeads

abbrev TwoLaterRows (r a b z k : Nat) : Prop :=
  (r=0 ∧ a=12 ∧ b=5 ∧ z=7 ∧ k=0) ∨
  (r=0 ∧ a=12 ∧ b=5 ∧ z=7 ∧ k=1) ∨
  (r=1 ∧ a=12 ∧ b=6 ∧ z=8 ∧ k=0)

private theorem seven_later_rows
    (r a b z k : Nat)
    (hrows : SixLaterRows 1 0 r a b z k) (hk : k≤1) :
    TwoLaterRows r a b z k := by
  rcases hrows with hrow|hrow|hrow|hrow|hrow|hrow
  · have hbad : (1:Nat)=0 := hrow.1
    omega
  · have hbad : (1:Nat)=0 := hrow.1
    omega
  · have hbad : (1:Nat)=0 := hrow.1
    omega
  · have hbad : (1:Nat)=0 := hrow.1
    omega
  · obtain ⟨_,_,hr,ha,hb,hz⟩ := hrow
    have hkbit : k=0 ∨ k=1 := by omega
    rcases hkbit with hk0|hk1
    · exact Or.inl ⟨hr,ha,hb,hz,hk0⟩
    · exact Or.inr (Or.inl ⟨hr,ha,hb,hz,hk1⟩)
  · obtain ⟨_,_,hr,ha,hb,hz,hk0⟩ := hrow
    exact Or.inr (Or.inr ⟨hr,ha,hb,hz,hk0⟩)

/-- Specialize the accepted raw records to the actual source7 and its
following reverse1 outlet0. The complete residual records remain intact. -/
theorem phase46_phase48_seven_actual_rows
    (W V A D E : List Nat)
    (h46 : SixPhase46Sources W V A 1 0)
    (h48 : SixPhase48Sources A.tail D E 1 0) :
    SixPhase46Sources W V A 1 0 ∧
      SixPhase48Sources A.tail D E 1 0 ∧
      TwoLaterRows (exitCarry A.tail.reverse 1)
        (A.headD 0) (D.headD 0) (E.headD 0)
        (exitCarry E.tail.reverse 0) := by
  have h46keep := h46
  have h48keep := h48
  obtain ⟨N,Z,hNdef,hN,hNne,hVshape,hAshape,hZdef,hZ,
    hZtwo,hZlen,hZf⟩ := h46
  obtain ⟨g,b,Y,T,hgdef,hg,hbdef,hb,hYdef,hY,hYlen,hDshape,hEshape,
    hT,hTtwo,hTlen,hTf,hTr,hres48,hrows⟩ := h48
  have hAhead : A.headD 0=10+2*1+0 := by
    simpa only [List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hAshape
  have hDhead : D.headD 0=b := by
    simpa only [List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hDshape
  have hEhead : E.headD 0=b+2 := by
    simpa only [List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hEshape
  have hEtail : E.tail=T := by
    simpa only [List.tail_cons] using congrArg List.tail hEshape
  have hrowsActual :
      SixLaterRows 1 0 (exitCarry A.tail.reverse 1)
        (A.headD 0) (D.headD 0) (E.headD 0)
        (exitCarry E.tail.reverse 0) := by
    simpa only [hAhead,hDhead,hEhead,hEtail,←hgdef] using hrows
  have hk : exitCarry E.tail.reverse 0≤1 := by
    simpa only [hEtail] using hTr
  exact ⟨h46keep,h48keep,seven_later_rows
    (exitCarry A.tail.reverse 1) (A.headD 0) (D.headD 0) (E.headD 0)
    (exitCarry E.tail.reverse 0) hrowsActual hk⟩

abbrev TwoLaterActualTrace (Q : Nat → List Nat) : Prop :=
  ∃ L U W V,
    Q 43=6::2::L ∧ TwoFollowingSources (2::L) U ∧
    U=7::W ∧ Q 45=8::U ∧ bounded W ∧ W≠[] ∧
    exitCarry W 0=1 ∧ exitCarry W.reverse 1=0 ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned U 0 1 ∧ bounded V ∧
    Q 46=V++[14] ∧ Q 47=phase46Prefix V ∧
    SixPhase46Sources W V (Q 47) 1 0 ∧
    SixPhase48Sources (Q 47).tail (Q 48) (Q 49) 1 0 ∧
    TwoLaterRows (exitCarry (Q 47).tail.reverse 1)
      ((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0)
      (exitCarry (Q 49).tail.reverse 0)

/-- All five original predicates and TwoActualTrace remain literal.
The new witnesses use the SAME U and W; terminal14 and terminal4 stay
complete. The table states necessary actual rows, not realizability. -/
theorem returning_phase43_two_later_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧
      FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧ TwoActualTrace Q ∧
      TwoLaterActualTrace Q ∧
      TwoLaterRows (exitCarry (Q 47).tail.reverse 1)
        ((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0)
        (exitCarry (Q 49).tail.reverse 0) := by
  have hprior := returning_phase43_two_sources Q h hsix hp hk2
  have hkeep := hprior.1
  have h50 := hprior.2.2.2.1
  have h4650 := hkeep.2.2.2.2.2.1
  obtain ⟨hEdges,U0,h45old,hU0,hU0ne,hU0r,h45r,h46old,
    hb46,hb47,hb48,hb49,hb50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := h4650
  have hActual := hprior.2.2.2.2.2
  obtain ⟨A0,B0,C0,N0,L,U,h39,h40,h41,h42,h43,hA0,hB0,hC0,hN0,hL0,
    hAr,hCr,hCf,hBword,hNword,hm40,hm42,hEarly,h44,h45,h46,h47,
    hFollowing⟩ := hActual
  have hFollowingSaved := hFollowing
  obtain ⟨L1,M,W,hKword,hL,hLne,hLf,hLr,hMdef,hM,hMne,
    hAligned,hUword,hW,hWne,hWf,hWr,hres44,hMW,hLW⟩ := hFollowing
  let V := N152CarrySeparation.NeutralRunInverse.aligned U 0 1
  have hQ46 : Q 46=V++[14] := h46
  have hV : bounded V := by
    intro x hx
    apply hb46 x
    rw [hQ46]
    exact List.mem_append_left _ hx
  have hVword : V=N152CarrySeparation.NeutralRunInverse.aligned
      ((6+1)::W) 0 1 := by
    simpa only [Nat.reduceAdd] using
      congrArg (fun X : List Nat =>
        N152CarrySeparation.NeutralRunInverse.aligned X 0 1) hUword
  have hQ47 : Q 47=phase46Prefix V := h47
  have hcd : (1:Nat)=1 → (0:Nat)=0 := fun _ => rfl
  have h46new := phase46_six_seven_complete W V (Q 47) 1 0
    hW hWne hWr (by decide) (by decide) hcd hV hb47 hVword hQ47 h47f
  have h46Saved := h46new
  obtain ⟨N1,Z,hN1def,hN1,hN1ne,hVshape,hAshape,hZdef,hZ,
    hZtwo,hZlen,hZf⟩ := h46new
  have hAtail : (Q 47).tail=Z := by
    simpa only [List.tail_cons] using congrArg List.tail hAshape
  have hDword : Q 48=N152CarrySeparation.NeutralRunInverse.aligned
      ((10+2*1+0)::Z) 1 1 :=
    h48word.trans (congrArg (fun X : List Nat =>
      N152CarrySeparation.NeutralRunInverse.aligned X 1 1) hAshape)
  have hA4 : (Q 49).headD 0=4 → exitCarry (Q 49).tail.reverse 0=1 :=
    h50.2.2.2.2.2.1
  have hA8 : (Q 49).headD 0=8 → exitCarry (Q 49).tail.reverse 0=0 :=
    h50.2.2.2.2.2.2
  have h48Z := phase48_six_seven_complete Z (Q 48) (Q 49) 1 0
    hZ hZtwo (by decide) (by decide) hcd hb48 hb49 hDword h48map h49f hA4 hA8
  have h48new : SixPhase48Sources (Q 47).tail (Q 48) (Q 49) 1 0 := by
    simpa only [hAtail] using h48Z
  have hrows := (phase46_phase48_seven_actual_rows
    W V (Q 47) (Q 48) (Q 49) h46Saved h48new).2.2
  have hnew : TwoLaterActualTrace Q :=
    ⟨L,U,W,V,h43,hFollowingSaved,hUword,h45,hW,hWne,hWf,hWr,
      rfl,hV,hQ46,hQ47,h46Saved,h48new,hrows⟩
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,
    hprior.2.2.2.2.1,hprior.2.2.2.2.2,hnew,hrows⟩

#print axioms phase46_phase48_seven_actual_rows
#print axioms returning_phase43_two_later_heads
end PhaseFortyThreeTwoLaterHeads
end UniformCapLeftTailDynamics
