import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtyEightTenThirteenSevenOneFollowingBounds

/-! Same-word aligned following cell in the actual next1 branch.
The complete prior following bounds and actual trace are retained.
In the ten arm the same phase37 suffix has head e in9..13. Its aligned
image starts with v, where v+19=2*e+the actual reverse-zero tail exit.
The complete phase38/39 words share this v, and v<=8. All terminal pads
remain in the displayed whole words. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyNinePrefixFilters
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtyFourThirtyEightTenThirteenSevenOneFollowingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyNineSevenOneAlignedFollowing

private theorem aligned_high_reverse_cell
    (e r : Nat) (heLow : 9≤e) (heHigh : e≤13) (hr : r≤1)
    (hReverse : (e+r)/10=1) :
    (e+1)/10=1 ∧
      ((e+1)%10+(e+r)%10)+19=2*e+r ∧
      (e+1)%10+(e+r)%10≤8 := by
  have hForward : (e+1)/10=1 := by omega
  have hExact : ((e+1)%10+(e+r)%10)+19=2*e+r := by omega
  exact ⟨hForward,hExact,by omega⟩

theorem high_reverse_aligned_following_cut
    (D R W : List Nat) (hD : bounded D) (hR : bounded R)
    (hDne : D≠[]) (hLow : 9≤D.headD 0) (hHigh : D.headD 0≤13)
    (hDr : exitCarry D.reverse 0=1) (hDf : exitCarry D 1=0)
    (hRword : R=aligned D 1 0)
    (hWword : W=phase38Scan R 0 (exitCarry R.reverse 0)) :
    R=aligned D 1 0 ∧ W=phase38Scan R 0 (exitCarry R.reverse 0) ∧
      ∃ (e v : Nat) (A B : List Nat),
        D=e::A ∧ bounded A ∧ bounded B ∧ 9≤e ∧ e≤13 ∧
        exitCarry A 1=0 ∧ (e+1)/10=1 ∧
        (e+exitCarry A.reverse 0)/10=1 ∧
        B=aligned A 1 0 ∧
        v=(e+1)%10+(e+exitCarry A.reverse 0)%10 ∧
        v+19=2*e+exitCarry A.reverse 0 ∧ v≤8 ∧
        R=v::B ∧ exitCarry R.reverse 0=0 ∧
        W=v::phase38Scan B 0 (v+exitCarry B.reverse 0) := by
  obtain ⟨e,A,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  have hA : bounded A := by
    intro x hx
    exact hD x (by rw [hDshape]; exact List.mem_cons_of_mem e hx)
  have heLow : 9≤e := by simpa only [hDshape,List.headD_cons] using hLow
  have heHigh : e≤13 := by simpa only [hDshape,List.headD_cons] using hHigh
  have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hReverse : (e+exitCarry A.reverse 0)/10=1 := by
    simpa only [hDshape,List.reverse_cons,exit_append,exitCarry] using hDr
  have hScalar := aligned_high_reverse_cell e (exitCarry A.reverse 0)
    heLow heHigh hr hReverse
  have hStep : (e+1)/10=1 := hScalar.1
  let v := (e+1)%10+(e+exitCarry A.reverse 0)%10
  let B := aligned A 1 0
  have hExact : v+19=2*e+exitCarry A.reverse 0 := hScalar.2.1
  have hv : v≤8 := hScalar.2.2
  have hAf : exitCarry A 1=0 := by
    simpa only [hDshape,exitCarry,hStep] using hDf
  have hRshape : R=v::B := by
    simpa only [hDshape,aligned_cons,hStep] using hRword
  have hB : bounded B := by
    intro x hx
    exact hR x (by rw [hRshape]; exact List.mem_cons_of_mem v hx)
  have hrB : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hSmall : v+exitCarry B.reverse 0<10 := by omega
  have hRr : exitCarry R.reverse 0=0 := by
    have hZero : (v+exitCarry B.reverse 0)/10=0 := by omega
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry] using hZero
  have hWzero : W=phase38Scan R 0 0 := by
    simpa only [hRr] using hWword
  have hvMod : v%10=v := Nat.mod_eq_of_lt (by omega)
  have hvDiv : v/10=0 := by omega
  have hSumMod : (v+exitCarry B.reverse 0)%10=v+exitCarry B.reverse 0 :=
    Nat.mod_eq_of_lt hSmall
  have hWshape : W=v::phase38Scan B 0 (v+exitCarry B.reverse 0) := by
    simpa only [hRshape,phase38_scan_cons,Nat.add_zero,hvMod,hvDiv,hSumMod]
      using hWzero
  exact ⟨hRword,hWword,e,v,A,B,hDshape,hA,hB,heLow,heHigh,hAf,hStep,
    hReverse,rfl,rfl,hExact,hv,hRshape,hRr,hWshape⟩

abbrev SevenOneTenAlignedFollowing (Q : Nat → List Nat) (W : List Nat) : Prop :=
  ∃ (D R : List Nat) (e v : Nat) (A B : List Nat),
    bounded D ∧ bounded R ∧
    Q 37=8::6::6::8::7::10::9::D ∧
    Q 38=(12::12::16::15::1::0::R)++[8] ∧
    Q 39=11::6::10::13::7::1::W ∧
    exitCarry D.reverse 0=1 ∧ exitCarry D 1=0 ∧
    R=aligned D 1 0 ∧ W=phase38Scan R 0 (exitCarry R.reverse 0) ∧
    D=e::A ∧ bounded A ∧ bounded B ∧ 9≤e ∧ e≤13 ∧
    exitCarry A 1=0 ∧ (e+1)/10=1 ∧
    (e+exitCarry A.reverse 0)/10=1 ∧
    B=aligned A 1 0 ∧
    v=(e+1)%10+(e+exitCarry A.reverse 0)%10 ∧
    v+19=2*e+exitCarry A.reverse 0 ∧ v≤8 ∧
    R=v::B ∧ exitCarry R.reverse 0=0 ∧
    W=v::phase38Scan B 0 (v+exitCarry B.reverse 0) ∧
    (Q 38).tail.tail.tail.tail.tail.tail.headD 0=v ∧
    (Q 39).tail.tail.tail.tail.tail.tail.headD 0=v

abbrev SevenOneAlignedFollowingBounds (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenOneFollowingBounds Q W ∧ SevenEarlierActualTrace Q 1 W ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      SevenOneTenAlignedFollowing Q W)

theorem phase39_seven_one_following_aligned_bounds
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W) :
    SevenOneAlignedFollowingBounds Q W := by
  have hBounds := phase39_seven_one_following_bounds Q W hKeep
  refine ⟨hBounds,hKeep,?_⟩
  intro hTen
  obtain ⟨hSaved,D,R,hD,hR,h37,h38,hDr,hRword,hWword,hDf,hDne,hLow,hHigh⟩ :=
    phase39_seven_one_ten_following_bounds Q W hKeep hTen
  obtain ⟨hRkeep,hWkeep,e,v,A,B,hDshape,hA,hB,heLow,heHigh,hAf,hStep,
    hReverse,hBword,hvword,hExact,hv,hRshape,hRr,hWshape⟩ :=
    high_reverse_aligned_following_cut D R W hD hR hDne hLow hHigh
      hDr hDf hRword hWword
  have h39 : Q 39=11::6::10::13::7::1::W := by
    obtain ⟨hEarly,d,c,a,b,D0,R0,T,S,hQ37,hQ38,hQ39,hRest⟩ := hKeep
    exact hQ39
  have h38cell : (Q 38).tail.tail.tail.tail.tail.tail.headD 0=v := by
    simp only [h38,hRshape,List.cons_append,List.tail_cons,List.headD_cons]
  have h39cell : (Q 39).tail.tail.tail.tail.tail.tail.headD 0=v := by
    simp only [h39,hWshape,List.tail_cons,List.headD_cons]
  exact ⟨D,R,e,v,A,B,hD,hR,h37,h38,h39,hDr,hDf,hRkeep,hWkeep,
    hDshape,hA,hB,heLow,heHigh,hAf,hStep,hReverse,hBword,hvword,hExact,hv,
    hRshape,hRr,hWshape,h38cell,h39cell⟩

theorem returning_phase39_seven_one_following_aligned_bounds
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    SevenOneAlignedFollowingBounds Q W := by
  exact phase39_seven_one_following_aligned_bounds Q W
    (returning_phase39_ten_thirteen_seven_actual Q h 1 W (Or.inl rfl) hPrefix)

#print axioms high_reverse_aligned_following_cut
#print axioms phase39_seven_one_following_aligned_bounds
#print axioms returning_phase39_seven_one_following_aligned_bounds

end PhaseThirtySixThirtyNineSevenOneAlignedFollowing
end UniformCapLeftTailDynamics
