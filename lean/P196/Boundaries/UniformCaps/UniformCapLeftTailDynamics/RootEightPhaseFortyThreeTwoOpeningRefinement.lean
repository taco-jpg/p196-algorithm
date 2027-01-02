import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwelveTwoSecondNineContinuation

/-! The actual K2 terminal16 equation removes the two early C-head11
rows. Every carry belongs to the same selected source and target suffix.
The existing complete K2 producer is retained before the new restrictions. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortyThreeSixSources
open PhaseThirtyNineFiveSixSources PhaseFiftyHeadExclusion
open PhaseFortySevenFollowingPorts PhaseFortyThreeTwoSources
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoOpeningRefinement

abbrev TwoOpeningRows (l t m w q : Nat) : Prop :=
  (l=0 ∧ t=0 ∧ m=0 ∧ w=4) ∨
  (l=0 ∧ t=1 ∧ m=1 ∧ w=5) ∨
  (l=1 ∧ t=0 ∧ m=2 ∧ w=6) ∨
  (l=1 ∧ t=1 ∧ m=3 ∧ w=7) ∨
  (l=2 ∧ t=0 ∧ m=4 ∧ w=8) ∨
  (l=2 ∧ t=1 ∧ m=5 ∧ w=9 ∧ q=0)

private theorem opening_scalar
    (l t m u r w q : Nat)
    (hl : l≤4) (ht : t≤1) (hu : u≤1) (hq : q≤1)
    (hm : m=2*l+t) (hr : r=(m+u)/10)
    (hw : w=m%10+4+r) (hreset : (w+q)/10=0) :
    l≤2 ∧ r=0 ∧ w=2*l+t+4 ∧ TwoOpeningRows l t m w q := by
  have hm9 : m≤9 := by omega
  have hmmod : m%10=m := by omega
  have hm5 : m≤5 := by omega
  have hr0 : r=0 := by omega
  have hl2 : l≤2 := by omega
  have hword : w=2*l+t+4 := by omega
  have hrows : TwoOpeningRows l t m w q := by
    unfold TwoOpeningRows
    omega
  exact ⟨hl2,hr0,hword,hrows⟩

abbrev TwoOpeningPorts (K U : List Nat) : Prop :=
  K.tail.headD 0≤2 ∧
    exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned K.tail 0 0).reverse 0=0 ∧
    U.tail.headD 0=
      2*K.tail.headD 0+exitCarry K.tail.tail.reverse 0+4 ∧
    TwoOpeningRows (K.tail.headD 0) (exitCarry K.tail.tail.reverse 0)
      ((N152CarrySeparation.NeutralRunInverse.aligned K.tail 0 0).headD 0)
      (U.tail.headD 0) (exitCarry U.tail.tail.reverse 1)

/-- The complete source, including its W++[16] residual and all length
equalities, is returned unchanged. The new restriction uses its literal
W.reverse1 outlet0 and the actual early bound on the same L. -/
theorem two_following_opening_complete
    (K U : List Nat) (hsource : TwoFollowingSources K U)
    (hfour : K.tail.headD 0≤4) :
    TwoFollowingSources K U ∧ TwoOpeningPorts K U := by
  have hsave := hsource
  obtain ⟨L,M,W,hK,hL,hLne,hLf,hLr,hMword,hM,hMne,hAligned,
    hU,hW,hWne,hWf,hWr,hmap,hlenMW,hlenLW⟩ := hsource
  cases L with
  | nil => exact False.elim (hLne rfl)
  | cons l P =>
    cases M with
    | nil => exact False.elim (hMne rfl)
    | cons m D =>
      cases W with
      | nil => exact False.elim (hWne rfl)
      | cons w R =>
        have hl : l≤4 := by
          simpa only [hK,List.tail_cons,List.headD_cons] using hfour
        have hP : bounded P := by
          intro x hx
          exact hL x (List.mem_cons_of_mem l hx)
        have hD : bounded D := by
          intro x hx
          exact hM x (List.mem_cons_of_mem m hx)
        have hR : bounded R := by
          intro x hx
          exact hW x (List.mem_cons_of_mem w hx)
        let t := exitCarry P.reverse 0
        let u := exitCarry D.reverse 0
        let q := exitCarry R.reverse 1
        have ht : t≤1 :=
          exit_bound P.reverse 0 (by decide)
            (fun x hx => hP x (List.mem_reverse.mp hx))
        have hu : u≤1 :=
          exit_bound D.reverse 0 (by decide)
            (fun x hx => hD x (List.mem_reverse.mp hx))
        have hq : q≤1 :=
          exit_bound R.reverse 1 (by decide)
            (fun x hx => hR x (List.mem_reverse.mp hx))
        have hm0 : m=l%10+(l+t)%10 := by
          have hh := congrArg (fun X : List Nat => X.headD 0)
            (hMword.trans (aligned_cons l P 0 0))
          simpa only [List.headD_cons,Nat.add_zero,t] using hh
        have hm : m=2*l+t := by omega
        have hr : exitCarry (m::D).reverse 0=(m+u)/10 := by
          simp only [List.reverse_cons,exit_append,exitCarry,u]
        have hw : w=m%10+4+exitCarry (m::D).reverse 0 := by
          have hh := congrArg (fun X : List Nat => X.headD 0) hmap
          simpa only [twoFollowingResidual,digits,Nat.add_zero,
            List.cons_append,List.zipWith_cons_cons,List.headD_cons,
            Nat.add_assoc] using hh.symm
        have hreset : (w+q)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,q] using hWr
        have hs := opening_scalar l t m u (exitCarry (m::D).reverse 0)
          w q hl ht hu hq hm hr hw hreset
        refine ⟨hsave,?_⟩
        simpa only [TwoOpeningPorts,hK,hU,List.tail_cons,←hMword,
          List.headD_cons,t,q] using hs

private theorem early_head_nine_or_ten
    (a d n r l : Nat) (hrows : EarlyTwoRows a d n r l) (hl : l≤2) :
    a=9 ∨ a=10 := by
  rcases hrows with hrows|hrows|hrows|hrows|hrows|hrows <;> omega

abbrev TwoOpeningRefinedTrace (Q : Nat → List Nat) : Prop :=
  Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧
    FiveSixSecondRows ((Q 39).tail.headD 0)
      (exitCarry (Q 39).tail.tail.reverse 1)
      ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
      ((Q 43).tail.headD 0) ∧
    FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧ TwoActualTrace Q ∧
    TwoOpeningPorts (Q 43).tail (Q 45).tail ∧
    ((Q 41).tail.tail.headD 0=9 ∨ (Q 41).tail.tail.headD 0=10)

/-- Both neutral C-head9 rows and the two C-head10 rows remain possible
at this necessary-condition stage. The two C-head11 rows contradict the
complete phase44 map and the actual target reverse1 outlet. -/
theorem returning_phase43_two_opening_refined
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoOpeningRefinedTrace Q := by
  have hprior := returning_phase43_two_sources Q h hsix hp hk2
  have hactual := hprior.2.2.2.2.2
  obtain ⟨A,B,C,N,L,U,h39,h40,h41,h42,h43,hA,hB,hC,hN,hL,
    hAr,hCr,hCf,hBA,hNC,hmap40,hmap42,hEarly,h44,h45,h46,h47,
    hFollow⟩ := hactual
  obtain ⟨_,_,_,_,_,_,_,_,hClo,hChi,hLfour,_,a,P,n,D,hCword,
    hNword,hP,hD,hCexit,hn,hd,hr,hRows⟩ := hEarly
  have hopen := two_following_opening_complete (2::L) U hFollow hLfour
  have hLtwo : L.headD 0≤2 := hopen.2.1
  have hCgood : C.headD 0=9 ∨ C.headD 0=10 := by
    simpa only [hCword,List.headD_cons] using
      (early_head_nine_or_ten a (exitCarry P.reverse 1) n
        (exitCarry N.reverse 0) (L.headD 0) hRows hLtwo)
  have hports : TwoOpeningPorts (Q 43).tail (Q 45).tail := by
    simpa only [h43,h45,List.tail_cons] using hopen.2
  have hphysical : (Q 41).tail.tail.headD 0=9 ∨
      (Q 41).tail.tail.headD 0=10 := by
    simpa only [h41,List.tail_cons] using hCgood
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,
    hprior.2.2.2.2.1,hprior.2.2.2.2.2,hports,hphysical⟩

/-- The original terminal2/second9 continuation remains explicit and is
returned whole. This only refines its actual K2 arm. -/
theorem returning_phase12_two_second9_two_opening_refined
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoOpeningRefinedTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  exact ⟨ht,returning_phase43_two_opening_refined Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1 hk2⟩

#print axioms two_following_opening_complete
#print axioms returning_phase43_two_opening_refined
#print axioms returning_phase12_two_second9_two_opening_refined
end PhaseFortyThreeTwoOpeningRefinement
end UniformCapLeftTailDynamics
