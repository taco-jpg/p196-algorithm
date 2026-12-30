import P196.UniformCapLeftTailDynamics.RootEightB537HeadSevenPrefixes
import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroHeadScalar

/-! Exclude E-head7 for both remaining original B537 rows.
The existing first-head case predicate is used directly.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse B537Q11ZeroHeadScalar
open B537HeadSevenPrefixes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537HeadSevenExclusion

theorem zero_residual_head_ne_seven
    (R C T E : List Nat)
    (hR : bounded R) (hC : bounded C) (hT : bounded T)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 1 1))
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned C 1 0))
    (hRne : R≠[]) (hCne : C≠[]) (hTne : T≠[])
    (hMap12 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned R 1 1) 0 0 0 2=C++[4])
    (hMap14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned C 1 0) 0 0 0 8=T++[16])
    (hCases : B537ZeroThreeMapHeadCase
      (R.headD 0) (exitCarry R.tail.reverse 1)
      (C.headD 0) (exitCarry C.tail.reverse 0)
      (T.headD 0) (exitCarry T.tail.reverse 1) (E.headD 0)
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1)) :
    E.headD 0≠7 := by
  intro hSeven
  cases R with
  | nil => exact hRne rfl
  | cons r A =>
    cases C with
    | nil => exact hCne rfl
    | cons c D =>
      cases T with
      | nil => exact hTne rfl
      | cons b N =>
        rcases hCases with h6 | h70 | h71 | h80 | h81
        · obtain ⟨hRHead,hAr,hCHead,hDr,hTHead,_,hE⟩ := h6
          have hr6 : r=6 := by simpa only [List.headD_cons] using hRHead
          have hc4 : c=4 := by simpa only [List.headD_cons] using hCHead
          have hb0 : b=0 := by simpa only [List.headD_cons] using hTHead
          have hAr' : exitCarry A.reverse 1=1 := by
            simpa only [List.tail_cons] using hAr
          have hDr' : exitCarry D.reverse 0=1 := by
            simpa only [List.tail_cons] using hDr
          have hNr' : exitCarry N.reverse 1=1 := by
            have he : E.headD 0=6+exitCarry N.reverse 1 := by
              simpa only [List.tail_cons] using hE
            omega
          subst r
          subst c
          subst b
          have hA : bounded A := fun x hx => hR x (List.mem_cons_of_mem 6 hx)
          have hD : bounded D := fun x hx => hC x (List.mem_cons_of_mem 4 hx)
          have hN : bounded N := fun x hx => hT x (List.mem_cons_of_mem 0 hx)
          exact head_six_full_maps_impossible A D N hA hD hN
            hH hK hAr' hDr' hNr' hMap12 hMap14
        · obtain ⟨_,_,_,_,_,_,hE⟩ := h70
          omega
        · obtain ⟨_,_,_,_,_,_,_,hE⟩ := h71
          omega
        · obtain ⟨hRHead,hAr,hCHead,hDr,hTHead,_,hE⟩ := h80
          have hr8 : r=8 := by simpa only [List.headD_cons] using hRHead
          have hc7 : c=7 := by simpa only [List.headD_cons] using hCHead
          have hb5 : b=5 := by simpa only [List.headD_cons] using hTHead
          have hAr' : exitCarry A.reverse 1=0 := by
            simpa only [List.tail_cons] using hAr
          have hDr' : exitCarry D.reverse 0=0 := by
            simpa only [List.tail_cons] using hDr
          have hNr' : exitCarry N.reverse 1=0 := by
            have he : E.headD 0=7+exitCarry N.reverse 1 := by
              simpa only [List.tail_cons] using hE
            omega
          subst r
          subst c
          subst b
          have hD : bounded D := fun x hx => hC x (List.mem_cons_of_mem 7 hx)
          exact head_eight_full_maps_impossible A D N hD
            hH hK hAr' hDr' hNr' hMap12 hMap14
        · obtain ⟨_,_,_,_,_,_,_,hE⟩ := h81
          omega

#print axioms zero_residual_head_ne_seven
end B537HeadSevenExclusion
end UniformCapLeftTailDynamics
