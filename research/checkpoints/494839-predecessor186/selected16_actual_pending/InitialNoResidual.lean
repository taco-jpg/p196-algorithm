import P196.W20ScalarT240.Terminal22Selected16ResidualOriginalCut
import P196.W20ScalarT240.Terminal22Selected16InitialActual

namespace W20ScalarT240.Terminal22Selected16InitialNoResidual
open ExceptionalPrefix PrefixTreeMembership PrefixTreeForest JointChargeSupport
open ThreeColumnFiveRowCarrySupport Terminal22Selected220IncomingCover
open Terminal22Selected16ActualCover
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Retain the old one-depth provider and the exact existing two/third
forests. The six residual heads are absent only by the actual exclusion. -/
def InitialProviderCover (rows : List (List Nat)) (b code : Nat) : Prop :=
  ActualThreeForestSequence.Cover rows b 22 15
    Terminal22Preimage171Earlier.oneTree22
    (Terminal22Selected16InitialFresh.initialTwoForest code)
    (Terminal22Selected16InitialReduced.three22 code)

theorem initial_provider_cover_of_residual_excluded
    (rows : List (List Nat)) (b code : Nat)
    (hnot : (rows.getD (b+22) []).take 13∉
      Terminal22Selected16ResidualProjection.residualHeads)
    (hcover : Terminal22Selected16InitialReduced.InitialCover rows b code) :
    InitialProviderCover rows b code := by
  rcases hcover with hOne | hTwo | hThree
  · change (rows.getD (b+22) []).take 13∈
      forestMembers Terminal22Preimage171Earlier.oneTree22 ++
        members Terminal22Selected16InitialReduced.residualHeadTree at hOne
    rcases List.mem_append.mp hOne with hOld | hResidual
    · exact Or.inl hOld
    · have rejected : (rows.getD (b+22) []).take 13∈
          Terminal22Selected16ResidualProjection.residualHeads := by
        simpa only [Terminal22Selected16InitialReduced.residualHeadTree_members] using hResidual
      exact False.elim (hnot rejected)
  · exact Or.inr (Or.inl hTwo)
  · exact Or.inr (Or.inr hThree)

/-- Preserve the complete original premise block, SAME actual case,
SAME packed carry code and SAME correlated five rows. Only the final
initial cover is strengthened; remaining providers are still explicit. -/
theorem caps_original_selected16_initial_provider_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw12 : 12≤width)
    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0=3)
    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨
      (rows.getD (b+20) []).getD 5 0=14)
    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨
      (rows.getD (b+20) []).getD 6 0=11)
    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨
      (rows.getD (b+20) []).getD 7 0=16)
    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,8])
    (hN : (rows.getD (b+20) []).getD 8 0=15)
    (h21 : (rows.getD (b+21) []).getD 8 0=12)
    (h36 : (rows.getD (b+36) []).getD 4 0=13) :
    15≤width →
    (rows.getD (b+21) []).getD 9 0=15 →
    highCarry (b+21) (rows.getD (b+21) []) 10=0 →
    (((rows.getD (b+22) []).getD 10 0=9 ∧ (rows.getD (b+22) []).getD 11 0=5) ∨
     ((rows.getD (b+22) []).getD 10 0=18 ∧ (rows.getD (b+22) []).getD 11 0=0) ∨
     ((rows.getD (b+22) []).getD 10 0=18 ∧ (rows.getD (b+22) []).getD 11 0=9)) →
    ∃ i : Fin 4, ∃ code : Fin 8,
      CaseFacts rows b i ∧
      code.val∈selectedFutureCodeDomain i ∧
      code.val=highCarry (b+22) (rows.getD (b+22) []) 12+
        2*highCarry (b+23) (rows.getD (b+23) []) 12+
        4*highCarry (b+24) (rows.getD (b+24) []) 12 ∧
      ThreeColumnFiveRowCarrySupport.CorrelatedFiveRows rows b
        ClockZeroFiveRowCellFinite.extendedCellB ∧
      InitialProviderCover rows b code.val  := by
  intro hw15 hV hK hxy
  obtain ⟨i,code,facts,member,code_eq,correlated,initial⟩ :=
    Terminal22Selected16InitialActual.caps_original_selected16_initial_cover
      width rows hc b hb hw12 h20 hA hB hC hD h18 hN h21 h36
      hw15 hV hK hxy
  have excluded :=
    Terminal22Selected16ResidualOriginalCut.caps_original_residual_heads_excluded
      width rows hc b hb hw12 h20 hA hB hC hD h18 hN h21 h36 hw15
  exact ⟨i,code,facts,member,code_eq,correlated,
    initial_provider_cover_of_residual_excluded rows b code.val excluded initial⟩

#print axioms initial_provider_cover_of_residual_excluded
#print axioms caps_original_selected16_initial_provider_cover
end W20ScalarT240.Terminal22Selected16InitialNoResidual
