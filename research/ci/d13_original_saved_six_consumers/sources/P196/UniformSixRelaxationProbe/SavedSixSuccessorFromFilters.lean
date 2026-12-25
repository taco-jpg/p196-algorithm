import P196.UniformSixRelaxationProbe.SavedSixSuccessorCoverage
import P196.UniformSixRelaxationProbe.FiniteNormalizedFourHistoryEntry

/-!
Successor coverage at a prescribed original source-history identifier.
The same current target identifier is retained throughout; equality of
four labels is never promoted to equality of table indices.
All finite certificates are explicit in this generic interface.
-/
namespace UniformSixRelaxationProbe.SavedSixSuccessorFromFilters
open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive
open FiniteNormalizedFourHistoryEntry SavedSixSuccessorCoverage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The original arrow row works at every supplied matching source ID. -/
theorem retained_four_successor_of_filters
    (D : Tables) (cert : FourCertificate D) (w : Five) (u : HistoryId)
    (source : D.four u=w.prefix)
    (walk : BaseWalkFive w) (filters : NecessaryFilters w) :
    ∃ v : HistoryId, D.four v=w.suffix ∧ v.val ∈ D.fourOutgoing u := by
  rcases walk with ⟨_hab,hbc,hcd,hde⟩
  rcases filters with ⟨ho,houter,hs0,hs1,hp0,hp1⟩
  obtain ⟨v,hv⟩ := four_present_of_walk D cert.fourCoverage w.suffix
    ⟨hbc,hcd,hde⟩ ho.2.1
  have cached : CachedFilters D w := by
    refine ⟨ho,houter,hs0,hs1,?_,?_⟩
    · rw [← source]
      apply support_implies_cached D cert.catalogNegative cert.catalogCoverage u
      rw [source]
      exact hp0
    · rw [← hv]
      apply support_implies_cached D cert.catalogNegative cert.catalogCoverage v
      rw [hv]
      exact hp1
  have hnext : w.e ∈ baseSuccessors (D.four u).d := by
    apply (mem_baseSuccessors (D.four u).d w.e).2
    rw [source]
    exact hde
  have row := List.all_eq_true.mp (cert.arrowCoverage u) w.e hnext
  have extension : extend (D.four u) w.e=w := by
    rw [source]
    cases w
    rfl
  change (if CachedFilters D (extend (D.four u) w.e)
    then ArrowMatches D u (extend (D.four u) w.e) else true)=true at row
  rw [extension,if_pos cached] at row
  unfold ArrowMatches at row
  obtain ⟨n,hn,hm⟩ := List.any_eq_true.mp row
  by_cases bound : n<2314
  · rw [dif_pos bound] at hm
    exact ⟨⟨n,bound⟩,of_decide_eq_true hm,hn⟩
  · rw [dif_neg bound] at hm
    cases hm

/-- Actual local filters and six-row support extend the SAME saved seed. -/
theorem saved_six_successor_of_filters
    (D : Tables) (four : FourCertificate D)
    (L : LiftRows) (lift : SeedLiftCertificate D L)
    (S : SixTables) (six : SavedSixSuccessorCoverage.Certificate D S)
    (s : SeedId) (a5 : Base)
    (current : D.four (D.seed s).target=(D.seed s).word.suffix)
    (walk : BaseWalkFive (shiftFive (D.seed s).word a5))
    (filters : NecessaryFilters (shiftFive (D.seed s).word a5))
    (support : SixSupport (D.seed s).word a5) :
    ∃ t : SeedId,
      t ∈ S.outgoing s ∧
      (D.seed t).word=shiftFive (D.seed s).word a5 ∧
      (D.seed t).source=(D.seed s).target := by
  obtain ⟨v,hv,harrow⟩ := retained_four_successor_of_filters D four
    (shiftFive (D.seed s).word a5) (D.seed s).target current walk filters
  obtain ⟨t,hout,hword,hsource,_htarget⟩ :=
    saved_six_of_retained_four_arrow D L lift S six s a5 v
      current hv harrow support
  exact ⟨t,hout,hword,hsource⟩

#print axioms retained_four_successor_of_filters
#print axioms saved_six_successor_of_filters
end UniformSixRelaxationProbe.SavedSixSuccessorFromFilters
