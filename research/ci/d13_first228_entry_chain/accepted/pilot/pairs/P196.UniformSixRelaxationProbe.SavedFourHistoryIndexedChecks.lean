import P196.UniformSixRelaxationProbe.SavedFiveHistorySeedCoverage

/-! Indexed sufficient checks of the original tables. Each lookup checks the
exact returned record. No support predicate is evaluated by these checks. -/
namespace UniformSixRelaxationProbe.SavedFourHistoryIndexedChecks
open SavedFiveHistorySeedCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def CaseIndexInverse (D : Tables) (index : Ports → CaseId) : Prop :=
  ∀ i : CaseId, index (D.cases i).inputs=i

def IndexedAvailable (D : Tables) (index : Ports → CaseId) (p : Ports) : Prop :=
  (D.cases (index p)).inputs=p ∧ (D.cases (index p)).retained=true

instance (D : Tables) (index : Ports → CaseId) (p : Ports) :
    Decidable (IndexedAvailable D index p) := by
  unfold IndexedAvailable
  infer_instance

theorem case_available_iff (D : Tables) (index : Ports → CaseId)
    (inverse : CaseIndexInverse D index) (p : Ports) :
    CaseAvailable D p ↔ IndexedAvailable D index p := by
  constructor
  · rintro ⟨i,hi,ht⟩
    have he : index p=i := (congrArg index hi).symm.trans (inverse i)
    unfold IndexedAvailable
    rw [he]
    exact ⟨hi,ht⟩
  · intro h
    exact ⟨index p,h.1,h.2⟩

def IndexedFourSupport (D : Tables) (index : Ports → CaseId) (w : Four) : Prop :=
  (phase w.a).val%2=0 → ∀ k : Column, IndexedAvailable D index (ports w k)

instance (D : Tables) (index : Ports → CaseId) (w : Four) :
    Decidable (IndexedFourSupport D index w) := by
  unfold IndexedFourSupport
  infer_instance

def IndexedFilters (D : Tables) (index : Ports → CaseId) (w : Five) : Prop :=
  OriginalFive w ∧ OuterFive w ∧
  StrongFour w.prefix ∧ StrongFour w.suffix ∧
  IndexedFourSupport D index w.prefix ∧ IndexedFourSupport D index w.suffix

instance (D : Tables) (index : Ports → CaseId) (w : Five) :
    Decidable (IndexedFilters D index w) := by
  unfold IndexedFilters
  infer_instance

theorem cached_four_support_iff (D : Tables) (index : Ports → CaseId)
    (inverse : CaseIndexInverse D index) (w : Four) :
    CachedFourSupport D w ↔ IndexedFourSupport D index w := by
  constructor
  · intro h he k
    exact (case_available_iff D index inverse (ports w k)).mp (h he k)
  · intro h he k
    exact (case_available_iff D index inverse (ports w k)).mpr (h he k)

theorem cached_filters_iff (D : Tables) (index : Ports → CaseId)
    (inverse : CaseIndexInverse D index) (w : Five) :
    CachedFilters D w ↔ IndexedFilters D index w := by
  constructor
  · rintro ⟨ho,hu,hs0,hs1,hp0,hp1⟩
    exact ⟨ho,hu,hs0,hs1,
      (cached_four_support_iff D index inverse w.prefix).mp hp0,
      (cached_four_support_iff D index inverse w.suffix).mp hp1⟩
  · rintro ⟨ho,hu,hs0,hs1,hp0,hp1⟩
    exact ⟨ho,hu,hs0,hs1,
      (cached_four_support_iff D index inverse w.prefix).mpr hp0,
      (cached_four_support_iff D index inverse w.suffix).mpr hp1⟩

def FourLookupCheck (D : Tables) (index : Four → HistoryId) (a : Base) : Prop :=
  (baseSuccessors a).all (fun b =>
    (baseSuccessors b).all (fun c =>
      (baseSuccessors c).all (fun d =>
        if OriginalFour ⟨a,b,c,d⟩
        then decide (D.four (index ⟨a,b,c,d⟩)=⟨a,b,c,d⟩) else true)))=true

instance (D : Tables) (index : Four → HistoryId) (a : Base) :
    Decidable (FourLookupCheck D index a) := by
  unfold FourLookupCheck
  infer_instance

theorem four_coverage_of_lookup (D : Tables) (index : Four → HistoryId)
    (a : Base) (checked : FourLookupCheck D index a) :
    FourCoverageRow D a := by
  apply List.all_eq_true.mpr
  intro b hb
  have h1 := List.all_eq_true.mp checked b hb
  apply List.all_eq_true.mpr
  intro c hc
  have h2 := List.all_eq_true.mp h1 c hc
  apply List.all_eq_true.mpr
  intro d hd
  have h3 := List.all_eq_true.mp h2 d hd
  by_cases ho : OriginalFour ⟨a,b,c,d⟩
  · rw [if_pos ho] at h3 ⊢
    have hp : FourPresent D ⟨a,b,c,d⟩ :=
      ⟨index ⟨a,b,c,d⟩,of_decide_eq_true h3⟩
    exact decide_eq_true hp
  · rw [if_neg ho]

def CatalogLookupCheck (D : Tables) (index : Ports → CaseId) (u : HistoryId) : Prop :=
  (phase (D.four u).a).val%2=0 → ∀ k : Column,
    (D.cases (index (ports (D.four u) k))).inputs=ports (D.four u) k

instance (D : Tables) (index : Ports → CaseId) (u : HistoryId) :
    Decidable (CatalogLookupCheck D index u) := by
  unfold CatalogLookupCheck
  infer_instance

theorem catalog_coverage_of_lookup (D : Tables) (index : Ports → CaseId)
    (u : HistoryId) (checked : CatalogLookupCheck D index u) :
    CatalogCoverageRow D u := by
  intro he k
  exact ⟨index (ports (D.four u) k),checked he k⟩

/-- This finite-only definition is definitionally the earlier bridge's
ArrowMatches, so data and negative chunks do not import physical entry. -/
def ExactArrowMatches (D : Tables) (u : HistoryId) (w : Five) : Bool :=
  (D.fourOutgoing u).any fun v =>
    if hv : v<2314 then decide (D.four ⟨v,hv⟩=w.suffix) else false

def OriginalArrowCoverageRow (D : Tables) (u : HistoryId) : Prop :=
  (baseSuccessors (D.four u).d).all (fun e =>
    if CachedFilters D (extend (D.four u) e)
    then ExactArrowMatches D u (extend (D.four u) e) else true)=true

def ArrowLookupCheck (D : Tables) (index : Ports → CaseId) (u : HistoryId) : Prop :=
  (baseSuccessors (D.four u).d).all (fun e =>
    if IndexedFilters D index (extend (D.four u) e)
    then ExactArrowMatches D u (extend (D.four u) e) else true)=true

instance (D : Tables) (index : Ports → CaseId) (u : HistoryId) :
    Decidable (ArrowLookupCheck D index u) := by
  unfold ArrowLookupCheck
  infer_instance

theorem arrow_coverage_of_lookup (D : Tables) (index : Ports → CaseId)
    (inverse : CaseIndexInverse D index)
    (u : HistoryId) (checked : ArrowLookupCheck D index u) :
    OriginalArrowCoverageRow D u := by
  apply List.all_eq_true.mpr
  intro e he
  have h := List.all_eq_true.mp checked e he
  by_cases hf : CachedFilters D (extend (D.four u) e)
  · have hi := (cached_filters_iff D index inverse (extend (D.four u) e)).mp hf
    rw [if_pos hi] at h
    rw [if_pos hf]
    exact h
  · rw [if_neg hf]

theorem bounded_at_map {n : Nat} (P Q : Fin n → Prop)
    (imp : ∀ i, P i → Q i) (k : Nat) (h : BoundedAt P k) :
    BoundedAt Q k := by
  by_cases hk : k<n
  · rw [BoundedAt,dif_pos hk] at h ⊢
    exact imp ⟨k,hk⟩ h
  · simp only [BoundedAt,dif_neg hk]

theorem block16_map {n : Nat} (P Q : Fin n → Prop)
    (imp : ∀ i, P i → Q i) (b : Nat) (h : Block16 P b) :
    Block16 Q b := by
  intro j
  exact bounded_at_map P Q imp (16*b+j.val) (h j)

#print axioms case_available_iff
#print axioms cached_four_support_iff
#print axioms cached_filters_iff
#print axioms four_coverage_of_lookup
#print axioms catalog_coverage_of_lookup
#print axioms arrow_coverage_of_lookup
#print axioms bounded_at_map
#print axioms block16_map
end UniformSixRelaxationProbe.SavedFourHistoryIndexedChecks
