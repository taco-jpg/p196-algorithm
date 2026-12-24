import P196.Automata.RootLanguages.AdjacentCounts.Realization

/-! The exact root count across every positive adjacent-ones run length. -/
namespace P196.PaperAdjacentCounts

open PaperAdjacentOnes

def familySchedule (r k : Nat) : List Bool := takeFn ((r+2)*k) (familyOverflow r)
def familyInputs (r k : Nat) : List Port :=
  takeFn ((r+2)*k) (fun t => rootPort (familyOverflow r t))

def FamilyRootHistory (r k : Nat) (tr : Trace) : Prop :=
  0 < tr.start ∧ Realizes (familySchedule r k) (familyInputs r k) tr.start tr ∧ tr.stop=tr.start

theorem family_root_column (r k : Nat) (hr : 1 ≤ r) (hk : 0 < k) (tr : Trace)
    (hh : FamilyRootHistory r k tr) :
    PaperRootRun.CanonicalRootColumn 10 ((r+2)*k) (familyOverflow r) (value tr) := by
  obtain ⟨hpos,h,hclose⟩ := hh
  have hlen : (familySchedule r k).length=(r+2)*k := takeFn_length _ _
  refine ⟨Nat.mul_pos (by omega) hk,?_,?_,?_⟩
  · intro t ht
    exact value_bounded h t (by rw [hlen]; omega)
  · rw [← hlen,value_final h,value_start h,hclose]
  · intro t ht
    have hs := realizes_pointwise h t (by rwa [hlen])
    have hg := takeFn_getD ((r+2)*k) (familyOverflow r) false t ht
    have hi := takeFn_getD ((r+2)*k) (fun t => rootPort (familyOverflow r t)) ⟨0,0,0⟩ t ht
    simp only [familySchedule,familyInputs] at hs
    rw [hg,hi] at hs
    exact root_step_of_port hs

theorem family_root_parameters (r k : Nat) (hr : 1 ≤ r) (hk : 0 < k) {tr : Trace}
    (hh : FamilyRootHistory r k tr) : r=3 :=
  root_family_run_length r k hr hk (value tr) (family_root_column r k hr hk tr hh)

def familyRootHistories (r k : Nat) : List Trace := if r=3 then rootHistories k else []

theorem mem_familyRootHistories (r k : Nat) (hr : 1 ≤ r) (hk : 0 < k) (tr : Trace) :
    tr ∈ familyRootHistories r k ↔ FamilyRootHistory r k tr := by
  by_cases he : r=3
  · subst r
    change tr ∈ rootHistories k ↔ RootHistory k tr
    exact mem_rootHistories k hk tr
  · simp only [familyRootHistories,if_neg he,List.not_mem_nil,false_iff]
    exact fun h => he (family_root_parameters r k hr hk h)

theorem familyRootHistories_nodup (r k : Nat) : (familyRootHistories r k).Nodup := by
  by_cases he : r=3
  · simpa only [familyRootHistories,if_pos he] using rootHistories_nodup k
  · simp [familyRootHistories,he]

theorem familyRootHistories_length (r k : Nat) :
    (familyRootHistories r k).length=if r=3 then 2^k else 0 := by
  by_cases he : r=3 <;> simp [familyRootHistories,he,rootHistories_length]

/-- Complete all-r,k source count: exactly 2^k root histories at r=3,
and no histories at every other positive zero-run length. -/
theorem exact_family_root_count (r k : Nat) (hr : 1 ≤ r) (hk : 0 < k) :
    (familyRootHistories r k).Nodup ∧
      (∀ tr, tr ∈ familyRootHistories r k ↔ FamilyRootHistory r k tr) ∧
      (familyRootHistories r k).length=if r=3 then 2^k else 0 :=
  ⟨familyRootHistories_nodup r k,mem_familyRootHistories r k hr hk,familyRootHistories_length r k⟩

theorem family_root_exists_iff (r k : Nat) (hr : 1 ≤ r) (hk : 0 < k) :
    (∃ tr, FamilyRootHistory r k tr) ↔ r=3 := by
  constructor
  · rintro ⟨tr,h⟩
    exact family_root_parameters r k hr hk h
  · intro he
    subst r
    let bs : List Bool := List.replicate k false
    refine ⟨encodeRoot bs,?_⟩
    change RootHistory k (encodeRoot bs)
    apply (root_history_iff_based k hk _).mpr
    exact (root_encoding k _).mpr ⟨bs,by simp [bs],rfl⟩

end P196.PaperAdjacentCounts
