import Std

/-! Exact join of the two decimal normalization ports which share a source
coefficient, together with their digit-sum port. This is an equivalence of
existing constraints, not an additional restriction on an original chain. -/
namespace N228OddCellJoin
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Column order: source, incoming carry, digit, outgoing carry. -/
def normalizationRows : List (List Nat) :=
  (List.range 19).flatMap fun q =>
    (List.range 2).map fun c => [q,c,(q+c)%10,(q+c)/10]

/-- Column order: low digit, high digit, target coefficient. -/
def sumRows : List (List Nat) :=
  (List.range 10).flatMap fun d =>
    (List.range 10).map fun e => [d,e,d+e]

/-- Column order: q, lowIn, lowDigit, lowOut, highIn, highDigit,
highOut, target. Both digit auxiliaries are retained. -/
def joinedRows : List (List Nat) :=
  (List.range 19).flatMap fun q =>
    (List.range 2).flatMap fun l =>
      (List.range 2).map fun h =>
        [q,l,(q+l)%10,(q+l)/10,h,(q+h)%10,(q+h)/10,
          (q+l)%10+(q+h)%10]

theorem normalization_mem_iff (q c d e : Nat) :
    [q,c,d,e] ∈ normalizationRows ↔
      q < 19 ∧ c < 2 ∧ d = (q+c)%10 ∧ e = (q+c)/10 := by
  simp [normalizationRows, and_assoc, eq_comm]
  constructor
  · rintro ⟨a,ha,b,hb,hqa,hcb,hd,he⟩
    subst a
    subst b
    exact ⟨ha,hb,hd,he⟩
  · rintro ⟨hq,hc,hd,he⟩
    exact ⟨q,hq,c,hc,rfl,rfl,hd,he⟩

theorem sum_mem_iff (d e z : Nat) :
    [d,e,z] ∈ sumRows ↔ d < 10 ∧ e < 10 ∧ z = d+e := by
  simp [sumRows, and_assoc, eq_comm]
  constructor
  · rintro ⟨a,ha,b,hb,hda,heb,hz⟩
    subst a
    subst b
    exact ⟨ha,hb,hz⟩
  · rintro ⟨hd,he,hz⟩
    exact ⟨d,hd,e,he,rfl,rfl,hz⟩

theorem joined_mem_iff (q l d lo h e ho z : Nat) :
    [q,l,d,lo,h,e,ho,z] ∈ joinedRows ↔
      q < 19 ∧ l < 2 ∧ h < 2 ∧ d = (q+l)%10 ∧ lo = (q+l)/10 ∧
      e = (q+h)%10 ∧ ho = (q+h)/10 ∧ z = (q+l)%10+(q+h)%10 := by
  simp [joinedRows, and_assoc, eq_comm]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,hqa,hlb,hd,hlo,hhc,he,hho,hz⟩
    subst a
    subst b
    subst c
    exact ⟨ha,hb,hc,hd,hlo,he,hho,hz⟩
  · rintro ⟨hq,hl,hh,hd,hlo,he,hho,hz⟩
    exact ⟨q,hq,l,hl,h,hh,rfl,rfl,hd,hlo,rfl,he,hho,hz⟩

/-- Exact conjunction of the original three relations. No projection removes
an auxiliary or chooses an independent occurrence of the shared source. -/
theorem joined_iff_original (q l d lo h e ho z : Nat) :
    [q,l,d,lo,h,e,ho,z] ∈ joinedRows ↔
      [q,l,d,lo] ∈ normalizationRows ∧
      [q,h,e,ho] ∈ normalizationRows ∧ [d,e,z] ∈ sumRows := by
  rw [joined_mem_iff, normalization_mem_iff, normalization_mem_iff, sum_mem_iff]
  constructor
  · rintro ⟨hq,hl,hh,hd,hlo,he,hho,hz⟩
    refine ⟨⟨hq,hl,hd,hlo⟩,⟨hq,hh,he,hho⟩,?_,?_,?_⟩
    · rw [hd]; exact Nat.mod_lt _ (by decide)
    · rw [he]; exact Nat.mod_lt _ (by decide)
    · simpa only [hd,he] using hz
  · rintro ⟨⟨hq,hl,hd,hlo⟩,⟨_,hh,he,hho⟩,_,_,hz⟩
    exact ⟨hq,hl,hh,hd,hlo,he,hho,by simpa only [hd,he] using hz⟩

/-- Actual variable-ID substitution is valid even when some IDs alias.
The two normalization rows must use the same source variable ID q. -/
theorem assignment_join_iff (value : Nat → Nat)
    (q l d lo h e ho z : Nat) :
    [value q,value l,value d,value lo,value h,value e,value ho,value z] ∈ joinedRows ↔
      [value q,value l,value d,value lo] ∈ normalizationRows ∧
      [value q,value h,value e,value ho] ∈ normalizationRows ∧
      [value d,value e,value z] ∈ sumRows :=
  joined_iff_original _ _ _ _ _ _ _ _

theorem joined_rows_length : joinedRows.length = 76 := by decide +kernel

theorem joined_rows_bounded :
    joinedRows.all (fun row => decide (row.length = 8) &&
      row.all (fun x => decide (x ≤ 18))) = true := by decide +kernel

/-- Literal table exported for the construction engine. -/
def exportedRows : List (List Nat) := [[0,0,0,0,0,0,0,0],[0,0,0,0,1,1,0,1],[0,1,1,0,0,0,0,1],[0,1,1,0,1,1,0,2],[1,0,1,0,0,1,0,2],[1,0,1,0,1,2,0,3],[1,1,2,0,0,1,0,3],[1,1,2,0,1,2,0,4],[2,0,2,0,0,2,0,4],[2,0,2,0,1,3,0,5],[2,1,3,0,0,2,0,5],[2,1,3,0,1,3,0,6],[3,0,3,0,0,3,0,6],[3,0,3,0,1,4,0,7],[3,1,4,0,0,3,0,7],[3,1,4,0,1,4,0,8],[4,0,4,0,0,4,0,8],[4,0,4,0,1,5,0,9],[4,1,5,0,0,4,0,9],[4,1,5,0,1,5,0,10],[5,0,5,0,0,5,0,10],[5,0,5,0,1,6,0,11],[5,1,6,0,0,5,0,11],[5,1,6,0,1,6,0,12],[6,0,6,0,0,6,0,12],[6,0,6,0,1,7,0,13],[6,1,7,0,0,6,0,13],[6,1,7,0,1,7,0,14],[7,0,7,0,0,7,0,14],[7,0,7,0,1,8,0,15],[7,1,8,0,0,7,0,15],[7,1,8,0,1,8,0,16],[8,0,8,0,0,8,0,16],[8,0,8,0,1,9,0,17],[8,1,9,0,0,8,0,17],[8,1,9,0,1,9,0,18],[9,0,9,0,0,9,0,18],[9,0,9,0,1,0,1,9],[9,1,0,1,0,9,0,9],[9,1,0,1,1,0,1,0],[10,0,0,1,0,0,1,0],[10,0,0,1,1,1,1,1],[10,1,1,1,0,0,1,1],[10,1,1,1,1,1,1,2],[11,0,1,1,0,1,1,2],[11,0,1,1,1,2,1,3],[11,1,2,1,0,1,1,3],[11,1,2,1,1,2,1,4],[12,0,2,1,0,2,1,4],[12,0,2,1,1,3,1,5],[12,1,3,1,0,2,1,5],[12,1,3,1,1,3,1,6],[13,0,3,1,0,3,1,6],[13,0,3,1,1,4,1,7],[13,1,4,1,0,3,1,7],[13,1,4,1,1,4,1,8],[14,0,4,1,0,4,1,8],[14,0,4,1,1,5,1,9],[14,1,5,1,0,4,1,9],[14,1,5,1,1,5,1,10],[15,0,5,1,0,5,1,10],[15,0,5,1,1,6,1,11],[15,1,6,1,0,5,1,11],[15,1,6,1,1,6,1,12],[16,0,6,1,0,6,1,12],[16,0,6,1,1,7,1,13],[16,1,7,1,0,6,1,13],[16,1,7,1,1,7,1,14],[17,0,7,1,0,7,1,14],[17,0,7,1,1,8,1,15],[17,1,8,1,0,7,1,15],[17,1,8,1,1,8,1,16],[18,0,8,1,0,8,1,16],[18,0,8,1,1,9,1,17],[18,1,9,1,0,8,1,17],[18,1,9,1,1,9,1,18]]

theorem exported_rows_eq : exportedRows = joinedRows := by decide +kernel

theorem exported_iff_original (q l d lo h e ho z : Nat) :
    [q,l,d,lo,h,e,ho,z] ∈ exportedRows ↔
      [q,l,d,lo] ∈ normalizationRows ∧
      [q,h,e,ho] ∈ normalizationRows ∧ [d,e,z] ∈ sumRows := by
  rw [exported_rows_eq]
  exact joined_iff_original _ _ _ _ _ _ _ _

#print axioms exported_iff_original
#print axioms exported_rows_eq
#print axioms joined_iff_original
#print axioms assignment_join_iff
#print axioms joined_rows_length
#print axioms joined_rows_bounded
end N228OddCellJoin
