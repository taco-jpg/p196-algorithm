import P196.Direct196Overflow.Prefix101001SeventhData

namespace Direct196Overflow.Prefix101001Seventh
open Agent124.CodeCert Agent124.PrefixK
set_option Elab.async false

/-- Exact first-half-coordinate partition for widths five and six. -/
def shortSlice (n a : Nat) : List (List Nat) :=
  ((lists19 2).map (fun t => mirror n (a :: t))).filter (symOK n)

/-- Reassemble the same complete short-word domain from all nineteen slices. -/
theorem all_short_of_slices (n : Nat) (hn : (n+1)/2=3)
    (hs : ∀ a, a<19 → (shortSlice n a).all (shortOKC tree)=true) :
    (symWords n).all (shortOKC tree)=true := by
  apply List.all_eq_true.mpr
  intro w hw
  unfold symWords at hw
  obtain ⟨hw,hok⟩ := List.mem_filter.mp hw
  obtain ⟨h,hh,he⟩ := List.mem_map.mp hw
  rw [hn] at hh
  change h ∈ (List.range 19).flatMap
    (fun a => (lists19 2).map (a :: ·)) at hh
  obtain ⟨a,ha,hmap⟩ := List.mem_flatMap.mp hh
  obtain ⟨t,htail,heq⟩ := List.mem_map.mp hmap
  subst h
  subst w
  apply List.all_eq_true.mp (hs a (List.mem_range.mp ha))
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t,htail,rfl⟩,hok⟩

#print axioms all_short_of_slices
end Direct196Overflow.Prefix101001Seventh
