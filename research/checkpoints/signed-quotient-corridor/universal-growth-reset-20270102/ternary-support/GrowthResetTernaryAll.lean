import GrowthResetTernaryFull

set_option warningAsError true

namespace Fusion196.GrowthResetTernarySupport

/-- At a genuine growing source outer cut01, the reset pair is of
one of these four types when both reduced digits are multiples3. -/
theorem outer_types (x y q l : Int)
    (hx : digit x) (hy : digit y) (hx3 : x%3=0) (hy3 : y%3=0)
    (hl : bit l) (hq : q=x+9) (hre : y=q-9*l)
    (hd : digit (q-10*l)) :
    (x=0 ∧ y=9) ∨ (x=3 ∧ y=3) ∨ (x=6 ∧ y=6) ∨ (x=9 ∧ y=9) := by
  unfold digit at hx hy hd
  unfold bit at hl
  omega

/-- A genuine growth reset with reduced units0 has leading9,
independent of the digitwise-multiple-three condition. -/
theorem zero_units_outer (y q l : Int) (hl : bit l)
    (hq : q=9) (hy : y=q-9*l) (hd : digit (q-10*l)) :
    y=9 := by
  unfold bit at hl
  unfold digit at hd
  omega

/-- A growing output has leading1. If its units are9, its next
reverse-and-add also grows, since its outer raw is10. -/
theorem leading1_units9_forces_growth (h : Int) (hh : bit h) :
    10 ≤ 1+9+h := by
  unfold bit at hh
  omega

/-- At an overlapping GG reset W=11D with true width M+2,
the new reset units are D's old units plus W's leading1 mod10. -/
theorem overflow_units (x w u : Int)
    (_hx : digit x) (hw : w%10=x)
    (hu : u=(w+1)%10) :
    (x=0 → u=1) ∧ (x=9 → u=0) := by
  unfold digit at hx
  omega

/-- Matched9 nonoverflow has top multiplier carry0.
Reflected multiplier symmetry identifies low outgoing with
the upper incoming bit. The true second pair must be (0,0),
and the next growing source raw at that pair is18. -/
theorem matched9_flat_second (x y h w : Int)
    (hx : digit x) (hy : digit y) (hh : bit h)
    (hl : digit (9+x-10*h)) (hu : digit (9+y+h))
    (hw : w=18+x+y-9*h) :
    x=0 ∧ y=0 ∧ h=0 ∧ w=18 := by
  unfold digit at hx hy hl hu
  unfold bit at hh
  omega

/-- A matched9 exterior followed by matched9 necessarily has
upper multiplication carry1, so 11D truly overflows. -/
theorem matched9_second9_overflows (c h : Int)
    (hc : bit c) (hh : bit h) (hd : digit (18+h-10*c)) :
    c=1 := by
  unfold bit at hc hh
  unfold digit at hd
  omega

/-- The global projected edge of digitwise-multiple-three resets.
a,b denote LSD reduced digits; outer_types then determines the
MS digit. A zero LSD is the asymmetric 0,9 outer type. -/
def EdgeAll (a x y b X Y : Int) : Prop :=
  EdgeFull a x y b X Y ∨
  (a=9 ∧ b=0) ∨
  (a=9 ∧ x=0 ∧ y=0 ∧ b=9 ∧ X=9 ∧ Y=9)

def allReserve (a x y : Int) : Nat :=
  if a=0 then 0 else
    if a=9 then (if x=0 ∧ y=0 then 2 else 1) else reserve a x y

theorem all_reserve_le (a x y : Int) : allReserve a x y ≤ 3 := by
  unfold allReserve
  split
  · decide
  · split
    · split <;> decide
    · exact reserve_le a x y

theorem full_heads (a x y b X Y : Int) (h : EdgeFull a x y b X Y) :
    (a=3 ∨ a=6) ∧ (b=3 ∨ b=6) := by
  unfold EdgeFull at h
  omega

theorem all_reserve_decrease (a x y b X Y : Int)
    (h : EdgeAll a x y b X Y) :
    allReserve b X Y < allReserve a x y := by
  unfold EdgeAll at h
  rcases h with h | h | h
  · obtain ⟨ha,hb⟩ := full_heads a x y b X Y h
    have ha0 : a≠0 := by omega
    have ha9 : a≠9 := by omega
    have hb0 : b≠0 := by omega
    have hb9 : b≠9 := by omega
    simpa [allReserve,ha0,ha9,hb0,hb9] using reserve_decrease a x y b X Y h
  · obtain ⟨ha,hb⟩ := h
    simp [allReserve,ha,hb] <;> split <;> decide
  · obtain ⟨ha,hx,hy,hb,hX,hY⟩ := h
    simp [allReserve,ha,hx,hy,hb,hX,hY]

theorem no_four_links_all (a x y b X Y c u v d U V b' X' Y' : Int)
    (h1 : EdgeAll a x y b X Y)
    (h2 : EdgeAll b X Y c u v)
    (h3 : EdgeAll c u v d U V)
    (h4 : EdgeAll d U V b' X' Y') : False := by
  have h := all_reserve_le a x y
  have z1 := all_reserve_decrease a x y b X Y h1
  have z2 := all_reserve_decrease b X Y c u v h2
  have z3 := all_reserve_decrease c u v d U V h3
  have z4 := all_reserve_decrease d U V b' X' Y' h4
  omega

end Fusion196.GrowthResetTernarySupport

#print axioms Fusion196.GrowthResetTernarySupport.outer_types
#print axioms Fusion196.GrowthResetTernarySupport.zero_units_outer
#print axioms Fusion196.GrowthResetTernarySupport.leading1_units9_forces_growth
#print axioms Fusion196.GrowthResetTernarySupport.overflow_units
#print axioms Fusion196.GrowthResetTernarySupport.matched9_flat_second
#print axioms Fusion196.GrowthResetTernarySupport.matched9_second9_overflows
#print axioms Fusion196.GrowthResetTernarySupport.all_reserve_decrease
#print axioms Fusion196.GrowthResetTernarySupport.no_four_links_all
