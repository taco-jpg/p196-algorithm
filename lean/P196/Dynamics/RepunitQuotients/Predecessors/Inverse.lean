import P196.Dynamics.RepunitQuotients.Predecessors.DigitArithmetic

/-! Every arithmetic window predecessor is included by the inverse program. -/

namespace PaperX07Predecessors

theorem mem_choices (r : Int) (hl : -9 ≤ r) (hh : r ≤ 9) : r ∈ choices := by
  apply List.mem_map.mpr
  refine ⟨(r + 9).toNat,List.mem_range.mpr (by omega),?_⟩
  omega

theorem back_step_mem (growth : Bool) (want : Int) (s : BackState)
    (r : Int) (inner : Bool) (hr : r ∈ choices)
    (hfirst : ¬ (s.past = [] ∧ r = -9))
    (hborrow : decide (-r - bit inner < 0) = s.upper)
    (hvalue : (r - bit s.lower) % 10 -
      (if growth then s.lag else (-r - bit inner) % 10) = want) :
    ⟨s.past ++ [r],negBit (r - bit s.lower),inner,(-r - bit inner) % 10⟩ ∈
      backStep growth want s := by
  unfold backStep
  apply List.mem_flatMap.mpr
  refine ⟨r,hr,List.mem_filterMap.mpr ⟨inner,?_,?_⟩⟩
  · cases inner <;> simp
  · simp [hfirst,hborrow,hvalue,negBit]

def BackPath (growth : Bool) : List Int → BackState → BackState → Prop
  | [], s, t => s = t
  | w :: ws, s, t => ∃ u, u ∈ backStep growth w s ∧ BackPath growth ws u t

theorem path_mem {growth : Bool} {ws : List Int} {s t : BackState}
    (hp : BackPath growth ws s t) (states : List BackState) (hs : s ∈ states) :
    t ∈ backRun growth ws states := by
  induction ws generalizing s states with
  | nil => change s = t at hp; simpa [backRun,←hp] using hs
  | cons w ws ih =>
    obtain ⟨u,hu,hrest⟩ := hp
    exact ih hrest (states.flatMap (backStep growth w))
      (List.mem_flatMap.mpr ⟨s,hs,hu⟩)

set_option maxHeartbeats 800000 in
/-- Completeness, with all interior borrows retained. The signed digit
calculation derives a literal path through the original inverse program. -/
theorem window_in_previous (r s : Prefix) (growth inner : Bool)
    (hr : Valid r) (hw : WindowStep r s growth inner) :
    r ∈ previous s growth := by
  rcases hr with ⟨hr0l,hr0h,hr1l,hr1h,hr2l,hr2h,hr3l,hr3h⟩
  rcases hw with ⟨hg0,hg1,hs⟩
  let l1 := negBit (r.r0 - 1)
  let l2 := negBit (r.r1 - bit l1)
  let l3 := negBit (r.r2 - bit l2)
  let l4 := negBit (r.r3 - bit l3)
  let u3 := negBit (-r.r3 - bit inner)
  let u2 := negBit (-r.r2 - bit u3)
  let u1 := negBit (-r.r1 - bit u2)
  let u0 := negBit (-r.r0 - bit u1)
  have bl1 := bit_bounds l1
  have bl2 := bit_bounds l2
  have bl3 := bit_bounds l3
  have bu3 := bit_bounds u3
  have bu2 := bit_bounds u2
  have bu1 := bit_bounds u1
  have bi := bit_bounds inner
  have hlow0 := borrow_digit (r.r0 - 1) (by omega) (by omega)
  have hlow1 := borrow_digit (r.r1 - bit l1) (by omega) (by omega)
  have hlow2 := borrow_digit (r.r2 - bit l2) (by omega) (by omega)
  have hlow3 := borrow_digit (r.r3 - bit l3) (by omega) (by omega)
  have hhigh0 := borrow_digit (-r.r0 - bit u1) (by omega) (by omega)
  have hhigh1 := borrow_digit (-r.r1 - bit u2) (by omega) (by omega)
  have hhigh2 := borrow_digit (-r.r2 - bit u3) (by omega) (by omega)
  have hhigh3 := borrow_digit (-r.r3 - bit inner) (by omega) (by omega)
  have hlo := low_block_balance r l1 l2 l3 l4 hlow0 hlow1 hlow2 hlow3
  have hhi := high_block_balance r inner growth u0 u1 u2 u3 hg0 hg1
    hhigh0 hhigh1 hhigh2 hhigh3
  let a0 := (r.r0 - 1) % 10
  let a1 := (r.r1 - bit l1) % 10
  let a2 := (r.r2 - bit l2) % 10
  let a3 := (r.r3 - bit l3) % 10
  let b0 := (-r.r0 - bit u1) % 10
  let b1 := (-r.r1 - bit u2) % 10
  let b2 := (-r.r2 - bit u3) % 10
  let b3 := (-r.r3 - bit inner) % 10
  have hsform : s =
      ⟨a0 - (if growth then 8 else b0),
       a1 - (if growth then b0 else b1),
       a2 - (if growth then b1 else b2),
       a3 - (if growth then b2 else b3)⟩ := by
    rw [hs,hlo,hhi.2]
    exact packed_digits a0 a1 a2 a3 b0 b1 b2 b3 growth
      (digit_bounds _) (digit_bounds _) (digit_bounds _) (digit_bounds _)
      (digit_bounds _) (digit_bounds _) (digit_bounds _) (digit_bounds _)
  let z0 : BackState := ⟨[],true,growth,8⟩
  let z1 : BackState := ⟨[r.r0],l1,u1,b0⟩
  let z2 : BackState := ⟨[r.r0,r.r1],l2,u2,b1⟩
  let z3 : BackState := ⟨[r.r0,r.r1,r.r2],l3,u3,b2⟩
  let z4 : BackState := ⟨[r.r0,r.r1,r.r2,r.r3],l4,inner,b3⟩
  have h01 : z1 ∈ backStep growth s.r0 z0 := by
    have hv := congrArg Prefix.r0 hsform
    dsimp only at hv
    have hfirst : ¬ (z0.past = [] ∧ r.r0 = -9) := by
      intro he
      omega
    have he := back_step_mem growth s.r0 z0 r.r0 u1
      (mem_choices _ (by omega) hr0h) hfirst hhi.1
      (by simpa [z0,bit,a0,b0] using hv.symm)
    simpa [z0,z1,l1,bit] using he
  have h12 : z2 ∈ backStep growth s.r1 z1 := by
    have hv := congrArg Prefix.r1 hsform
    dsimp only at hv
    have he := back_step_mem growth s.r1 z1 r.r1 u2
      (mem_choices _ hr1l hr1h) (by simp [z1]) rfl
      (by simpa [z1,a1,b1] using hv.symm)
    simpa [z1,z2,l2] using he
  have h23 : z3 ∈ backStep growth s.r2 z2 := by
    have hv := congrArg Prefix.r2 hsform
    dsimp only at hv
    have he := back_step_mem growth s.r2 z2 r.r2 u3
      (mem_choices _ hr2l hr2h) (by simp [z2]) rfl
      (by simpa [z2,a2,b2] using hv.symm)
    simpa [z2,z3,l3] using he
  have h34 : z4 ∈ backStep growth s.r3 z3 := by
    have hv := congrArg Prefix.r3 hsform
    dsimp only at hv
    have he := back_step_mem growth s.r3 z3 r.r3 inner
      (mem_choices _ hr3l hr3h) (by simp [z3]) rfl
      (by simpa [z3,a3,b3] using hv.symm)
    simpa [z3,z4,l4] using he
  have hp : BackPath growth s.toList z0 z4 :=
    ⟨z1,h01,z2,h12,z3,h23,z4,h34,rfl⟩
  have hmem := path_mem hp [z0] (by simp)
  apply List.mem_filterMap.mpr
  refine ⟨z4,hmem,?_⟩
  cases r
  rfl

theorem mem_erase_loop (r : Prefix) (xs ys : List Prefix) :
    r ∈ List.eraseDups.loop xs ys ↔ r ∈ xs ∨ r ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [List.eraseDups.loop]
  | cons x xs ih =>
    simp only [List.eraseDups.loop]
    cases he : ys.elem x with
    | false =>
      rw [ih]
      simp [or_assoc,or_comm,or_left_comm]
    | true =>
      rw [ih]
      have hx : x ∈ ys := List.mem_of_elem_eq_true he
      by_cases hr : r = x
      · subst r; simp [hx]
      · simp [hr]

theorem mem_erase (r : Prefix) (xs : List Prefix) : r ∈ xs.eraseDups ↔ r ∈ xs := by
  simpa [List.eraseDups] using mem_erase_loop r xs []

theorem precedes_in_previous_layer (r s : Prefix) (h : Precedes r s) :
    r ∈ previousLayer [s] := by
  obtain ⟨hr,g,b,hw⟩ := h
  have hm := window_in_previous r s g b hr hw
  simp only [previousLayer,mem_erase,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.mem_append]
  cases g with
  | false => exact Or.inl hm
  | true => exact Or.inr hm

end PaperX07Predecessors
