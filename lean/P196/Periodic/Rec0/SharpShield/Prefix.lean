import P196.Periodic.Rec0.UniversalPump.Iteration
import P196.Bands.MovingWall.NineWireCore

/-! A finite protected prefix is sound for every bounded central word.
Both possible inward high carries are retained. Canonical normalization,
the overflow digit, and the complete mirrored output are included. -/
namespace P8SharpShield
open Agent120.Neutral LatticeBand P8UniversalPump

def frame (p C : List Nat) : List Nat := p ++ C ++ p.reverse

def highDigits (p : List Nat) (h : Nat) : List Nat := (norm 10 p.reverse h).1
def gamma (p : List Nat) (h : Nat) : Nat := (norm 10 p.reverse h).2
def alignedHigh (p : List Nat) (h : Nat) : List Nat :=
  if gamma p h = 0 then highDigits p h else (highDigits p h).tail ++ [1]
def branchPrefix (p : List Nat) (h : Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 p 0).1 (alignedHigh p h).reverse

def PrefixStep (p q : List Nat) : Prop :=
  (∀ v ∈ p, v ≤ 18) ∧ p ≠ [] ∧
    ∀ h : Fin 2,
      (gamma p h.val = 0 → (highDigits p h.val).getLast? ≠ some 0) ∧
      q.IsPrefix (branchPrefix p h.val)

theorem pairs_frame (A D H : List Nat) (hlen : A.length = H.length) :
    pairs (A ++ D ++ H) = frame (List.zipWith (· + ·) A H.reverse) (pairs D) := by
  simpa only [rp_zero, List.append_nil, List.nil_append, List.zipWith,
    List.reverse_nil, frame] using
    pairs_outer_repetitions A [] D [] H 0 hlen rfl

theorem wordStep_bounded (P : List Nat) : ∀ v ∈ wordStep P, v ≤ 18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have := (MovingWall.NineWire.digits_canonical 10 (by decide) (val 10 P)).1 v hv
    omega
  · intro v hv
    have := (MovingWall.NineWire.digits_canonical 10 (by decide) (val 10 P)).1 v (List.mem_reverse.mp hv)
    omega

theorem frame_inner_bound (p D : List Nat) (h : ∀ v ∈ frame p D, v ≤ 18) :
    ∀ v ∈ D, v ≤ 18 := by
  intro v hv
  exact h v (by simp [frame, hv])

theorem frame_shrink (p q D : List Nat) (hqp : q.IsPrefix p) :
    ∃ E, frame p D = frame q E := by
  obtain ⟨r, hr⟩ := hqp
  refine ⟨r ++ D ++ r.reverse, ?_⟩
  rw [← hr]
  simp only [frame, List.reverse_append, List.append_assoc]

/-- The complete daughter at the actual inward high carry. -/
theorem branch_factorization (p C : List Nat)
    (hp : ∀ v ∈ p, v ≤ 18) (hne : p ≠ [])
    (hC : ∀ v ∈ C, v ≤ 18)
    (hlast : ∀ h : Fin 2,
      gamma p h.val = 0 → (highDigits p h.val).getLast? ≠ some 0) :
    ∃ h : Fin 2, ∃ D,
      wordStep (frame p C) = frame (branchPrefix p h.val) D := by
  let A := (norm 10 p 0).1
  let c := (norm 10 p 0).2
  let D := (norm 10 C c).1
  let u := (norm 10 C c).2
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) p 0 hp (by decide)
  have hu : u ≤ 1 := norm_carry_le_one 10 (by decide) C c hC hc
  let h : Fin 2 := ⟨u, by omega⟩
  let H := highDigits p u
  let g := gamma p u
  have hg : g ≤ 1 := norm_carry_le_one 10 (by decide) p.reverse u
    (fun v hv => hp v (List.mem_reverse.mp hv)) hu
  have hn : norm 10 (frame p C) 0 = (A ++ D ++ H, g) := by
    simp only [frame, norm_append, A, D, H, g, highDigits, gamma, c, u]
  have hHlen : H.length = p.length := by
    simp only [H, highDigits, norm_length, List.length_reverse]
  have hAlen : A.length = p.length := norm_length 10 p 0
  have hHne : H ≠ [] := by
    intro he
    have : p.length = 0 := by simpa [he] using hHlen.symm
    exact hne (List.length_eq_zero_iff.mp this)
  have hcanonical : g = 0 → (A ++ D ++ H).getLast? ≠ some 0 := by
    intro hg0
    have hh := hlast h hg0
    change H.getLast? ≠ some 0 at hh
    cases he : H.getLast? with
    | none => exact False.elim (hHne (List.getLast?_eq_none_iff.mp he))
    | some a => simpa only [List.getLast?_append, he, Option.some_or] using hh
  have hd := digits_of_norm 10 (by decide) (frame p C) (A ++ D ++ H) g hn hg hcanonical
  refine ⟨h, ?_⟩
  by_cases hg0 : g = 0
  · refine ⟨pairs D, ?_⟩
    unfold wordStep
    rw [hd, if_pos hg0, pairs_frame A D H (hAlen.trans hHlen.symm)]
    simp only [branchPrefix, alignedHigh, show gamma p h.val = g from rfl,
      if_pos hg0, show highDigits p h.val = H from rfl, A]
  · have hg1 : g = 1 := by omega
    cases hHeq : H with
    | nil => exact False.elim (hHne hHeq)
    | cons a R =>
      have hlen : A.length = (R ++ [1]).length := by
        simp only [hHeq, List.length_cons] at hHlen
        simp only [List.length_append, List.length_singleton]
        omega
      refine ⟨pairs (D ++ [a]), ?_⟩
      unfold wordStep
      rw [hd, if_neg hg0, hHeq]
      have heq : (A ++ D ++ a :: R) ++ [1] = A ++ (D ++ [a]) ++ (R ++ [1]) := by
        simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
      rw [heq, pairs_frame A (D ++ [a]) (R ++ [1]) hlen]
      have hb : branchPrefix p h.val = List.zipWith (· + ·) A (R ++ [1]).reverse := by
        simp only [branchPrefix, alignedHigh, show gamma p h.val = g from rfl,
          if_neg hg0, show highDigits p h.val = H from rfl, hHeq, List.tail_cons, A]
      rw [hb]

/-- The two-inlet finite predicate implies a full ordinary raw-word step for
every bounded centre, including nonsymmetric or empty centres. -/
theorem prefixStep_sound (p q C : List Nat) (hs : PrefixStep p q)
    (hC : ∀ v ∈ C, v ≤ 18) :
    ∃ D, (∀ v ∈ D, v ≤ 18) ∧ wordStep (frame p C) = frame q D := by
  obtain ⟨h, E, he⟩ := branch_factorization p C hs.1 hs.2.1 hC
    (fun h => (hs.2.2 h).1)
  obtain ⟨D, hD⟩ := frame_shrink (branchPrefix p h.val) q E (hs.2.2 h).2
  have hout := he.trans hD
  exact ⟨D, frame_inner_bound q D (by rw [← hout]; exact wordStep_bounded _), hout⟩

end P8SharpShield
