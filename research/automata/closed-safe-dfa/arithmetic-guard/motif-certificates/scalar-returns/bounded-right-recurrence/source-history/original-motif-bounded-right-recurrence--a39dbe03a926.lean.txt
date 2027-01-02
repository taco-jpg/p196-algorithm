import P196.OriginalMotifCycleBudget
import P196.OriginalMotifCarryBudget

/-!
Finite recurrence for an infinite path of unchanged original MotifEdges.

Only the original right-cap lengths are assumed uniformly bounded.
The existing edge_left_budget bounds every original left length by its
initial value, and edge_motif_length fixes the motif length. Every source
coefficient is at most 18 by its actual Transition; each present true center
is at most 18 by the actual Terminal. A finite catalogue therefore contains
the complete original Frames, including their caps and true centers.

The pigeonhole step invokes the qualified fin_injective_le theorem.
Its finite-slot argument adapts the private finite_catalogue_repeat in
qualified CarrySwitchOriginalFiniteRenewal, without invoking or reproving
profile renewal. The scalar-target adapter is literal from qualified
OriginalMotifScalarCoreProjection a13683877d76d078765c370739905086a4bf05af.

The selected positive return uses the original edges themselves. No
deterministic continuation, scalar-core projection, safety, actual196
attachment, bounded-cap conclusion, or growth-budget proof is asserted.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifBoundedRightRecurrence

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

universe u

private theorem path_input_bound {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    ∀ q : Nat, q ∈ xs → q ≤ 18 := by
  induction hp with
  | nil s =>
      intro q hq
      cases hq
  | @cons s t u r xs ys he ht ih =>
      intro q hq
      rcases List.mem_cons.mp hq with hqr | hqr
      · subst q
        exact he.1
      · exact ih q hqr

private theorem edge_center_bound {a b : Frame} (e : MotifEdge a b)
    (c : Nat) (hc : a.center = some c) : c ≤ 18 := by
  have ht := e.terminal.2
  rw [hc] at ht
  exact ht.1

/-- A finite overapproximating catalogue, never evaluated by this proof. -/
private def boundedWords : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [] :: (List.range 19).flatMap
      (fun q => (boundedWords n).map (fun xs => q :: xs))

private theorem mem_boundedWords (n : Nat) (xs : List Nat)
    (hlen : xs.length ≤ n)
    (hbound : ∀ q : Nat, q ∈ xs → q ≤ 18) :
    xs ∈ boundedWords n := by
  induction n generalizing xs with
  | zero =>
      have hz : xs.length = 0 := by omega
      have hx : xs = [] := List.length_eq_zero.mp hz
      rw [hx]
      exact List.mem_cons_self
  | succ n ih =>
      cases xs with
      | nil => exact List.mem_cons_self
      | cons q xs =>
          change q :: xs ∈ [] :: (List.range 19).flatMap
            (fun r => (boundedWords n).map (fun ys => r :: ys))
          refine List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨q, ?_, ?_⟩)
          · apply List.mem_range.mpr
            have hq := hbound q List.mem_cons_self
            omega
          · refine List.mem_map.mpr ⟨xs, ?_, rfl⟩
            apply ih xs
            · simp only [List.length_cons] at hlen
              omega
            · intro r hr
              exact hbound r (List.mem_cons_of_mem q hr)

private def centers : List (Option Nat) :=
  none :: (List.range 19).map some

private theorem mem_centers (c : Option Nat)
    (hbound : ∀ q : Nat, c = some q → q ≤ 18) :
    c ∈ centers := by
  change c ∈ none :: (List.range 19).map some
  cases c with
  | none => exact List.mem_cons_self
  | some c =>
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, ?_, rfl⟩)
      apply List.mem_range.mpr
      have hc := hbound c rfl
      omega

private def frameCatalogue (L M R : Nat) : List Frame :=
  (boundedWords L).flatMap (fun left =>
    (boundedWords M).flatMap (fun motif =>
      (boundedWords R).flatMap (fun right =>
        centers.map (fun center => (⟨left, motif, right, center⟩ : Frame)))))

private theorem mem_frameCatalogue (a : Frame) (L M R : Nat)
    (hleft : a.left.length ≤ L)
    (hmotif : a.motif.length ≤ M)
    (hright : a.right.length ≤ R)
    (hleftBound : ∀ q : Nat, q ∈ a.left → q ≤ 18)
    (hmotifBound : ∀ q : Nat, q ∈ a.motif → q ≤ 18)
    (hrightBound : ∀ q : Nat, q ∈ a.right → q ≤ 18)
    (hcenterBound : ∀ q : Nat, a.center = some q → q ≤ 18) :
    a ∈ frameCatalogue L M R := by
  unfold frameCatalogue
  refine List.mem_flatMap.mpr
    ⟨a.left, mem_boundedWords L a.left hleft hleftBound, ?_⟩
  refine List.mem_flatMap.mpr
    ⟨a.motif, mem_boundedWords M a.motif hmotif hmotifBound, ?_⟩
  refine List.mem_flatMap.mpr
    ⟨a.right, mem_boundedWords R a.right hright hrightBound, ?_⟩
  refine List.mem_map.mpr ⟨a.center, mem_centers a.center hcenterBound, ?_⟩
  cases a
  rfl

/-- The accepted finite-injection bound is the only pigeonhole supplier.
Unlike profile renewal, the sequence need not be an iterate of a function. -/
private theorem finite_sequence_repeat {α : Type u}
    (f : Nat → α) (xs : List α) (hMem : ∀ j : Nat, f j ∈ xs) :
    ∃ a b : Nat, a < b ∧ f a = f b := by
  classical
  have hIndex (j : Fin (xs.length+1)) :
      ∃ i : Fin xs.length, xs.get i = f j.val :=
    List.mem_iff_get.mp (hMem j.val)
  let slot : Fin (xs.length+1) → Fin xs.length :=
    fun j => Classical.choose (hIndex j)
  have hSlot (j : Fin (xs.length+1)) :
      xs.get (slot j) = f j.val :=
    Classical.choose_spec (hIndex j)
  have hRepeat :
      ∃ a b : Fin (xs.length+1), a.val < b.val ∧ f a.val = f b.val := by
    apply Classical.byContradiction
    intro hNo
    have hInjective : ∀ a b, slot a = slot b → a = b := by
      intro a b hab
      have hEqual : f a.val = f b.val :=
        (hSlot a).symm.trans ((congrArg (fun i => xs.get i) hab).trans (hSlot b))
      by_cases hlt : a.val < b.val
      · exact False.elim (hNo ⟨a,b,hlt,hEqual⟩)
      · by_cases hgt : b.val < a.val
        · exact False.elim (hNo ⟨b,a,hgt,hEqual.symm⟩)
        · apply Fin.ext
          omega
    have hBound := fin_injective_le
      (xs.length+1) xs.length slot hInjective
    omega
  obtain ⟨a,b,hab,hEqual⟩ := hRepeat
  exact ⟨a.val,b.val,hab,hEqual⟩

/-- Every tail of a complete original path with uniformly bounded right caps
contains a positive full Frame return. The left cap, motif, right cap and
true center all return literally. No scalar or safety premise is needed. -/
theorem bounded_right_path_return
    (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (B : Nat) (hRight : ∀ j : Nat, (f j).right.length ≤ B)
    (T : Nat) :
    ∃ a p : Nat, T ≤ a ∧ 0 < p ∧ f (a+p) = f a := by
  have hLeft : ∀ j : Nat, (f j).left.length ≤ (f 0).left.length := by
    intro j
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
        have hb := edge_left_budget (e j)
        omega
  have hMotif : ∀ j : Nat, (f j).motif.length = (f 0).motif.length := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact (edge_motif_length (e j)).trans ih
  let frames := frameCatalogue (f 0).left.length (f 0).motif.length B
  have hMem : ∀ j : Nat, f j ∈ frames := by
    intro j
    exact mem_frameCatalogue (f j) _ _ _
      (hLeft j) (Nat.le_of_eq (hMotif j)) (hRight j)
      (path_input_bound (e j).prefixPath)
      (path_input_bound (e j).loop)
      (path_input_bound (e j).suffix)
      (edge_center_bound (e j))
  obtain ⟨u,v,huv,heq⟩ :=
    finite_sequence_repeat (fun j => f (T+j)) frames (fun j => hMem (T+j))
  refine ⟨T+u,v-u,by omega,by omega,?_⟩
  have hsum : T+u+(v-u) = T+v := by omega
  rw [hsum]
  exact heq.symm

private theorem edge_scalar_target {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    b.motif = [18 - q] := by
  have hl := edge_motif_length e
  rw [hm] at hl
  change b.motif.length = 1 at hl
  have hnot : (9 : Nat) ∉ a.motif := by
    rw [hm]
    rcases hq with rfl | rfl <;> simp
  have hmass := motif_edge_charge_no_nine e hnot
  cases hb : b.motif with
  | nil =>
    simp only [hb, List.length_nil] at hl
    omega
  | cons r rs =>
    have hrs : rs = [] := List.length_eq_zero.mp (by
      simp only [hb, List.length_cons] at hl
      omega)
    rw [hm, hb, hrs] at hmass
    rcases hq with rfl | rfl
    · change r + 0 + 9 * 0 = 2 * (6 + 0) at hmass
      have hr : r = 12 := by omega
      simp only [hb, hrs, hr]
    · change r + 0 + 9 * 2 = 2 * (12 + 0) at hmass
      have hr : r = 6 := by omega
      simp only [hb, hrs, hr]

/-- A bounded infinite original scalar6/12 path supplies an actual positive
returned segment after any threshold. The finite edge family below is
definitionally the selected original family, retaining all twenty fields. -/
theorem infinite_scalar_bounded_right_full_return
    (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (B : Nat) (hRight : ∀ j : Nat, (f j).right.length ≤ B)
    (T : Nat) :
    ∃ a p : Nat, T ≤ a ∧ 0 < p ∧
      let g : Nat → Frame := fun j => f (a+j)
      let v : ∀ j, j < p → MotifEdge (g j) (g (j+1)) :=
        fun j _ => e (a+j)
      g p = g 0 ∧
      ((g 0).motif = [6] ∨ (g 0).motif = [12]) ∧
      (∀ j (hj : j < p), v j hj = e (a+j)) := by
  have hScalar : ∀ j : Nat, (f j).motif = [6] ∨ (f j).motif = [12] := by
    intro j
    induction j with
    | zero => exact hinitial
    | succ j ih =>
        rcases ih with h6 | h12
        · exact Or.inr (edge_scalar_target (e j) 6 (Or.inl rfl) h6)
        · exact Or.inl (edge_scalar_target (e j) 12 (Or.inr rfl) h12)
  obtain ⟨a,p,hT,hp,hReturn⟩ := bounded_right_path_return f e B hRight T
  refine ⟨a,p,hT,hp,?_⟩
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.add_zero] using hReturn
  · simpa only [Nat.add_zero] using hScalar a
  · intro j hj
    rfl


/-- Cofinal visits to a bounded original right-cap region suffice.
The intermediate phases need not satisfy the bound. Equal selected Frames
still delimit one contiguous segment of the original complete edge path. -/
theorem cofinal_bounded_right_path_return
    (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (B : Nat)
    (hVisits : ∀ T : Nat, ∃ j : Nat,
      T ≤ j ∧ (f j).right.length ≤ B)
    (T : Nat) :
    ∃ a p : Nat, T ≤ a ∧ 0 < p ∧ f (a+p) = f a := by
  classical
  let visit : Nat → Nat :=
    Nat.rec (Classical.choose (hVisits T))
      (fun _ j => Classical.choose (hVisits (j+1)))
  have hStep (n : Nat) : visit n < visit (n+1) := by
    have hn : visit n + 1 ≤ visit (n+1) :=
      (Classical.choose_spec (hVisits (visit n+1))).1
    omega
  have hAbove : ∀ n : Nat, T ≤ visit n := by
    intro n
    induction n with
    | zero => exact (Classical.choose_spec (hVisits T)).1
    | succ n ih =>
        have hn := hStep n
        omega
  have hVisitBound : ∀ n : Nat, (f (visit n)).right.length ≤ B := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hVisits T)).2
    | succ n => exact (Classical.choose_spec (hVisits (visit n+1))).2
  have hIncreasing : ∀ m n : Nat, n < m → visit n < visit m := by
    intro m
    induction m with
    | zero =>
        intro n hn
        omega
    | succ m ih =>
        intro n hn
        by_cases heq : n = m
        · subst n
          exact hStep m
        · have hnm : n < m := by omega
          have hi := ih n hnm
          have hs := hStep m
          omega
  have hLeft : ∀ j : Nat, (f j).left.length ≤ (f 0).left.length := by
    intro j
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
        have hb := edge_left_budget (e j)
        omega
  have hMotif : ∀ j : Nat, (f j).motif.length = (f 0).motif.length := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact (edge_motif_length (e j)).trans ih
  let frames := frameCatalogue (f 0).left.length (f 0).motif.length B
  have hMem : ∀ n : Nat, f (visit n) ∈ frames := by
    intro n
    exact mem_frameCatalogue (f (visit n)) _ _ _
      (hLeft (visit n)) (Nat.le_of_eq (hMotif (visit n))) (hVisitBound n)
      (path_input_bound (e (visit n)).prefixPath)
      (path_input_bound (e (visit n)).loop)
      (path_input_bound (e (visit n)).suffix)
      (edge_center_bound (e (visit n)))
  obtain ⟨u,v,huv,heq⟩ :=
    finite_sequence_repeat (fun n => f (visit n)) frames hMem
  have hOrdered := hIncreasing v u huv
  refine ⟨visit u,visit v-visit u,hAbove u,by omega,?_⟩
  have hsum : visit u + (visit v-visit u) = visit v := by omega
  rw [hsum]
  exact heq.symm

#print axioms bounded_right_path_return
#print axioms infinite_scalar_bounded_right_full_return
#print axioms cofinal_bounded_right_path_return

end P196.OriginalMotifBoundedRightRecurrence
