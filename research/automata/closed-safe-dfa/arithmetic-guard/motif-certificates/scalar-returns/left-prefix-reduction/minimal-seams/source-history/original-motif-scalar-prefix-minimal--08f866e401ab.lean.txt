import P196.OriginalMotifScalarPrefixStrip
import P196.OriginalMotifScalarLeftStockPositive
import P196.OriginalMotifSixTwelveAliasSeam

/-!
Full-edge scalar-prefix reduction. The supplied path retains every original
cap, center, port and gain field while its left prefix is shortened.
The final one-stock growth exception is retained, not excluded.

The three private adapters power_length, edge_scalar_target and last_decompose
are literal qualified-source copies from CycleBudget a205, TwoPrefix bad275
and SixTwelveAliasSeam c1c44 respectively. The public strip and left-stock
parents remain source-only until their separate qualification routes finish.
-/

namespace P196.OriginalMotifScalarPrefixMinimal

open Agent107.FoldedTransducer
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifSixTwelveAliasSeam
open P196.OriginalMotifScalarPrefixStrip
open P196.OriginalMotifScalarLeftStockPositive

private theorem power_length (B : List Nat) (n : Nat) :
    (motifPower B n).length = B.length * n := by
  induction n with
  | zero => simp [motifPower]
  | succ n ih =>
    simp only [motifPower, List.length_append, ih, Nat.mul_succ]
    omega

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

private theorem last_decompose (xs : List Nat) (hne : xs ≠ []) :
    xs = xs.dropLast ++ [xs.getLastD 0] := by
  have he : xs.getLastD 0 = xs.getLast hne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hne]
    rfl
  rw [he]
  exact (List.dropLast_concat_getLast hne).symm

private theorem left_length_constant
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0) :
    ∀ j, j ≤ p → (f j).left.length = (f 0).left.length := by
  intro j
  induction j with
  | zero =>
    intro hj
    rfl
  | succ j ih =>
    intro hj
    have hs := (returning_cycle_rigid_left p f e hreturn j (by omega)).1
    exact hs.trans (ih (by omega))

/-- The qualified growth-alias witness already supplies a left prefix of
length at least two. Literal returned rigidity transports that bound. -/
theorem returned_scalar_left_length_two
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∀ j, j ≤ p → 2 ≤ (f j).left.length := by
  obtain ⟨hscalar, g, hg, A, Y, k, hk, hG, hcase⟩ :=
    returned_six_twelve_growth_alias p hp f e hreturn hinitial
  have hlen := left_length_constant p f e hreturn
  have htwo : 2 ≤ (f g).left.length := by
    rcases hcase with h6 | h12
    · rw [h6.2.2.1]
      simp only [List.length_append, List.length_cons, List.length_nil,
        power_length, Nat.zero_add, Nat.add_zero, Nat.one_mul]
      omega
    · rw [h12.2.2.1]
      simp only [List.length_append, List.length_cons, List.length_nil,
        power_length, Nat.zero_add, Nat.add_zero, Nat.one_mul]
      omega
  intro j hj
  have hg0 := hlen g (by omega)
  have hj0 := hlen j hj
  omega

theorem returned_scalar_left_room
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∀ j, j ≤ p → (f j).left.dropLast ≠ [] := by
  intro j hj
  have hlen := returned_scalar_left_length_two p hp f e hreturn hinitial j hj
  apply List.length_pos_iff.mp
  rw [List.length_dropLast]
  omega

private def sameCaps (p : Nat) (f g : Nat → Frame) : Prop :=
  ∀ j, j ≤ p →
    (g j).motif = (f j).motif ∧
    (g j).right = (f j).right ∧
    (g j).center = (f j).center

private def sameEdges
    (p : Nat) (f g : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (v : ∀ j, j < p → MotifEdge (g j) (g (j+1))) : Prop :=
  ∀ j (hj : j < p),
    (v j hj).overflow = (e j hj).overflow ∧
    (v j hj).port = (e j hj).port ∧
    (v j hj).finish = (e j hj).finish ∧
    (v j hj).outMotif = (e j hj).outMotif ∧
    (v j hj).outRight = (e j hj).outRight ∧
    (v j hj).bridge = (e j hj).bridge ∧
    (v j hj).added = (e j hj).added ∧
    (v j hj).leftAdded = (e j hj).leftAdded ∧
    (v j hj).rightAdded = (e j hj).rightAdded

private def singleStockGrowth
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1))) : Prop :=
  ∃ j, ∃ hj : j < p, ∃ A Y : List Nat,
    (e j hj).overflow = 1 ∧
    (((f j).motif = [6] ∧ (f (j+1)).motif = [12] ∧
      (f j).left = (A ++ [15]) ++ [6] ∧
      (f (j+1)).left = Y ++ [12] ∧
      PairPath (initial 1) (A ++ [15]) Y
        (⟨1,1,0,5,true⟩ : State)) ∨
     ((f j).motif = [12] ∧ (f (j+1)).motif = [6] ∧
      (f j).left = (A ++ [3]) ++ [12] ∧
      (f (j+1)).left = Y ++ [6] ∧
      PairPath (initial 1) (A ++ [3]) Y
        (⟨1,0,1,4,true⟩ : State)))

private theorem bad_growth_witness
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hscalar : ∀ j, j ≤ p → (f j).motif = [6] ∨ (f j).motif = [12])
    (hLast : ∀ j, j ≤ p →
      (f j).left = (f j).left.dropLast ++ (f j).motif)
    (hRoom : ∀ j, j < p → (f j).left.dropLast ≠ [])
    (hBad : ¬ ∀ j (hj : j < p), (e j hj).overflow = 1 →
      ∃ xs : List Nat, (f j).left.dropLast = xs ++ (f j).motif) :
    singleStockGrowth p f e := by
  classical
  have hex : ∃ j, ∃ hj : j < p, (e j hj).overflow = 1 ∧
      ¬ ∃ xs : List Nat, (f j).left.dropLast = xs ++ (f j).motif := by
    apply Classical.byContradiction
    intro hn
    apply hBad
    intro j hj hG
    apply Classical.byContradiction
    intro hno
    exact hn ⟨j, hj, hG, hno⟩
  obtain ⟨j, hj, hG, hno⟩ := hex
  let X := (f j).left.dropLast
  let A := X.dropLast
  let r := X.getLastD 0
  let Y := (f (j+1)).left.dropLast
  have hX : X = A ++ [r] := last_decompose X (hRoom j hj)
  have hRigid := returning_cycle_rigid_left p f e hreturn j hj
  have localWitness : ∀ q : Nat, (q = 6 ∨ q = 12) →
      (f j).motif = [q] → singleStockGrowth p f e := by
    intro q hq hm
    have hnext := edge_scalar_target (e j hj) q hq hm
    have hr : r ≠ q := by
      intro he
      apply hno
      refine ⟨A, ?_⟩
      simpa only [hm, he] using hX
    have hInput : (f j).left = (A ++ [r]) ++ [q] := by
      calc
        (f j).left = X ++ [q] := by
          simpa only [hm] using hLast j (by omega)
        _ = (A ++ [r]) ++ [q] :=
          congrArg (fun z : List Nat => z ++ [q]) hX
    have hOutput : (f (j+1)).left = Y ++ [18-q] := by
      simpa only [hnext] using hLast (j+1) (by omega)
    have hNonempty : (f (j+1)).motif ≠ [] := by
      simp only [hnext, List.cons_ne_nil, not_false_eq_true]
    have hLeft := hRigid.2.2.1 hNonempty
    have hOutLeft : (e j hj).outLeft = (f (j+1)).left := by
      simpa only [hLeft, hRigid.2.1, motifPower, List.append_nil] using
        (e j hj).left_layout
    have hPrefix : PairPath (initial 1) ((A ++ [r]) ++ [q])
        (Y ++ [18-q]) (e j hj).port := by
      have hh := (e j hj).prefixPath
      rw [hG, hInput, hOutLeft, hOutput] at hh
      exact hh
    have hLoop : PairPath (e j hj).port [q] [18-q] (e j hj).port := by
      have hh := (e j hj).loop
      rw [hm, hRigid.2.2.2.1, hnext] at hh
      exact hh
    obtain ⟨v, hv, hTransition, hcase⟩ :=
      scalar_growth_single_stock_boundary hq hr hPrefix hLoop
    refine ⟨j, hj, A, Y, hG, ?_⟩
    rcases hcase with ⟨hq6, hr15, hv6⟩ | ⟨hq12, hr3, hv12⟩
    · left
      exact ⟨by simpa only [hq6] using hm,
        by simpa only [hq6] using hnext,
        by simpa only [hq6, hr15] using hInput,
        by simpa only [hq6] using hOutput,
        by simpa only [hr15, hv6] using hv⟩
    · right
      exact ⟨by simpa only [hq12] using hm,
        by simpa only [hq12] using hnext,
        by simpa only [hq12, hr3] using hInput,
        by simpa only [hq12] using hOutput,
        by simpa only [hr3, hv12] using hv⟩
  rcases hscalar j (by omega) with h6 | h12
  · exact localWitness 6 (Or.inl rfl) h6
  · exact localWitness 12 (Or.inr rfl) h12

private theorem reduce_prefix (L : Nat) :
    ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
      (e : ∀ j, j < p → MotifEdge (f j) (f (j+1))),
      f p = f 0 →
      ((f 0).motif = [6] ∨ (f 0).motif = [12]) →
      (f 0).left.length = L →
      ∃ (g : Nat → Frame)
        (v : ∀ j, j < p → MotifEdge (g j) (g (j+1))),
        g p = g 0 ∧ sameCaps p f g ∧
        (g 0).left.length ≤ (f 0).left.length ∧
        sameEdges p f g e v ∧ singleStockGrowth p g v := by
  classical
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro p hp f e hreturn hinitial hlen
    have hscalar :=
      (returned_six_twelve_growth_alias p hp f e hreturn hinitial).1
    have hLast := returned_scalar_left_last p hp f e hreturn hinitial
    have hRoom : ∀ j, j < p → (f j).left.dropLast ≠ [] := by
      intro j hj
      exact returned_scalar_left_room p hp f e hreturn hinitial j (by omega)
    by_cases hGrowth : ∀ j (hj : j < p), (e j hj).overflow = 1 →
        ∃ xs : List Nat, (f j).left.dropLast = xs ++ (f j).motif
    · obtain ⟨g, v, hreturnG, hform, hlt, hfields⟩ :=
        returned_scalar_prefix_strip p hp f e hreturn
          hscalar hLast hRoom hGrowth
      have hCapsG : sameCaps p f g := by
        intro j hj
        refine ⟨?_, ?_, ?_⟩ <;> rw [hform j] <;> rfl
      have hInitialG : (g 0).motif = [6] ∨ (g 0).motif = [12] := by
        rw [(hCapsG 0 (by omega)).1]
        exact hinitial
      obtain ⟨u, w, hreturnU, hCapsU, hleU, hFieldsU, hException⟩ :=
        ih (g 0).left.length (by omega) p hp g v
          hreturnG hInitialG rfl
      refine ⟨u, w, hreturnU, ?_, ?_, ?_, hException⟩
      · intro j hj
        obtain ⟨hmU, hrU, hcU⟩ := hCapsU j hj
        obtain ⟨hmG, hrG, hcG⟩ := hCapsG j hj
        exact ⟨hmU.trans hmG, hrU.trans hrG, hcU.trans hcG⟩
      · omega
      · intro j hj
        obtain ⟨hoU, hpU, hfU, hmU, hrU, hbU, haU, hlU, hrrU⟩ :=
          hFieldsU j hj
        obtain ⟨hoG, hpG, hfG, hmG, hrG, hbG, haG, hlG, hrrG⟩ :=
          hfields j hj
        exact ⟨hoU.trans hoG, hpU.trans hpG, hfU.trans hfG,
          hmU.trans hmG, hrU.trans hrG, hbU.trans hbG,
          haU.trans haG, hlU.trans hlG, hrrU.trans hrrG⟩
    · refine ⟨f, e, hreturn, ?_, Nat.le_refl _, ?_, ?_⟩
      · intro j hj
        exact ⟨rfl, rfl, rfl⟩
      · intro j hj
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact bad_growth_witness p f e hreturn
          hscalar hLast hRoom hGrowth

/-- Every supplied positive complete scalar return has a full-edge reduction
with a genuine one-stock growth seam. This preserves the entire right side
and every original edge field listed below; it does not preserve the original
numeric entry or assert that the remaining seam is impossible. -/
theorem returned_scalar_single_stock_growth_reduction
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∃ (g : Nat → Frame)
      (v : ∀ j, j < p → MotifEdge (g j) (g (j+1))),
      g p = g 0 ∧
      (∀ j, j ≤ p →
        (g j).motif = (f j).motif ∧
        (g j).right = (f j).right ∧
        (g j).center = (f j).center) ∧
      (g 0).left.length ≤ (f 0).left.length ∧
      (∀ j (hj : j < p),
        (v j hj).overflow = (e j hj).overflow ∧
        (v j hj).port = (e j hj).port ∧
        (v j hj).finish = (e j hj).finish ∧
        (v j hj).outMotif = (e j hj).outMotif ∧
        (v j hj).outRight = (e j hj).outRight ∧
        (v j hj).bridge = (e j hj).bridge ∧
        (v j hj).added = (e j hj).added ∧
        (v j hj).leftAdded = (e j hj).leftAdded ∧
        (v j hj).rightAdded = (e j hj).rightAdded) ∧
      ∃ j, ∃ hj : j < p, ∃ A Y : List Nat,
        (v j hj).overflow = 1 ∧
        (((g j).motif = [6] ∧ (g (j+1)).motif = [12] ∧
          (g j).left = (A ++ [15]) ++ [6] ∧
          (g (j+1)).left = Y ++ [12] ∧
          PairPath (initial 1) (A ++ [15]) Y
            (⟨1,1,0,5,true⟩ : State)) ∨
         ((g j).motif = [12] ∧ (g (j+1)).motif = [6] ∧
          (g j).left = (A ++ [3]) ++ [12] ∧
          (g (j+1)).left = Y ++ [6] ∧
          PairPath (initial 1) (A ++ [3]) Y
            (⟨1,0,1,4,true⟩ : State))) := by
  exact reduce_prefix (f 0).left.length p hp f e hreturn hinitial rfl

end P196.OriginalMotifScalarPrefixMinimal

#print axioms P196.OriginalMotifScalarPrefixMinimal.returned_scalar_left_length_two
#print axioms P196.OriginalMotifScalarPrefixMinimal.returned_scalar_left_room
#print axioms P196.OriginalMotifScalarPrefixMinimal.returned_scalar_single_stock_growth_reduction
