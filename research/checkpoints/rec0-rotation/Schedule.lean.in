import Peak

/-! A complete return is equivalent to a closed chain with a fixed
eight-step schedule. Only three edges ask for a net extra pair of tiles. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump P8ReturnReachability

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def gain (j : Nat) : Nat := if j % 10 = 0 then 1 else 0

def count (j : Nat) : Nat := 8 * j + (j + 9) / 10

theorem count_step (j : Nat) : count (j + 1) = count j + (8 + gain j) := by
  unfold gain count
  split <;> omega

/-- Every physical edge resets the input reserve to q. The terminal
centre is required to be the literal starting list. -/
def Chain (q N : Nat) (F : Nat → List Nat) : Prop :=
  F N = F 0 ∧ (∀ j, j ≤ N → Bounded (F j)) ∧
    ∀ j, j < N → wordIter 8 (template 0 q (F j)) =
      template 0 (q + gain j) (F (j + 1))

theorem fixed_edge (j : Nat) {X : List Nat} (h : Bounded X) (Y : List Nat) :
    wordIter 8 (template 0 8 X) = template 0 (8 + gain j) Y ↔
    cut 1 X = frame (8 + gain j) Y := by
  have he : wordIter 8 (template 0 8 X) = template 0 0 (cut 1 X) :=
    cut_template 1 0 h
  have ht : template 0 (8 + gain j) Y = template 0 0 (frame (8 + gain j) Y) := by
    simpa only [Nat.zero_add] using template_add_core 0 0 (8 + gain j) Y
  rw [he,ht]
  exact ⟨template_injective_core 0 0, congrArg (template 0 0)⟩

/-- The prescribed schedule is forced by taking exactly the guaranteed
number of whole tiles. The residual may itself contain additional tiles. -/
theorem extract_schedule {D : List Nat} {N : Nat} (h : Bounded D)
    (hp : Peak N D) (hr : cut N D = frame (count N) D) :
    ∃ F, F 0 = D ∧ Chain 8 N F ∧
      ∀ j, j ≤ N → cut j D = frame (count j) (F j) := by
  have ex : ∀ j, ∃ X, j ≤ N → cut j D = frame (count j) X := by
    intro j
    by_cases hj : j ≤ N
    · obtain ⟨k,E,he,_,_,hk⟩ := hp j hj
      have hc : count j ≤ k := by unfold count; omega
      exact ⟨frame (k - count j) E, fun _ => by
        rw [← frame_add, show count j + (k - count j) = k by omega, he]⟩
    · exact ⟨[], fun he => (hj he).elim⟩
  let F := fun j => Classical.choose (ex j)
  have hf : ∀ j, j ≤ N → cut j D = frame (count j) (F j) :=
    fun j => Classical.choose_spec (ex j)
  have f0 : F 0 = D := by
    have hz : D = frame 0 (F 0) := hf 0 (Nat.zero_le _)
    exact (hz.trans (frame_zero _)).symm
  have fb : ∀ j, j ≤ N → Bounded (F j) :=
    fun j hj => frame_inner (hf j hj) (cut_bounded j h)
  have fn := frame_cancel (count N) ((hf N (Nat.le_refl _)).symm.trans hr)
  refine ⟨F,f0,⟨fn.trans f0.symm,fb,?_⟩,hf⟩
  intro j hj
  apply (fixed_edge j (fb j (by omega)) _).mpr
  have hs := hf (j + 1) hj
  rw [cut_add j 1 h, hf j (by omega), cut_frame 1 _ (fb j (by omega)),
      count_step, frame_add] at hs
  exact frame_cancel _ hs

/-- In the other direction, no maximality premise is needed. -/
theorem fold_chain {F : Nat → List Nat} {N : Nat} (hf : Chain 8 N F)
    (j : Nat) (hj : j ≤ N) : cut j (F 0) = frame (count j) (F j) := by
  induction j with
  | zero => exact (frame_zero _).symm
  | succ j ih =>
    have hj' : j ≤ N := by omega
    have hb := hf.2.1 j hj'
    have hs := (fixed_edge j hb _).mp (hf.2.2 j hj)
    rw [cut_add j 1 (hf.2.1 0 (Nat.zero_le _)), ih hj', cut_frame 1 _ hb,
      hs, ← frame_add, count_step]

/-- There is one free length. At cuts 1, 11 and 21 it is the minimal
length, and at cuts 0, 10, 20 and 30 it is larger by exactly 36. -/
theorem chain_length {F : Nat → List Nat} {N : Nat} (hf : Chain 8 N F)
    (hN : 0 < N) (j : Nat) (hj : j ≤ N) :
    (F j).length = (F 1).length + 4 * ((j + 9) % 10) := by
  have a := congrArg List.length (fold_chain hf 1 hN)
  have b := congrArg List.length (fold_chain hf j hj)
  rw [cut_length, frame_length, count] at a b
  omega

/-- The 240-step raw target is equivalent to a chain of 30 complete
physical edges. No terminal raw return is assumed on the right. -/
theorem t240_chain_iff :
    (∃ C, wordIter 240 (template 0 240 C) = template 0 243 C) ↔
    ∃ F, Primitive (F 0) ∧ Chain 8 30 F := by
  constructor
  · intro hex
    obtain ⟨D,h,_,hp,hpeak,hd,_⟩ := t240_peak_iff.mp hex
    have hc : cut 30 D = frame (count 30) D :=
      reference_core_return 0 240 240 3 D h (phaseIter_period 0 _ (by decide))
        (by decide) hd
    obtain ⟨F,fe,hf,_⟩ := extract_schedule h hpeak hc
    exact ⟨F, fe.symm ▸ hp, hf⟩
  · rintro ⟨F,_,hf⟩
    have h := fold_chain hf 30 (by decide)
    rw [hf.1] at h
    exact ⟨F 0, core_return_all_widths 0 240 3 (F 0)
      (hf.2.1 0 (by decide)) (phaseIter_period 0 _ (by decide)) h 240 (by decide)⟩

/-- Any supplied chain suffices by the original ordinary-orbit theorem.
The primitive-source filter may be omitted when accepting a witness. -/
theorem chain_lychrel {F : Nat → List Nat} (hf : Chain 8 30 F) :
    0 < val 10 (template 0 240 (F 0)) ∧
      Lychrel 10 (val 10 (template 0 240 (F 0))) := by
  have h := fold_chain hf 30 (by decide)
  rw [hf.1] at h
  have hb := hf.2.1 0 (by decide)
  have ph := phaseIter_period (0 : Fin 8) 240 (by decide)
  exact reference_return_lychrel 0 240 240 3 _ hb (by decide) ph (by decide)
    (core_return_all_widths 0 240 3 _ hb ph h 240 (by decide))

end Rec0Rotation
