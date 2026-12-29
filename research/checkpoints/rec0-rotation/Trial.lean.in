import Cycle

/-! Test a single shortest centre. The other twenty-nine centres are
reconstructed, with an equality check before every de-framing operation
is credited. No truncation equality is used as a return. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump P8ReturnReachability

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def strip (k : Nat) (Z : List Nat) : List Nat :=
  (Z.drop (20 * k)).take (Z.length - 40 * k)

theorem strip_frame (k : Nat) (C : List Nat) : strip k (frame k C) = C := by
  have hl : (rp (tile 0) k).length = 20 * k := by
    rw [length_rp,(phase_bounds (0 : Fin 8)).2.1]
  rw [strip,frame_length,Nat.add_sub_cancel,frame,List.append_assoc,
    ← hl,List.drop_left,List.take_left]

/-- Start at F1. Transition k+1 reconstructs F(k+2). -/
def sweep (C : List Nat) : Nat → List Nat × Bool
  | 0 => (C,true)
  | k+1 =>
    let prior := sweep C k
    let Z := run prior.1 8
    let n := 1 + gain (k+1)
    let D := strip n Z
    (D,prior.2 && decide (Z = frame n D))

/-- The 30th tested edge is the original edge zero, from F30=F0 to F1. -/
def trial (C : List Nat) : Bool :=
  let r := sweep C 29
  r.2 && decide (run r.1 8 = frame 2 C)

def recovered (C : List Nat) : Nat → List Nat
  | 0 => (sweep C 29).1
  | k+1 => (sweep C k).1

theorem sweep_valid (C : List Nat) (k : Nat) (h : (sweep C k).2 = true) :
    ∀ j, j < k → run (sweep C j).1 8 = frame (1 + gain (j+1)) (sweep C (j+1)).1 := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    rw [sweep] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    intro j hj
    by_cases he : j = k
    · subst j
      exact h.2
    · exact ih h.1 j (by omega)

theorem trial_sound {C : List Nat} (ht : trial C = true) :
    InnerCycle (recovered C) := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at ht
  refine ⟨rfl,?_⟩
  intro j hj
  cases j with
  | zero => exact ht.2
  | succ j => exact sweep_valid C 29 ht.1 j (by omega)

theorem sweep_exact {F : Nat → List Nat} (hf : InnerCycle F)
    (k : Nat) (hk : k < 30) : sweep (F 1) k = (F (k+1),true) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sweep,ih (by omega)]
    simp only [hf.2 (k+1) hk,strip_frame,decide_true,Bool.and_self]

theorem trial_complete {F : Nat → List Nat} (hf : InnerCycle F) :
    trial (F 1) = true := by
  have he : run (F 0) 8 = frame 2 (F 1) := hf.2 0 (by decide)
  have hs : sweep (F 1) 29 = (F 0,true) :=
    (sweep_exact hf 29 (by decide)).trans (congrArg (fun x => (x,true)) hf.1)
  simp only [trial,hs,he,decide_true,Bool.and_self]

theorem t240_trial_iff :
    (∃ D, wordIter 240 (template 0 240 D) = template 0 243 D) ↔
    ∃ C, trial C = true := by
  rw [t240_inner_iff]
  constructor
  · rintro ⟨F,hf⟩
    exact ⟨F 1, trial_complete hf⟩
  · rintro ⟨C,hc⟩
    exact ⟨recovered C,trial_sound hc⟩

theorem trial_restrictions {C : List Nat} (ht : trial C = true) :
    Bounded C ∧ C.reverse = C ∧
    ∀ j, j ≤ 30 → (recovered C j).length = C.length + 4 * ((j+9)%10) := by
  have hf := trial_sound ht
  have hc := cycle_bounds hf 1 (by decide)
  have h8 := one_lifts 8 (by decide) _ _ (cycle_chain hf)
  exact ⟨hc.1,hc.2,chain_length h8 (by decide)⟩

end Rec0Rotation
