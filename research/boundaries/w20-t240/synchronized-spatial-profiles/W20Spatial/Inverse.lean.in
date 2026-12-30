import W20Spatial.Trace

/-!
A proposed pair of vertical profiles determines at most one column.
In a moving step the low digit is fixed even before the target is known.
Three backwards steps therefore suffice, including at the cyclic seam.
All reconstructed entries still have to pass the original local tests.
-/
namespace W20Spatial
open W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

def back (t : Nat) (p q : Port) (y : Nat) : Nat :=
  if advance t = 1 then p.delay + 10*q.lo - p.lo
  else if clock t = 0 then (y + 10*q.lo + 10*p.hi - p.lo - q.hi) / 2
  else y + 10*q.lo - p.lo - p.delay

theorem back_step (t : Nat) (p q : Port) (x y : Nat) (hs : Step t p x y q) :
    back t p q y = x := by
  obtain ⟨_,_,_,hl,hh,he,_⟩ := hs
  unfold Emit at he
  unfold back
  by_cases ha : advance t = 1
  · have hg : clock t ≠ 0 := by unfold clock advance at *; split at ha <;> split <;> omega
    simp only [ha,hg,↓reduceIte] at he ⊢
    omega
  by_cases hg : clock t = 0 <;> simp only [ha,hg,↓reduceIte] at he ⊢ <;> omega

def recover (p q : Profile) : Nat → Column
  | 0 => fun i => back i.val (p i) (q i) 0
  | n+1 => fun i => back i.val (p i) (q i) (recover p q n (tick i))

def gap (i : Time) : Nat := (4 - i.val % 4) % 4

private theorem recover_eq (p q : Profile) (x : Column) (h : Link p x q)
    (n : Nat) (i : Time) (hi : gap i ≤ n) : recover p q n i = x i := by
  induction n generalizing i with
  | zero =>
    have hm : advance i.val = 1 := by
      unfold gap at hi
      unfold advance
      split <;> omega
    have ha := back_step _ _ _ _ _ (h i)
    simpa only [recover,back,hm,↓reduceIte] using ha
  | succ n ih =>
    by_cases hm : advance i.val = 1
    · have ha := back_step _ _ _ _ _ (h i)
      simpa only [recover,back,hm,↓reduceIte] using ha
    · have ht : gap (tick i) ≤ n := by
        unfold gap at *
        unfold advance at hm
        dsimp only [tick]
        split at hm <;> omega
      simp only [recover,ih _ ht]
      exact back_step _ _ _ _ _ (h i)

def rebuild (p q : Profile) : Column := recover p q 3

theorem rebuild_eq (p q : Profile) (x : Column) (h : Link p x q) : rebuild p q = x := by
  funext i
  exact recover_eq p q x h 3 i (by unfold gap; omega)

theorem link_unique (p q : Profile) (x y : Column) (hx : Link p x q) (hy : Link p y q) :
    x = y := (rebuild_eq p q x hx).symm.trans (rebuild_eq p q y hy)

instance instDecLink (p : Profile) (x : Column) (q : Profile) : Decidable (Link p x q) := by
  unfold Link Step Valid Legal Emit Bind
  infer_instance

def adjacentB (p q : Profile) : Bool := decide (Link p (rebuild p q) q)

theorem adjacent_iff (p q : Profile) :
    adjacentB p q = true ↔ ∃ x, Link p x q := by
  rw [adjacentB, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨x,h⟩
    rwa [rebuild_eq p q x h]

theorem labelled_iff (p q : Profile) (x : Column) :
    Link p x q ↔ adjacentB p q = true ∧ rebuild p q = x := by
  constructor
  · intro h
    exact ⟨(adjacent_iff p q).mpr ⟨x,h⟩,rebuild_eq p q x h⟩
  · rintro ⟨ha,rfl⟩
    exact of_decide_eq_true ha

end W20Spatial
