import Two

/-! All-time safety at the actual short reserve. A schedule is a finite
chain of linked source and target lists, with a genuine final edge. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump P8ReturnReachability

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def Lifts (q : Nat) : Prop :=
  ∀ p, q ≤ p → ∀ N F, Chain q N F → Chain p N F

def ShortSafe (q : Nat) : Prop :=
  ∀ p, q ≤ p → ∀ C, Bounded C → ∀ n, n < 8 →
    ¬ IsPal 10 (val 10 (wordIter n (template 0 p C)))

theorem replay_prefix {F : Nat → List Nat} {q N : Nat}
    (hl : Lifts q) (hf : Chain q N F) (p : Nat) (h : q ≤ p)
    (j : Nat) (hj : j ≤ N) :
    wordIter (8 * j) (template 0 p (F 0)) =
      template 0 (p + (j + 9) / 10) (F j) := by
  induction j with
  | zero => simp [wordIter]
  | succ j ih =>
    rw [Nat.mul_succ,wordIter_add,ih (by omega)]
    have he := (hl (p + (j + 9) / 10) (by omega) N F hf).2.2 j hj
    have hc : p + (j + 9) / 10 + gain j = p + (j + 1 + 9) / 10 := by
      have hs := count_step j
      unfold count at hs
      omega
    rw [hc] at he
    exact he

theorem replay_blocks {F : Nat → List Nat} {q : Nat}
    (hl : Lifts q) (hf : Chain q 30 F) (p : Nat) (h : q ≤ p) (k : Nat) :
    wordIter (240 * k) (template 0 p (F 0)) = template 0 (p + 3 * k) (F 0) := by
  induction k with
  | zero => simp [wordIter]
  | succ k ih =>
    rw [Nat.mul_succ, wordIter_add, ih]
    have he := replay_prefix hl hf (p + 3 * k) (by omega) 30 (by decide)
    rw [hf.1,show p + 3 * k + (30+9)/10 = p + 3 * (k + 1) by omega] at he
    exact he

theorem short_seed {F : Nat → List Nat} {q : Nat}
    (hl : Lifts q) (hs : ShortSafe q) (hf : Chain q 30 F)
    (p : Nat) (h : q ≤ p) :
    0 < val 10 (template 0 p (F 0)) ∧ Lychrel 10 (val 10 (template 0 p (F 0))) := by
  refine ⟨template_positive 0 p _ (hf.2.1 0 (by decide)),?_⟩
  intro n
  let k := n / 240
  let j := n % 240 / 8
  let r := n % 240 % 8
  have hj : j ≤ 30 := by unfold j; omega
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have hn : n = 240 * k + 8 * j + r := by unfold k j r; omega
  rw [orbit_wordIter, hn, wordIter_add, wordIter_add,
    replay_blocks hl hf p h k, replay_prefix hl hf (p + 3 * k) (by omega) j hj]
  exact hs _ (by omega) _ (hf.2.1 j hj) r hr

theorem two_lifts : Lifts 2 :=
  fun p h _ _ hf => (chain_two_iff p h).mpr hf

theorem two_safe : ShortSafe 2 := by
  intro p hp C hc n hn
  obtain ⟨D,hd,he⟩ := two_shield C hc p hp n (by omega)
  rw [he]
  exact template_safe _ 0 _ hd

/-- Every genuine two-tile chain gives an ordinary all-time seed at
reserve two itself and at every larger reserve. -/
theorem two_seed {F : Nat → List Nat} (hf : Chain 2 30 F)
    (q : Nat) (h : 2 ≤ q) :
    0 < val 10 (template 0 q (F 0)) ∧ Lychrel 10 (val 10 (template 0 q (F 0))) :=
  short_seed two_lifts two_safe hf q h

end Rec0Rotation
