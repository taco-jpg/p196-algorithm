import P196.AdjacentDigitStatistics.AdjacentOnes.Core

/-! Actual spatial prefixes and complete extraction of five-time slices. -/
namespace P196.PaperAdjacentOnes

open MultiCounterJunction

structure Prefix (p width : Nat) (g : Nat → Bool) where
  coefficient : Nat → Nat → Nat
  state : Nat → Nat → TState
  bounded : ∀ i, i < width → ∀ t, t ≤ p → coefficient i t ≤ 18
  closed : ∀ i, i < width → coefficient i p=coefficient i 0
  steps : ∀ i, i < width → ∀ t, t < p →
    TStep 10 (bit (g t)) (coefficient i t) (coefficient i (t+1)) (state i t) (state (i+1) t)
  canonical : ∀ t, t < p → state 0 t=PaperRootRun.rootState (g t)

def overflow (t : Nat) : Bool := decide (t%5<2)
def blockG : List Bool := [true,true,false,false,false]

theorem takeFn_congr {α : Type} (n : Nat) (f g : Nat → α)
    (h : ∀ t, t < n → f t=g t) : takeFn n f=takeFn n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [takeFn]
    rw [h 0 (by omega),ih (fun t => f (t+1)) (fun t => g (t+1))
      (fun t ht => h (t+1) (by omega))]

theorem overflow_block (j : Nat) : takeFn 5 (fun t => overflow (5*j+t))=blockG := by
  simp [takeFn,overflow,blockG,Nat.add_mod,Nat.mul_mod]

def inputBlock {p width : Nat} {g : Nat → Bool} (P : Prefix p width g) (i j : Nat) : List Port :=
  takeFn 5 (fun t => project (P.state i (5*j+t)))

def coefficientBlock {p width : Nat} {g : Nat → Bool} (P : Prefix p width g)
    (i j : Nat) : List Nat := takeFn 5 (fun t => P.coefficient i (5*j+t))

def boundary {p width : Nat} {g : Nat → Bool} (P : Prefix p width g) (i j : Nat) : Nat :=
  P.coefficient i (5*j)

theorem boundary_closed {k width : Nat} (P : Prefix (5*k) width overflow)
    (i : Nat) (hi : i < width) : boundary P i k=boundary P i 0 := by
  simpa [boundary] using P.closed i hi

theorem block_witness {k width : Nat} (P : Prefix (5*k) width overflow)
    (i j : Nat) (hi : i < width) (hj : j < k) :
    ∃ tr, Realizes blockG (inputBlock P i j) (boundary P i j) tr ∧
      tr.start=boundary P i j ∧ tr.stop=boundary P i (j+1) ∧
      tr.ports=inputBlock P (i+1) j ∧ tr.coefficients=coefficientBlock P i j := by
  classical
  have hs : ∀ t, t < 5 → ∃ c : Bool,
      Step (overflow (5*j+t)) (project (P.state i (5*j+t)))
        (P.coefficient i (5*j+t)) c (P.coefficient i (5*j+(t+1)))
        (project (P.state (i+1) (5*j+t))) := by
    intro t ht
    have hb : 5*j+t < 5*k := by omega
    have ha := P.steps i hi (5*j+t) hb
    rw [show 5*j+t+1=5*j+(t+1) by omega] at ha
    exact step_of_tstep (P.bounded i hi _ (by omega)) (P.bounded i hi _ (by omega)) ha
  let c : Nat → Bool := fun t => if h : t < 5 then Classical.choose (hs t h) else false
  have hc : ∀ t, t < 5 →
      Step (overflow (5*j+t)) (project (P.state i (5*j+t)))
        (P.coefficient i (5*j+t)) (c t) (P.coefficient i (5*j+(t+1)))
        (project (P.state (i+1) (5*j+t))) := by
    intro t ht
    simpa only [c,dif_pos ht] using Classical.choose_spec (hs t ht)
  let tr := traceFn 5 (fun t => P.coefficient i (5*j+t)) c
    (fun t => project (P.state (i+1) (5*j+t)))
  have hr := realizes_pointwise 5 (fun t => overflow (5*j+t))
    (fun t => project (P.state i (5*j+t))) (fun t => P.coefficient i (5*j+t)) c
    (fun t => project (P.state (i+1) (5*j+t))) (P.bounded i hi _ (by omega)) hc
  rw [overflow_block] at hr
  refine ⟨tr,?_,?_,?_,rfl,rfl⟩
  · simpa only [Nat.add_zero] using hr
  · simp only [tr,traceFn,boundary,Nat.add_zero]
  · simp only [tr,traceFn,boundary,show 5*(j+1)=5*j+5 by omega]

theorem inputBlock_root {k width : Nat} (P : Prefix (5*k) width overflow)
    (j : Nat) (hj : j < k) : inputBlock P 0 j=
      [⟨0,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] := by
  unfold inputBlock
  rw [takeFn_congr 5 _ (fun t => project (PaperRootRun.rootState (overflow (5*j+t))))
    (by intro t ht; rw [P.canonical (5*j+t) (by omega)])]
  simp [takeFn,project,PaperRootRun.rootState,overflow,Nat.add_mod,Nat.mul_mod]

theorem decreasing_between (n : Nat) (f : Nat → Nat)
    (hs : ∀ t, t < n → f (t+1) ≤ f t) (a b : Nat) (hab : a ≤ b) (hb : b ≤ n) :
    f b ≤ f a := by
  induction b with
  | zero =>
    have ha : a=0 := by omega
    subst a
    omega
  | succ b ih =>
    by_cases he : a=b+1
    · subst a; omega
    · have h1 := ih (by omega) (by omega)
      have h2 := hs b (by omega)
      omega

/-- A finite closed walk cannot use a strictly decreasing rank edge. -/
theorem closed_rank_equal (n : Nat) (f : Nat → Nat) (hc : f n=f 0)
    (hs : ∀ t, t < n → f (t+1) ≤ f t) (t : Nat) (ht : t < n) : f (t+1)=f t := by
  have h1 := decreasing_between n f hs 0 t (by omega) (by omega)
  have h2 := decreasing_between n f hs (t+1) n (by omega) (by omega)
  have h3 := hs t ht
  omega

theorem next_of_constant (n v : Nat) (hn : 0 < n) (f : Nat → Nat) (hc : f n=f 0)
    (hs : ∀ t, t < n → f t=v) (t : Nat) (ht : t < n) : f (t+1)=v := by
  by_cases he : t+1<n
  · exact hs (t+1) he
  · have heq : t+1=n := by omega
    rw [heq,hc]
    exact hs 0 hn

end P196.PaperAdjacentOnes
