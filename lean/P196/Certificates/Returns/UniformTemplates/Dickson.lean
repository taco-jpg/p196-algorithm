import P196.Bands.MultiCounterJunction.NoGo

/-! Finite-dimensional increasing pairs, derived from the existing exact
attained tail infimum. No bounded-counter or recurrence hypothesis is used. -/

namespace PaperUniformTemplates

open MultiCounterJunction.NoGo

noncomputable def tailIndex (f : Nat → Nat) (n : Nat) : Nat :=
  Classical.choose (infFrom_attained f n)

theorem tailIndex_spec (f : Nat → Nat) (n : Nat) :
    n≤tailIndex f n ∧ f (tailIndex f n)=infFrom f n :=
  Classical.choose_spec (infFrom_attained f n)

theorem tailIndex_min (f : Nat → Nat) (n j : Nat) (h : n≤j) :
    f (tailIndex f n)≤f j := by
  rw [(tailIndex_spec f n).2]
  exact infFrom_le f n j h

noncomputable def minSubseq (f : Nat → Nat) : Nat → Nat
  | 0 => tailIndex f 0
  | n+1 => tailIndex f (minSubseq f n+1)

theorem minSubseq_step (f : Nat → Nat) (n : Nat) :
    minSubseq f n<minSubseq f (n+1) := (tailIndex_spec f (minSubseq f n+1)).1

theorem minSubseq_mono (f : Nat → Nat) (i j : Nat) (h : i≤j) :
    minSubseq f i≤minSubseq f j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j h ih => exact Nat.le_trans ih (Nat.le_of_lt (minSubseq_step f j))

theorem minSubseq_strict (f : Nat → Nat) (i j : Nat) (h : i<j) :
    minSubseq f i<minSubseq f j :=
  Nat.lt_of_lt_of_le (minSubseq_step f i) (minSubseq_mono f (i+1) j h)

theorem minSubseq_tail_min (f : Nat → Nat) (i j : Nat) (h : minSubseq f i≤j) :
    f (minSubseq f i)≤f j := by
  cases i with
  | zero => exact tailIndex_min f 0 j (Nat.zero_le _)
  | succ i =>
    exact tailIndex_min f (minSubseq f i+1) j
      (Nat.le_trans (tailIndex_spec f _).1 h)

theorem scalar_nondecreasing_subsequence (f : Nat → Nat) :
    ∃ g : Nat → Nat, (∀ i j, i<j → g i<g j) ∧
      ∀ i j, i≤j → f (g i)≤f (g j) :=
  ⟨minSubseq f,minSubseq_strict f,
    fun i j h => minSubseq_tail_min f i (minSubseq f j) (minSubseq_mono f i j h)⟩

theorem increasing_pair (d : Nat) (x : Nat → Fin d → Nat) :
    ∃ i j : Nat, i<j ∧ ∀ c, x i c≤x j c := by
  induction d with
  | zero => exact ⟨0,1,by decide,fun c => Fin.elim0 c⟩
  | succ d ih =>
    obtain ⟨g,hg,hx⟩ := scalar_nondecreasing_subsequence (fun n => x n 0)
    obtain ⟨i,j,hij,hcoords⟩ := ih (fun n c => x (g n) c.succ)
    refine ⟨g i,g j,hg i j hij,?_⟩
    intro c
    exact Fin.cases (hx i j (Nat.le_of_lt hij)) hcoords c

theorem getD_idxOf {V : Type} [DecidableEq V] (vs : List V) (v fallback : V) (hv : v∈vs) :
    vs.getD (vs.idxOf v) fallback=v := by
  induction vs with
  | nil => simp only [List.not_mem_nil] at hv
  | cons a vs ih =>
    by_cases he : a=v
    · subst a
      simp
    · have ht : v∈vs := (List.mem_cons.mp hv).resolve_left (Ne.symm he)
      simp only [List.idxOf_cons,cond_eq_if,beq_iff_eq,if_neg he,List.getD_cons_succ]
      exact ih ht

theorem idxOf_injective_on {V : Type} [DecidableEq V] (vs : List V) (a b : V)
    (ha : a∈vs) (hb : b∈vs) (he : vs.idxOf a=vs.idxOf b) : a=b := by
  calc
    a=vs.getD (vs.idxOf a) a := (getD_idxOf vs a a ha).symm
    _=vs.getD (vs.idxOf b) a := congrArg (fun i => vs.getD i a) he
    _=b := getD_idxOf vs b a hb

theorem finite_control_increasing_pair {V : Type} [DecidableEq V] (vs : List V)
    (control : Nat → V) (hc : ∀ t, control t∈vs) (d : Nat) (x : Nat → Fin d → Nat) :
    ∃ i j : Nat, i<j ∧ control i=control j ∧ ∀ c, x i c≤x j c := by
  let encode : Nat → Fin (d+2) → Nat := fun t =>
    Fin.cases (vs.idxOf (control t))
      (Fin.cases (vs.length-vs.idxOf (control t)) (x t))
  obtain ⟨i,j,hij,h⟩ := increasing_pair (d+2) encode
  have ha := h 0
  have hb := h (Fin.succ 0)
  have hi := List.idxOf_lt_length (hc i)
  have hj := List.idxOf_lt_length (hc j)
  change vs.idxOf (control i)≤vs.idxOf (control j) at ha
  change vs.length-vs.idxOf (control i)≤vs.length-vs.idxOf (control j) at hb
  have he : vs.idxOf (control i)=vs.idxOf (control j) := by omega
  exact ⟨i,j,hij,idxOf_injective_on vs _ _ (hc i) (hc j) he,fun c => h c.succ.succ⟩

theorem finite_control_distinct_increasing_pair {V : Type} [DecidableEq V] (vs : List V)
    (control : Nat → V) (hc : ∀ t, control t∈vs) (d : Nat) (x : Nat → Fin d → Nat)
    (hdist : ∀ i j, i<j → control i=control j → x i≠x j) :
    ∃ i j : Nat, i<j ∧ control i=control j ∧
      (∀ c, x i c≤x j c) ∧ ∃ c, x i c<x j c := by
  obtain ⟨i,j,hij,he,hcoords⟩ := finite_control_increasing_pair vs control hc d x
  refine ⟨i,j,hij,he,hcoords,?_⟩
  classical
  apply Classical.byContradiction
  intro hn
  apply hdist i j hij he
  funext c
  have hc := hcoords c
  have hnot : ¬x i c<x j c := fun hlt => hn ⟨c,hlt⟩
  omega

end PaperUniformTemplates
