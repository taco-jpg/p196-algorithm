import UniversalProfiles

/-!
A nontrivial simultaneous substitution must begin arbitrarily far into a
genuine seed-derived trajectory as the profile size grows. A countdown
test compares a specified symbol at a specified index. The statement
retains the rest of the refutation after that first substitution.
-/
namespace Fusion196.UniversalProfiles
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.TerminalSaturation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {k : Nat}

def probe (k : Nat) (hk : 2 < k) (a : Nat) : DFA k where
  positive := by omega
  step q x :=
    if 2 < q.val then ⟨q.val - 1, by have := q.isLt; omega⟩ else
    if q.val = 2 then (if x = a then ⟨0, by omega⟩ else ⟨1, by omega⟩) else q
  final := fun _ _ => false

theorem probe_fixed (hk : 2 < k) (a : Nat) (q : Fin k) (hq : q.val < 2)
    (xs : List Nat) : (probe k hk a).run q xs = q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have h : (probe k hk a).step q x = q := by
        simp [probe, show ¬ 2 < q.val by omega, show q.val ≠ 2 by omega]
      rw [DFA.run_cons, h, ih]

theorem probe_iff (hk : 2 < k) (a i : Nat) (hi : i + 2 < k) (xs : List Nat) :
    ((probe k hk a).run ⟨i+2, hi⟩ xs).val = 0 ↔ xs[i]? = some a := by
  induction i generalizing xs with
  | zero =>
      cases xs with
      | nil => simp
      | cons x xs =>
          have hq : ((probe k hk a).step ⟨0+2,hi⟩ x).val < 2 := by
            by_cases h : x = a <;> simp [probe, h]
          rw [DFA.run_cons, probe_fixed hk a _ hq]
          by_cases h : x = a <;> simp [probe, h]
  | succ i ih =>
      cases xs with
      | nil => simp
      | cons x xs =>
          have hi' : i + 2 < k := by omega
          have h : (probe k hk a).step ⟨i.succ+2,hi⟩ x = ⟨i+2,hi'⟩ := by
            apply Fin.ext
            simp only [probe, if_pos (show 2 < i.succ+2 by omega)]
            omega
          rw [DFA.run_cons, h, ih hi']
          rfl

theorem Same.index {u v : Word} (h : Same k u v)
    (hu : BoundedLetters u) (hv : BoundedLetters v) (i : Nat) (hi : i+2 < k) :
    u.pairs[i]? = v.pairs[i]? := by
  have hk : 2 < k := by omega
  have ht : ∀ a, u.pairs[i]? = some a ↔ v.pairs[i]? = some a := by
    intro a
    rw [← probe_iff hk a i hi, ← probe_iff hk a i hi,
        ← eval_run _ _ hu, ← eval_run _ _ hv, h.1]
  cases he : u.pairs[i]? with
  | some a => exact ((ht a).mp he).symm
  | none =>
      cases he' : v.pairs[i]? with
      | none => rfl
      | some a => exact (Option.noConfusion (he.symm.trans ((ht a).mpr he')))

theorem Same.short {u v : Word} (h : Same k u v)
    (hu : BoundedLetters u) (hv : BoundedLetters v) (hlen : u.pairs.length+2 < k) :
    u = v := by
  have hvlen : v.pairs.length ≤ u.pairs.length := by
    have he := h.index hu hv _ hlen
    rw [List.getElem?_eq_none (Nat.le_refl _)] at he
    apply Nat.le_of_not_lt
    intro hv'
    rw [List.getElem?_eq_getElem hv'] at he
    cases he
  have heq : u.pairs = v.pairs := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < u.pairs.length
    · exact h.index hu hv i (by omega)
    · rw [List.getElem?_eq_none (by omega : u.pairs.length ≤ i),
          List.getElem?_eq_none (by omega : v.pairs.length ≤ i)]
  have hc := h.2
  cases u
  cases v
  simp only at heq hc
  rw [heq, hc]

def Wide (k : Nat) (u v : Word) : Prop :=
  k ≤ u.pairs.length + 2 ∧ k ≤ v.pairs.length + 2 ∧
    ∀ i : Nat, i + 2 < k → u.pairs[i]? = v.pairs[i]?

theorem Same.wide {u v : Word} (h : Same k u v)
    (hu : BoundedLetters u) (hv : BoundedLetters v) (hne : u ≠ v) : Wide k u v := by
  have hs : Same k v u := ⟨h.1.symm, h.2.symm⟩
  exact ⟨Nat.le_of_not_lt (fun hl => hne (h.short hu hv hl)),
    Nat.le_of_not_lt (fun hl => hne (hs.short hv hu hl).symm), h.index hu hv⟩


/-- Honest steps with no substitutions, counted from the literal seed. -/
inductive Genuine : Nat → Word → Prop
  | init : Genuine 0 seed
  | advance {n : Nat} (L : Nat) (q : Nat → Nat)
      (prior : Genuine n (foldPrefix L q)) (legal : Admissible L q) :
      Genuine (n+1) (foldPrefix (nextWidth q L) (nextColumns q L))

def digits (w : Word) : Nat := 2 * w.pairs.length + w.center.toList.length

theorem digits_fold (L : Nat) (q : Nat → Nat) : digits (foldPrefix L q) = L := by
  by_cases hp : L % 2 = 0 <;> simp [digits, foldPrefix, inputCenter, hp] <;> omega

theorem Genuine.length {n : Nat} {w : Word} (h : Genuine n w) :
    BoundedLetters w ∧ digits w ≤ n + 3 := by
  induction h with
  | init => exact ⟨by simp [BoundedLetters, seed], by decide⟩
  | advance L q _ had ih =>
      refine ⟨fold_bounded (NormalizationBridge.admissible_next q L had), ?_⟩
      have ht := ih.2
      rw [digits_fold] at ht ⊢
      unfold nextWidth
      split <;> omega

theorem Genuine.path {n : Nat} {w : Word} (h : Genuine n w) (k : Nat) : Path k w := by
  induction h with
  | init => exact .init
  | advance L q _ had ih => exact .advance L q ih had ⟨rfl,rfl⟩

/-- Remaining evidence after a claimed divergence. -/
inductive Future (k : Nat) : Word → Prop
  | halt {u : Word} (L : Nat) (q : Nat → Nat) (h : Admissible L q)
      (hb : BadWord L q) (he : Same k u (foldPrefix L q)) : Future k u
  | edge {u : Word} (L : Nat) (q : Nat → Nat) (h : Admissible L q)
      (he : Same k u (foldPrefix L q))
      (tail : Future k (foldPrefix (nextWidth q L) (nextColumns q L))) : Future k u

theorem Future.from_path {w : Word} (h : Future k w) (hp : Path k w) :
    Obstruction k := by
  induction h with
  | halt L q had hb he => exact ⟨_,hp,L,q,had,hb,he⟩
  | edge L q had he _ ih => exact ih (.advance L q hp had he)

theorem path_future {w : Word} (h : Path k w) (hf : Future k w) : Future k seed := by
  induction h with
  | init => exact hf
  | advance L q _ had he ih => exact ih (.edge L q had he hf)

def RealHit : Prop := ∃ n L q, Genuine n (foldPrefix L q) ∧ Admissible L q ∧ BadWord L q

def FirstDivergence (k : Nat) : Prop :=
  ∃ n w L q, Genuine n w ∧ Admissible L q ∧ Same k w (foldPrefix L q) ∧
    w ≠ foldPrefix L q ∧ Wide k w (foldPrefix L q) ∧ 2*k ≤ n+7 ∧
    (BadWord L q ∨ Future k (foldPrefix (nextWidth q L) (nextColumns q L)))

theorem divergence {n : Nat} {w : Word} (hw : Genuine n w) (L : Nat) (q : Nat → Nat)
    (had : Admissible L q) (he : Same k w (foldPrefix L q)) (hne : w ≠ foldPrefix L q)
    (tail : BadWord L q ∨ Future k (foldPrefix (nextWidth q L) (nextColumns q L))) :
    FirstDivergence k := by
  have hwid := he.wide hw.length.1 (fold_bounded had) hne
  refine ⟨n,w,L,q,hw,had,he,hne,hwid,?_,tail⟩
  have ht := hw.length.2
  have hk := hwid.1
  unfold digits at ht
  omega

theorem Future.first {w : Word} {n : Nat} (h : Future k w) (hw : Genuine n w) :
    RealHit ∨ FirstDivergence k := by
  induction h generalizing n with
  | @halt u L q had hb he =>
      by_cases h : u = foldPrefix L q
      · subst u
        exact Or.inl ⟨_,L,q,hw,had,hb⟩
      · exact Or.inr (divergence hw L q had he h (.inl hb))
  | @edge u L q had he tail ih =>
      by_cases h : u = foldPrefix L q
      · subst u
        exact ih (.advance L q hw had)
      · exact Or.inr (divergence hw L q had he h (.inr tail))

theorem obstruction_iff_first (k : Nat) :
    Obstruction k ↔ RealHit ∨ FirstDivergence k := by
  constructor
  · rintro ⟨w,hp,L,q,had,hb,he⟩
    exact (path_future hp (.halt L q had hb he)).first .init
  · rintro (⟨n,L,q,hg,had,hb⟩ | ⟨n,w,L,q,hg,had,he,_,_,_,tail⟩)
    · exact ⟨_,hg.path k,L,q,had,hb,rfl,rfl⟩
    · rcases tail with hb | hf
      · exact ⟨w,hg.path k,L,q,had,hb,he⟩
      · exact hf.from_path (.advance L q (hg.path k) had he)

theorem no_finite_dfa_196_iff_first :
    (∀ (N : Nat) (M : DFA N), Closed M → Safe M →
      ¬ M.accepts ⟨[7], some 18⟩) ↔
    RealHit ∨ ∀ k : Nat, 0 < k → FirstDivergence k := by
  constructor
  · intro h
    by_cases hit : RealHit
    · exact Or.inl hit
    refine Or.inr ?_
    intro k hk
    apply Or.resolve_left _ hit
    apply (obstruction_iff_first k).mp
    apply Classical.byContradiction
    intro hg
    obtain ⟨N,M,hc,hs,hseed⟩ := certificate_of_gap _ hk hg
    exact h N M hc hs hseed
  · intro h
    apply no_finite_dfa_196_iff.mpr
    intro n
    refine ⟨n+1, Nat.le_succ n, (obstruction_iff_first _).mpr ?_⟩
    exact h.imp_right fun f => f (n+1) (Nat.succ_pos n)

#print axioms probe_iff
#print axioms Same.index
#print axioms Same.short
#print axioms Same.wide
#print axioms obstruction_iff_first
#print axioms no_finite_dfa_196_iff_first
end Fusion196.UniversalProfiles
