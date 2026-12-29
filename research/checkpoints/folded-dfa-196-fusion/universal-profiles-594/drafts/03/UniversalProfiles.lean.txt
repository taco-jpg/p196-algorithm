import P196.FoldedDFAMonitor.TerminalSaturation.Least
import P196.FoldedDFAMonitor.DFAStatePadding

/-!
A single chain for all transition tables at a prescribed size.

This is a necessary and sufficient condition for the proposed all-size
refutation. Neither side of the equivalence is asserted here. Each link
uses a genuine admissible edge after a center-preserving substitution
that all k-state transition tables, started in any state, agree on.
-/

namespace Fusion196.UniversalProfiles
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.TerminalSaturation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

/-- Complete lists suffice. The underlying types need no decidable equality. -/
def Listed (α : Type) : Prop := ∃ xs : List α, ∀ a, a ∈ xs

theorem listed_fin (n : Nat) : Listed (Fin n) :=
  ⟨List.ofFn (fun i : Fin n => i), fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩

theorem listed_functions {α β : Type} (hα : Listed α) (hβ : Listed β) (b : β) :
    Listed (α → β) := by
  classical
  obtain ⟨xs,hxs⟩ := hα
  obtain ⟨ys,hys⟩ := hβ
  have partialCover : ∀ ds : List α, ∃ fs : List (α → β),
      ∀ f : α → β, ∃ g ∈ fs, ∀ x ∈ ds, g x = f x := by
    intro ds
    induction ds with
    | nil => exact ⟨[fun _ => b], fun _ => ⟨_, List.mem_cons_self, by simp⟩⟩
    | cons a ds ih =>
        obtain ⟨fs,hfs⟩ := ih
        refine ⟨ys.flatMap (fun y => fs.map (fun g x => if x = a then y else g x)), ?_⟩
        intro f
        obtain ⟨g,hg,hge⟩ := hfs f
        refine ⟨fun x => if x = a then f a else g x,
          List.mem_flatMap.mpr ⟨f a, hys _, List.mem_map.mpr ⟨g,hg,rfl⟩⟩, ?_⟩
        intro x hx
        by_cases h : x = a
        · subst x
          simp
        · change (if x = a then f a else g x) = f x
          rw [if_neg h]
          exact hge x ((List.mem_cons.mp hx).resolve_left h)
  obtain ⟨fs,hfs⟩ := partialCover xs
  refine ⟨fs, ?_⟩
  intro f
  obtain ⟨g,hg,hge⟩ := hfs f
  have he : g = f := funext fun x => hge x (hxs x)
  exact he ▸ hg

/-- The canonical zero start decodes to the chosen initial value, even if
the complete list already contains it. No transition table is enumerated. -/
theorem realize {α : Type} (ha : Listed α) (z : α) (δ : α → Nat → α) :
    ∃ n, ∃ M : DFA n, ∃ read : Fin n → α, ∀ xs : List Nat,
      read (M.run M.start xs) = xs.foldl δ z := by
  obtain ⟨xs,hxs⟩ := ha
  let states := z :: xs
  let read : Fin states.length → α := states.get
  have existsCode : ∀ x : α, ∃ i, read i = x :=
    fun x => List.get_of_mem (List.mem_cons_of_mem z (hxs x))
  let enc := fun x => Classical.choose (existsCode x)
  have rightInv : ∀ x, read (enc x) = x :=
    fun x => Classical.choose_spec (existsCode x)
  let M : DFA states.length :=
    { positive := Nat.succ_pos _
      step := fun q x => enc (δ (read q) x)
      final := fun _ _ => false }
  have hr : ∀ (us : List Nat) (q : Fin states.length),
      read (M.run q us) = us.foldl δ (read q) := by
    intro us
    induction us with
    | nil => intro q; rfl
    | cons a us ih =>
        intro q
        rw [DFA.run_cons, ih]
        change us.foldl δ (read (enc (δ (read q) a))) = us.foldl δ (δ (read q) a)
        rw [rightInv]
  exact ⟨_,M,read,fun us => hr us M.start⟩

abbrev Table19 (k : Nat) := Fin k → Fin 19 → Fin k
abbrev Profile (k : Nat) := Table19 k → Fin k → Fin k

def emptyProfile (k : Nat) : Profile k := fun _ q => q

def update {k : Nat} (f : Profile k) (a : Nat) : Profile k :=
  fun t q => t (f t q) ⟨a % 19, Nat.mod_lt _ (by decide)⟩

def profile (k : Nat) (xs : List Nat) : Profile k :=
  xs.foldl update (emptyProfile k)

theorem listed_profile (k : Nat) (hk : 0 < k) : Listed (Profile k) := by
  let z : Fin k := ⟨0, hk⟩
  have row := listed_functions (listed_fin 19) (listed_fin k) z
  have table := listed_functions (listed_fin k) row (fun _ => z)
  have trans := listed_functions (listed_fin k) (listed_fin k) z
  exact listed_functions table trans (fun _ => z)

def row {k : Nat} (M : DFA k) : Table19 k := fun q x => M.step q x.val

theorem eval_run {k : Nat} (M : DFA k) (xs : List Nat)
    (hx : ∀ a ∈ xs, a < 19) (q : Fin k) :
    profile k xs (row M) q = M.run q xs := by
  have haux : ∀ (ys : List Nat), (∀ a ∈ ys, a < 19) →
      ∀ f : Profile k, ys.foldl update f (row M) q = M.run (f (row M) q) ys := by
    intro ys
    induction ys with
    | nil => intros; rfl
    | cons a ys ih =>
        intro hy f
        have ha := hy a List.mem_cons_self
        rw [List.foldl_cons, ih (fun x h => hy x (List.mem_cons_of_mem a h)), DFA.run_cons]
        simp only [update, row, Nat.mod_eq_of_lt ha]
  exact haux xs hx (emptyProfile k)

/-- The optional center is observed separately and exactly. -/
def Same (k : Nat) (u v : Word) : Prop :=
  profile k u.pairs = profile k v.pairs ∧ u.center = v.center

theorem universal_observer (k : Nat) (hk : 0 < k) :
    ∃ n, ∃ M : DFA n, ∀ u v : Word, cell M u = cell M v → Same k u v := by
  obtain ⟨n,M,read,hr⟩ := realize (listed_profile k hk) (emptyProfile k) update
  refine ⟨n,M,?_⟩
  intro u v he
  have hruns : M.run M.start u.pairs = M.run M.start v.pairs := congrArg Prod.fst he
  exact ⟨(hr u.pairs).symm.trans ((congrArg read hruns).trans (hr v.pairs)),
    congrArg Prod.snd he⟩

def BoundedLetters (w : Word) : Prop := ∀ a ∈ w.pairs, a < 19

theorem fold_bounded {L : Nat} {q : Nat → Nat} (had : Admissible L q) :
    BoundedLetters (foldPrefix L q) := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  have hi : i.val < L := by have := i.isLt; omega
  have hb := had.2.2.1 i.val hi
  omega

theorem transfer {k : Nat} (M : DFA k) {u v : Word} (hu : BoundedLetters u)
    (hv : BoundedLetters v) (hs : Same k u v) (ha : M.accepts u) : M.accepts v := by
  have he : M.run M.start u.pairs = M.run M.start v.pairs := by
    rw [← eval_run M _ hu, ← eval_run M _ hv, hs.1]
  unfold DFA.accepts at ha ⊢
  rwa [← he, ← hs.2]


/-- The output itself, before the next substitution, is the endpoint. -/
inductive Path (k : Nat) : Word → Prop
  | init : Path k seed
  | advance {w : Word} (L : Nat) (q : Nat → Nat)
      (prior : Path k w) (legal : Admissible L q) (switch : Same k w (foldPrefix L q)) :
      Path k (foldPrefix (nextWidth q L) (nextColumns q L))

def Obstruction (k : Nat) : Prop :=
  ∃ w, Path k w ∧ ∃ L q, Admissible L q ∧ BadWord L q ∧ Same k w (foldPrefix L q)

theorem path_sound {k : Nat} (M : DFA k) (hc : Closed M) (hseed : M.accepts seed)
    {w : Word} (h : Path k w) : BoundedLetters w ∧ M.accepts w := by
  induction h with
  | init => exact ⟨by simp [BoundedLetters, seed], hseed⟩
  | advance L q _ had he ih =>
      exact ⟨fold_bounded (NormalizationBridge.admissible_next q L had),
        hc L q had (transfer M ih.1 (fold_bounded had) he ih.2)⟩

theorem excludes {k : Nat} (h : Obstruction k) (M : DFA k) (hc : Closed M)
    (hs : Safe M) (hseed : M.accepts seed) : False := by
  obtain ⟨w,hw,L,q,had,hbad,he⟩ := h
  have hacc := path_sound M hc hseed hw
  exact hs L q had (transfer M hacc.1 (fold_bounded had) he hacc.2) hbad

theorem excludes_smaller {k : Nat} (h : Obstruction k) {n : Nat} (M : DFA n)
    (hn : n ≤ k) (hc : Closed M) (hs : Safe M) : ¬ M.accepts ⟨[7], some 18⟩ :=
  DFAStatePadding.no_smaller_of_no_exact (excludes h) M hn hc hs

theorem lift_forced {k n : Nat} (M : DFA n)
    (ho : ∀ u v, cell M u = cell M v → Same k u v)
    {c : Cell n} (h : Forced M c) : ∃ w, Path k w ∧ c = cell M w := by
  induction h with
  | seedCell => exact ⟨seed, .init, rfl⟩
  | next _ he ih =>
      obtain ⟨w,hw,hwc⟩ := ih
      obtain ⟨L,q,had,hin,hout⟩ := he
      exact ⟨_, .advance L q hw had (ho _ _ (hwc.symm.trans hin)), hout⟩

/-- Missing a single simultaneous obstruction produces a finite witness,
possibly using many more than k states. This is a semantic existence result. -/
theorem certificate_of_gap (k : Nat) (hk : 0 < k) (hg : ¬ Obstruction k) :
    ∃ n, ∃ M : DFA n, Closed M ∧ Safe M ∧ M.accepts ⟨[7], some 18⟩ := by
  obtain ⟨n,M,ho⟩ := universal_observer k hk
  have hsafe : ∀ c, Forced M c → ¬ Forbidden M c := by
    intro c hc hb
    obtain ⟨w,hw,he⟩ := lift_forced M ho hc
    obtain ⟨L,q,had,hbad,hc'⟩ := hb
    exact hg ⟨w,hw,L,q,had,hbad,ho _ _ (he.symm.trans hc')⟩
  obtain ⟨mask,hs,hc,hseed⟩ := (completion_iff M).2 hsafe
  exact ⟨n, setFinal M mask, hc, hs, hseed⟩

/-- No hypothesis about a clock bound or a particular DFA family. The
right hand side, an unbounded supply of simultaneous obstructions, is open. -/
theorem no_finite_dfa_196_iff :
    (∀ (N : Nat) (M : DFA N), Closed M → Safe M →
      ¬ M.accepts ⟨[7], some 18⟩) ↔
    ∀ n : Nat, ∃ k, n ≤ k ∧ Obstruction k := by
  constructor
  · intro h n
    refine ⟨n+1, Nat.le_succ n, ?_⟩
    apply Classical.byContradiction
    intro hg
    obtain ⟨N,M,hc,hs,hseed⟩ := certificate_of_gap _ (Nat.succ_pos n) hg
    exact h N M hc hs hseed
  · intro h N M hc hs
    obtain ⟨k,hk,ho⟩ := h N
    exact excludes_smaller ho M hk hc hs

#print axioms universal_observer
#print axioms excludes_smaller
#print axioms certificate_of_gap
#print axioms no_finite_dfa_196_iff
end Fusion196.UniversalProfiles
