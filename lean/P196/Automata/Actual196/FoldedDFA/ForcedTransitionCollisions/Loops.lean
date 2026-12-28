import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit
import P196.Automata.Actual196.FoldedDFA.Actual196Certificate

/-! Uniform witnesses against inserting any sufficiently long constant block.
    A single legal transducer loop is reused an arbitrary number of times. -/
namespace Fusion196.Loops
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Agent104.DFASafety.MonitorProof
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 3500000

structure Strip where
  pre : List Nat
  letter : Nat
  post : List Nat
  cen : Option Nat

def Strip.word (a : Strip) (n : Nat) : Word :=
  ⟨a.pre ++ (List.replicate n a.letter ++ a.post), a.cen⟩

def walk (s t : State) : List Nat → List Nat → List Nat → Bool
  | [], [], [] => decide (s = t)
  | x :: xs, y :: ys, k :: ks =>
    decide (Transition s x (nextState s x k)) && decide (emit s x k = y) &&
    walk (nextState s x k) t xs ys ks
  | _, _, _ => false

variable {N : Nat} {M : DFA N} {R : State → Fin N → Fin N → Prop}

theorem walk_ok (h : Horn M R) (s t : State) (xs ys ks : List Nat)
    (e : walk s t xs ys ks = true) (i j : Fin N) (hs : s ∈ Table.states) (hr : R s i j) :
    t ∈ Table.states ∧ R t (M.run i xs) (M.run j ys) := by
  induction xs generalizing s i j ys ks with
  | nil =>
    cases ys <;> cases ks <;> simp [walk] at e
    subst t
    exact ⟨hs, hr⟩
  | cons x xs ih =>
    cases ys with
    | nil => cases ks <;> simp [walk] at e
    | cons y ys =>
      cases ks with
      | nil => simp [walk] at e
      | cons k ks =>
        simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at e
        obtain ⟨⟨ht, hy⟩, hw⟩ := e
        subst y
        exact ih (nextState s x k) ys ks hw _ _ (Table.states_closed _ _ _ hs ht)
          (h.edges _ (Table.transition_complete _ _ _ hs ht) i j hr)

theorem repeat_ok (h : Horn M R) (s : State) (x y : Nat)
    (he : Transition s x s) (hy : emit s x s.high = y)
    (n : Nat) (i j : Fin N) (hs : s ∈ Table.states) (hr : R s i j) :
    R s (M.run i (List.replicate n x)) (M.run j (List.replicate n y)) := by
  subst y
  induction n generalizing i j with
  | zero => exact hr
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact ih _ _ (h.edges _ (Table.transition_complete _ _ _ hs he) i j hr)

structure Witness where
  flag : Nat
  mid : State
  last : State
  left : List Nat
  right : List Nat
  emitted : List Nat

def legal (a b : Strip) (v : Witness) : Bool :=
  decide (v.flag ≤ 1) &&
  walk (initial v.flag) v.mid a.pre b.pre v.left &&
  decide (Transition v.mid a.letter v.mid) &&
  decide (emit v.mid a.letter v.mid.high = b.letter) &&
  walk v.mid v.last a.post v.emitted v.right &&
  decide (Terminal v.last a.cen) &&
  decide (b.post = v.emitted ++ (terminalExtra v.last a.cen).toList) &&
  decide (b.cen = terminalCenter v.last a.cen)

theorem legal_ok (h : Horn M R) (a b : Strip) (v : Witness)
    (e : legal a b v = true) (n : Nat) (ha : M.accepts (a.word n)) :
    M.accepts (b.word n) := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at e
  obtain ⟨hg, hw, he, hy, hz, ht, hp, hc⟩ := e
  obtain ⟨hs, hr⟩ := walk_ok h _ _ _ _ _ hw _ _ (Table.starts_mem v.flag hg) (h.starts v.flag hg)
  have step := repeat_ok h _ _ _ he hy n _ _ hs hr
  obtain ⟨hs', hr'⟩ := walk_ok h _ _ _ _ _ hz _ _ hs step
  have term := h.terminals _ (Table.terminal_complete _ _ hs' ht) _ _ hr'
  simp only [DFA.accepts, Strip.word, hp, hc, DFA.run_append] at ha ⊢
  exact term ha

variable {B : BooleanDFA N} {raw : Fin N → MonitorState → Bool}

def route (s t : MonitorState) : List Nat → Bool
  | [] => decide (s = t)
  | x :: xs => pairAllowed (s == .m0) x && decide (x < 19) && route (monitorStep s x) t xs

structure Guard (B : BooleanDFA N) (raw : Fin N → MonitorState → Bool) : Prop where
  init : raw B.toDFA.start .m0 = true
  move : ∀ (i : Fin N) (m : MonitorState) (x : Nat),
    pairAllowed (m == .m0) x = true → x < 19 → raw i m = true →
    raw (B.toDFA.step i x) (monitorStep m x) = true
  stop : ∀ (i : Fin N) (m : MonitorState) (c : Option Nat), c ∈ centerSymbols →
    raw i m = true → badTerminal m c = true → B.toDFA.final i c ≠ true

theorem guard_ok (hrows : checkSafetyRows B raw = true) (hone : B.OneHot) : Guard B raw := by
  simp only [checkSafetyRows, Bool.and_eq_true, and_assoc] at hrows
  obtain ⟨hs, hx, hf⟩ := hrows
  refine ⟨hs, ?_, ?_⟩
  · intro i m x hp hlt hi
    have ha := List.all_eq_true.mp hx i (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hm := List.all_eq_true.mp ha m (monitor_state_mem m)
    have hq := List.all_eq_true.mp hm ⟨x,hlt⟩ (List.mem_ofFn.mpr ⟨⟨x,hlt⟩, rfl⟩)
    simp only [hp, if_true] at hq
    have hb := List.all_eq_true.mp hq (B.toDFA.step i x)
      (List.mem_ofFn.mpr ⟨B.toDFA.step i x, rfl⟩)
    exact (boolImplies_iff _ _).mp hb
      (Bool.and_eq_true_iff.mpr ⟨hi, B.transition_selected hone i x hlt⟩)
  · intro i m c hc hi ht hacc
    have ha := List.all_eq_true.mp hf i (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hm := List.all_eq_true.mp ha m (monitor_state_mem m)
    have hq := List.all_eq_true.mp hm c hc
    have hn : (!(B.toDFA.final i c)) = true :=
      (boolImplies_iff _ _).mp hq (Bool.and_eq_true_iff.mpr ⟨hi,ht⟩)
    simp [hacc] at hn

theorem route_ok (g : Guard B raw) (s t : MonitorState) (xs : List Nat)
    (e : route s t xs = true) (i : Fin N) (hr : raw i s = true) :
    raw (B.toDFA.run i xs) t = true := by
  induction xs generalizing s i with
  | nil =>
    simp [route] at e
    subst t
    exact hr
  | cons x xs ih =>
    simp only [route, Bool.and_eq_true, decide_eq_true_eq] at e
    exact ih _ e.2 _ (g.move i s x e.1.1 e.1.2 hr)

def low (a : Strip) : Bool :=
  route .m0 .m1 a.pre && route .m1 .m1 [a.letter] && route .m1 .m1 a.post &&
  decide (a.cen ∈ centerSymbols) && badTerminal .m1 a.cen

theorem low_ok (g : Guard B raw) (a : Strip) (e : low a = true) (n : Nat) :
    ¬ B.toDFA.accepts (a.word n) := by
  simp only [low, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at e
  obtain ⟨hp, hx, hq, hc, ht⟩ := e
  have hm := route_ok g _ _ _ hp _ g.init
  have hloop : ∀ i : Fin N, raw i .m1 = true →
      raw (B.toDFA.run i (List.replicate n a.letter)) .m1 = true := by
    induction n with
    | zero => exact fun _ z => z
    | succ n ih =>
      intro i hi
      rw [List.replicate_succ]
      exact ih _ (route_ok g _ _ _ hx i hi)
  have he := route_ok g _ _ _ hq _ (hloop _ hm)
  simp only [DFA.accepts, Strip.word, DFA.run_append]
  exact g.stop _ _ _ hc he ht

def check (a : Strip) : List (Witness × Strip) → Bool
  | [] => low a
  | (v,b) :: tail => legal a b v && check b tail

theorem check_ok (g : Guard B raw) (h : Horn B.toDFA R)
    (a : Strip) (ts : List (Witness × Strip)) (e : check a ts = true) (n : Nat) :
    ¬ B.toDFA.accepts (a.word n) := by
  induction ts generalizing a with
  | nil => exact low_ok g a e n
  | cons z zs ih =>
    rcases z with ⟨v,b⟩
    simp only [check, Bool.and_eq_true] at e
    exact fun ha => ih b e.2 (legal_ok h a b v e.1 n ha)

end Fusion196.Loops
