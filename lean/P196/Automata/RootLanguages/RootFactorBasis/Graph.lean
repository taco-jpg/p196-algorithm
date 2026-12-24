import P196.Automata.RootLanguages.RootFactorBasis.GraphData

/-! Completeness of the subset-pair construction and the decreasing-rank
certificate for every path that ends in a minimal killing transition. -/

namespace PaperRootFactorBasis

def pairRun (i : Nat) (w : List Bool) : Nat×Nat :=
  (runMask (state i).1 w,runMask (state i).2 w)

def pairOf (w : List Bool) : Nat×Nat := (wordState w,wordState w.tail)

theorem next_pair_run (i : Nat) (b : Bool) (hi : i<42) (hn : next b i<42)
    (w : List Bool) : pairRun (next b i) w=pairRun i (b::w) := by
  rw [pairRun,(transition_certificate i hi b).2.1 hn]
  rfl

theorem start_pair_run (b : Bool) (w : List Bool) : pairRun (start b) w=pairOf (b::w) := by
  rw [pairRun,(initial_certificate b).2]
  rfl

theorem reachable_pair (i : Nat) (w : List Bool) (hi : i<42)
    (hn : (pairRun i w).1≠0) : ∃ j,j<42 ∧ state j=pairRun i w := by
  induction w generalizing i with
  | nil => exact ⟨i,hi,rfl⟩
  | cons b w ih =>
    have hb : after b (state i).1≠0 := by
      intro hz
      change runMask (after b (state i).1) w≠0 at hn
      rw [hz,runMask_zero] at hn
      contradiction
    have hj := (transition_certificate i hi b).1.mpr hb
    have he := next_pair_run i b hi hj w
    obtain ⟨j,hj',hs⟩:=ih (next b i) hj (by rw [he]; exact hn)
    exact ⟨j,hj',hs.trans he⟩

theorem exact_reachable_pairs (q : Nat×Nat) :
    (∃ w,w≠[] ∧ Live w ∧ pairOf w=q) ↔ ∃ i,i<42 ∧ q=state i := by
  constructor
  · rintro ⟨w,hw,hl,rfl⟩
    cases w with
    | nil => contradiction
    | cons b w =>
      have hn : (pairRun (start b) w).1≠0 := by
        rw [start_pair_run]
        exact (live_iff_state _).mp hl
      obtain ⟨i,hi,he⟩:=reachable_pair (start b) w (initial_certificate b).1 hn
      exact ⟨i,hi,(start_pair_run b w).symm.trans he.symm⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hne,hl,he⟩:=witness_certificate i hi
    exact ⟨witness i,hne,(live_iff_state _).mpr hl,he⟩

inductive KillPath : Nat → List Bool → Prop
  | stop (i : Nat) (b : Bool) (hk : kills b i=true) : KillPath i [b]
  | more (i : Nat) (b : Bool) (w : List Bool) (hn : next b i<42)
      (tail : KillPath (next b i) w) : KillPath i (b::w)

theorem KillPath.nonempty {i : Nat} {w : List Bool} (h : KillPath i w) : w≠[] := by
  cases h <;> simp

theorem KillPath.rank_bound {i : Nat} {w : List Bool} (h : KillPath i w) (hi : i<42) :
    w.length≤rank i ∧ 0<rank i := by
  induction h with
  | stop i b hk =>
    have hh := (rank_certificate i hi).2.1 b hk
    simpa using (show 1≤rank i ∧ 0<rank i by omega)
  | more i b w hn h ih =>
    have hh := ih hn
    have hd := (rank_certificate i hi).2.2 b hn hh.2
    simp only [List.length_cons]
    omega

def LastKill (i : Nat) (w : List Bool) : Prop :=
  (pairRun i w).1=0 ∧ (pairRun i w).2≠0 ∧ (pairRun i w.dropLast).1≠0

theorem KillPath.last_kill {i : Nat} {w : List Bool} (h : KillPath i w) (hi : i<42) :
    LastKill i w := by
  induction h with
  | stop i b hk =>
    have hh : after b (state i).1=0 ∧ after b (state i).2≠0 := of_decide_eq_true hk
    exact ⟨hh.1,hh.2,(state_certificate i hi).1⟩
  | more i b w hn h ih =>
    obtain ⟨hf,hs,hp⟩:=ih hn
    have he := next_pair_run i b hi hn w
    refine ⟨?_,?_,?_⟩
    · rw [←he]; exact hf
    · rw [←he]; exact hs
    · rw [List.dropLast_cons_of_ne_nil h.nonempty,←next_pair_run i b hi hn w.dropLast]
      exact hp

theorem last_kill_path (i : Nat) (w : List Bool) (hi : i<42) (h : LastKill i w) :
    KillPath i w := by
  induction w generalizing i with
  | nil => exact False.elim ((state_certificate i hi).1 h.1)
  | cons b w ih =>
    cases w with
    | nil =>
      apply KillPath.stop
      exact decide_eq_true (show after b (state i).1=0 ∧ after b (state i).2≠0 from ⟨h.1,h.2.1⟩)
    | cons c w =>
      have hb : after b (state i).1≠0 := by
        intro hz
        have hp:=h.2.2
        rw [List.dropLast_cons_of_ne_nil (by simp)] at hp
        change runMask (after b (state i).1) (c::w).dropLast≠0 at hp
        rw [hz,runMask_zero] at hp
        contradiction
      have hn := (transition_certificate i hi b).1.mpr hb
      apply KillPath.more i b (c::w) hn
      apply ih (next b i) hn
      unfold LastKill
      rw [next_pair_run i b hi hn (c::w),next_pair_run i b hi hn (c::w).dropLast]
      exact ⟨h.1,h.2.1,by simpa only [List.dropLast_cons_of_ne_nil (show c::w≠[] by simp)] using h.2.2⟩

theorem kill_path_iff (i : Nat) (w : List Bool) (hi : i<42) : KillPath i w ↔ LastKill i w :=
  ⟨fun h=>h.last_kill hi,last_kill_path i w hi⟩

inductive CoreWalk : Nat → List Bool → Nat → Prop
  | nil (i : Nat) (hi : i<42) (hr : 0<rank i) : CoreWalk i [] i
  | cons (i : Nat) (b : Bool) (w : List Bool) (j : Nat) (hi : i<42)
      (hn : next b i<42) (hr : 0<rank (next b i))
      (tail : CoreWalk (next b i) w j) : CoreWalk i (b::w) j

theorem CoreWalk.decreasing {i j : Nat} {w : List Bool} (h : CoreWalk i w j) :
    rank j+w.length≤rank i := by
  induction h with
  | nil => simp
  | cons i b w j hi hn hr h ih =>
    have hd := (rank_certificate i hi).2.2 b hn hr
    simp only [List.length_cons]
    omega

theorem surviving_core_acyclic (i : Nat) (w : List Bool) (hw : w≠[]) : ¬CoreWalk i w i := by
  intro h
  have hh := h.decreasing
  have hn : 0<w.length := List.length_pos_iff.mpr hw
  omega

end PaperRootFactorBasis
