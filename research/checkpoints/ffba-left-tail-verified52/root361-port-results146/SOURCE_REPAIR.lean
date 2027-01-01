import P196.OriginalForwardImage.Recognizer

/-!
Finite observers for complete correlated predecessor signatures of the
original folded decimal map. The existing subset construction, bounded
original states, PairPath realization, and literal step semantics are reused.

The observer retains the base DFA state, every live original transducer state
paired with the SAME predecessor DFA state, and each consumed terminal-extra
tag with its original input center. No width bound or trajectory table is used.
-/
namespace P196.OriginalCountObserver.CorrelatedPredecessors

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Center := Option (Fin 10)

def centerValue (c : Center) : Option Nat :=
  c.map (fun d => 2 * d.val)

def centers : List Center :=
  none :: (List.finRange 10).map some

theorem centers_complete (c : Center) : c ∈ centers := by
  cases c with
  | none => exact List.mem_cons_self
  | some d =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨d, List.mem_ofFn.mpr ⟨d, rfl⟩, rfl⟩)

theorem terminal_center_lift (s : State) (c : Option Nat)
    (ht : Terminal s c) : ∃ z : Center, centerValue z = c := by
  cases c with
  | none => exact ⟨none, rfl⟩
  | some v =>
    have hv : v ≤ 18 := ht.2.1
    have he : v % 2 = 0 := ht.2.2.1
    have hd := Nat.mod_add_div v 2
    refine ⟨some ⟨v / 2, by omega⟩, ?_⟩
    change some (2 * (v / 2)) = some v
    exact congrArg some (by omega)

inductive Node (B P : Nat) where
  | echo (a : Fin B)
  | live (a : Fin P) (s : SmallState)
  | done (a : Fin P) (c : Center)

def nodes (B P : Nat) : List (Node B P) :=
  (List.finRange B).map Node.echo ++
    (List.finRange P).flatMap (fun a =>
      allSmallStates.map (Node.live a) ++ centers.map (Node.done a))

theorem nodes_complete {B P : Nat} (s : Node B P) :
    s ∈ nodes B P := by
  cases s with
  | echo a =>
    exact List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, rfl⟩))
  | live a s =>
    apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, ?_⟩
    exact List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨s, allSmallStates_complete s, rfl⟩))
  | done a c =>
    apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, ?_⟩
    exact List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨c, centers_complete c, rfl⟩))

def start {B P : Nat} (A : DFA B) (M : DFA P) :
    Node B P → Prop
  | .echo a => a = A.start
  | .live a s => a = M.start ∧ ∃ b, b ≤ 1 ∧ s.decode = initial b
  | .done _ _ => False

def edge {B P : Nat} (A : DFA B) (M : DFA P) :
    Node B P → Nat → Node B P → Prop
  | .echo a, o, .echo b => b = A.step a o
  | .live a s, o, .live b t =>
      ∃ q, Transition s.decode q t.decode ∧
        o = emit s.decode q t.decode.high ∧ b = M.step a q
  | .live a s, o, .done b c =>
      b = a ∧ Terminal s.decode (centerValue c) ∧
        terminalExtra s.decode (centerValue c) = some o
  | _, _, _ => False

def machine {B P : Nat} (A : DFA B) (M : DFA P) :
    NFA (Node B P) where
  states := nodes B P
  complete := nodes_complete
  start := start A M
  step := edge A M
  final := fun _ _ => True

noncomputable def observer {B P : Nat} (A : DFA B) (M : DFA P) :
    DFA (machine A M).maskStates.length :=
  (machine A M).determinize

def observation {N : Nat} (M : DFA N) (w : Word) :
    Fin N × Option Nat :=
  (M.run M.start w.pairs, w.center)

def reached {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (s : Node B P) : Prop :=
  ∃ i : Fin (machine A M).states.length,
    (machine A M).stateAt i = s ∧
      (machine A M).decodeMask
        ((observer A M).run (observer A M).start w.pairs) i = true

theorem reached_iff_path {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (s : Node B P) :
    reached A M w s ↔
      ∃ t, (machine A M).start t ∧
        NFA.Path (machine A M) t w.pairs s := by
  classical
  let T := machine A M
  change (∃ i : Fin T.states.length, T.stateAt i = s ∧
    T.decodeMask (T.determinize.run T.determinize.start w.pairs) i = true) ↔ _
  rw [T.decode_run]
  have hstart : T.decodeMask T.determinize.start = T.startMask := rfl
  rw [hstart]
  constructor
  · rintro ⟨j, hj, hr⟩
    obtain ⟨i, hi, hp⟩ :=
      (T.runMask_path T.startMask w.pairs T.startMask_saturated j).mp hr
    refine ⟨T.stateAt i, of_decide_eq_true hi, ?_⟩
    simpa only [hj] using hp
  · rintro ⟨t, ht, hp⟩
    obtain ⟨i, hi⟩ := T.stateAt_surjective t
    obtain ⟨j, hj⟩ := T.stateAt_surjective s
    refine ⟨j, hj, ?_⟩
    apply (T.runMask_path T.startMask w.pairs T.startMask_saturated j).mpr
    refine ⟨i, ?_, ?_⟩
    · apply decide_eq_true
      simpa only [hi] using ht
    · simpa only [hi, hj] using hp

private theorem path_append {S : Type} (M : NFA S)
    {s t u : S} {xs ys : List Nat}
    (hx : NFA.Path M s xs t) (hy : NFA.Path M t ys u) :
    NFA.Path M s (xs ++ ys) u := by
  induction xs generalizing s t with
  | nil =>
    have he := (NFA.path_nil_iff M s t).mp hx
    subst t
    exact hy
  | cons a xs ih =>
    obtain ⟨v, he, hp⟩ := (NFA.path_cons_iff M s t a xs).mp hx
    exact NFA.Path.cons he (ih (s := v) (t := t) hp hy)

private theorem pairPath_length {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) : ys.length = xs.length := by
  induction hp with
  | nil s => rfl
  | @cons s t u q xs ys he hp ih =>
    exact congrArg Nat.succ ih

private theorem word_ext (v w : Word)
    (hp : v.pairs = w.pairs) (hc : v.center = w.center) : v = w := by
  cases v
  cases w
  cases hp
  cases hc
  rfl

private theorem path_from_done {B P : Nat} (A : DFA B) (M : DFA P)
    (a : Fin P) (c : Center) {xs : List Nat} {t : Node B P}
    (hp : NFA.Path (machine A M) (.done a c) xs t) :
    xs = [] ∧ t = .done a c := by
  cases hp with
  | nil s => exact ⟨rfl, rfl⟩
  | cons he hp => exact False.elim he

private theorem path_echo {B P : Nat} (A : DFA B) (M : DFA P)
    (a : Fin B) (xs : List Nat) (t : Node B P) :
    NFA.Path (machine A M) (.echo a) xs t ↔
      t = .echo (A.run a xs) := by
  induction xs generalizing a t with
  | nil =>
    rw [NFA.path_nil_iff, DFA.run_nil]
    exact eq_comm
  | cons o os ih =>
    rw [NFA.path_cons_iff, DFA.run_cons]
    constructor
    · rintro ⟨u, he, hp⟩
      cases u with
      | echo b =>
        change b = A.step a o at he
        subst b
        exact (ih (A.step a o) t).mp hp
      | live b s => exact False.elim he
      | done b c => exact False.elim he
    · intro ht
      refine ⟨.echo (A.step a o), rfl, ?_⟩
      exact (ih (A.step a o) t).mpr ht

private def liveMeaning {B P : Nat} (M : DFA P)
    (a : Fin P) (s : State) (os : List Nat) : Node B P → Prop
  | .echo _ => False
  | .live b t =>
      ∃ xs, PairPath s xs os t.decode ∧ M.run a xs = b
  | .done b c =>
      ∃ xs ys t o, PairPath s xs ys t ∧
        Terminal t (centerValue c) ∧
        terminalExtra t (centerValue c) = some o ∧
        os = ys ++ [o] ∧ M.run a xs = b

private theorem path_live_sound {B P : Nat} (A : DFA B) (M : DFA P)
    (a : Fin P) (s : SmallState) (os : List Nat) (t : Node B P)
    (hp : NFA.Path (machine A M) (.live a s) os t) :
    liveMeaning M a s.decode os t := by
  induction os generalizing a s t with
  | nil =>
    have ht := (NFA.path_nil_iff (machine A M) (.live a s) t).mp hp
    subst t
    exact ⟨[], PairPath.nil _, rfl⟩
  | cons o os ih =>
    obtain ⟨u, he, hp'⟩ :=
      (NFA.path_cons_iff (machine A M) (.live a s) t o os).mp hp
    cases u with
    | echo b => exact False.elim he
    | live b v =>
      obtain ⟨q, hq, ho, hb⟩ := he
      subst b
      have htail := ih (M.step a q) v t hp'
      cases t with
      | echo b => exact htail
      | live b v' =>
        obtain ⟨xs, hpath, hstate⟩ := htail
        refine ⟨q :: xs, ?_, hstate⟩
        rw [ho]
        exact PairPath.cons hq hpath
      | done b c =>
        obtain ⟨xs, ys, u', e, hpath, ht, hx, hout, hstate⟩ := htail
        refine ⟨q :: xs, emit s.decode q v.decode.high :: ys,
          u', e, PairPath.cons hq hpath, ht, hx, ?_, hstate⟩
        rw [ho, hout] <;> rfl
    | done b c =>
      obtain ⟨hb, ht, hx⟩ := he
      obtain ⟨hos, htarget⟩ := path_from_done A M b c hp'
      subst os
      subst t
      exact ⟨[], [], s.decode, o, PairPath.nil _, ht, hx, rfl, hb.symm⟩

private theorem path_live_complete {B P : Nat} (A : DFA B) (M : DFA P)
    {s t : State} {xs ys : List Nat} (hp : PairPath s xs ys t)
    (a : Fin P) (b : SmallState) (hb : b.decode = s) :
    ∃ u : SmallState, u.decode = t ∧
      NFA.Path (machine A M) (.live a b) ys (.live (M.run a xs) u) := by
  induction hp generalizing a b with
  | nil s => exact ⟨b, hb, NFA.Path.nil _⟩
  | @cons s t u q xs ys he hp ih =>
    have hs : BoundedState s := by simpa only [hb] using b.bounded
    obtain ⟨c, hc⟩ := bounded_lift t (bounded_transition hs he)
    obtain ⟨d, hd, hpath⟩ := ih (M.step a q) c hc
    refine ⟨d, hd, NFA.Path.cons ?_ hpath⟩
    change ∃ q', Transition b.decode q' c.decode ∧
      emit s q t.high = emit b.decode q' c.decode.high ∧
      M.step a q = M.step a q'
    refine ⟨q, ?_, ?_, rfl⟩
    · simpa only [hb, hc] using he
    · rw [hb, hc]

theorem reached_echo {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (a : Fin B) :
    reached A M w (.echo a) ↔ A.run A.start w.pairs = a := by
  rw [reached_iff_path]
  constructor
  · rintro ⟨s, hs, hp⟩
    cases s with
    | echo b =>
      change b = A.start at hs
      subst b
      have he := (path_echo A M A.start w.pairs (.echo a)).mp hp
      have ha : a = A.run A.start w.pairs :=
        congrArg (fun n : Node B P =>
          match n with
          | .echo z => z
          | _ => A.start) he
      exact ha.symm
    | live b t =>
      exact False.elim (path_live_sound A M b t w.pairs (.echo a) hp)
    | done b c => exact False.elim hs
  · intro ha
    refine ⟨.echo A.start, rfl, ?_⟩
    apply (path_echo A M A.start w.pairs (.echo a)).mpr
    rw [ha]

def endTag {B P : Nat} (d : Nat) (a : Fin P)
    (ci oc : Option Nat) : Node B P → Prop
  | .echo _ => False
  | .live b s =>
      d = 0 ∧ b = a ∧ Terminal s.decode ci ∧
        terminalExtra s.decode ci = none ∧ terminalCenter s.decode ci = oc
  | .done b c =>
      d = 1 ∧ b = a ∧ centerValue c = ci ∧ oc = none

def readsPredecessor {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (d : Nat) (a : Fin P) (c : Option Nat) : Prop :=
  ∃ s, reached A M w s ∧ endTag d a c w.center s

theorem predecessor_delta_zero_or_one {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (d : Nat) (a : Fin P) (c : Option Nat)
    (hr : readsPredecessor A M w d a c) : d = 0 ∨ d = 1 := by
  obtain ⟨s, _, ht⟩ := hr
  cases s with
  | echo b => exact False.elim ht
  | live b t => exact Or.inl ht.1
  | done b z => exact Or.inr ht.1

private theorem readsPredecessor_sound {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (d : Nat) (a : Fin P) (ci : Option Nat)
    (hr : readsPredecessor A M w d a ci) :
    ∃ p : Word, Ready p ∧ w = stepWord p ∧
      p.pairs.length + d = w.pairs.length ∧
      M.run M.start p.pairs = a ∧ p.center = ci := by
  obtain ⟨t, hreach, htag⟩ := hr
  obtain ⟨s, hs, hp⟩ := (reached_iff_path A M w t).mp hreach
  cases s with
  | echo b =>
    have he := (path_echo A M b w.pairs t).mp hp
    subst t
    exact False.elim htag
  | done b c => exact False.elim hs
  | live b s =>
    obtain ⟨hb, k, hk, hstart⟩ := hs
    subst b
    have hm := path_live_sound A M M.start s w.pairs t hp
    cases t with
    | echo b => exact False.elim hm
    | live b u =>
      obtain ⟨xs, hpath, hstate⟩ := hm
      obtain ⟨hd, ha, ht, hx, hc⟩ := htag
      have hpath' : PairPath (initial k) xs w.pairs u.decode := by
        simpa only [hstart] using hpath
      have hsem := pairPath_semantics k hk xs w.pairs u.decode ci hpath' ht
      refine ⟨⟨xs, ci⟩, hsem.1, ?_, ?_, hstate.trans ha, rfl⟩
      · rw [hsem.2, hx, Option.toList_none, List.append_nil, hc] <;>
          cases w <;> rfl
      · change xs.length + d = w.pairs.length
        rw [hd, Nat.add_zero]
        exact (pairPath_length hpath).symm
    | done b c =>
      obtain ⟨xs, ys, u, o, hpath, ht, hx, hout, hstate⟩ := hm
      obtain ⟨hd, ha, hci, hoc⟩ := htag
      have hpath' : PairPath (initial k) xs ys u := by
        simpa only [hstart] using hpath
      have hsem := pairPath_semantics k hk xs ys u (centerValue c) hpath' ht
      have hzero := terminalExtra_some_center u (centerValue c) o hx
      refine ⟨⟨xs, centerValue c⟩, hsem.1, ?_, ?_, hstate.trans ha, hci⟩
      · apply word_ext
        · rw [hsem.2]
          change w.pairs = ys ++ (terminalExtra u (centerValue c)).toList
          rw [hx, Option.toList_some]
          exact hout
        · rw [hsem.2]
          change w.center = terminalCenter u (centerValue c)
          exact hoc.trans hzero.symm
      · change xs.length + d = w.pairs.length
        rw [hd, hout, List.length_append, List.length_cons, List.length_nil,
          pairPath_length hpath]

private theorem readsPredecessor_complete {B P : Nat} (A : DFA B) (M : DFA P)
    (w p : Word) (d : Nat) (a : Fin P) (ci : Option Nat)
    (hr : Ready p) (hw : w = stepWord p)
    (hcount : p.pairs.length + d = w.pairs.length)
    (ha : M.run M.start p.pairs = a) (hci : p.center = ci) :
    readsPredecessor A M w d a ci := by
  let L := width p
  let q := columns p
  let ps := actualState L q
  let xs := List.ofFn (fun i : Fin (L/2) => q i.val)
  let ys := List.ofFn (fun i : Fin (L/2) =>
    emit (ps i.val) (q i.val) (ps (i.val+1)).high)
  have had : Admissible L q := ready_admissible hr
  have hp : Accepts L q ps := actual_accepts L q had
  obtain ⟨k, hk, hstart⟩ := hp.1
  have hpath : PairPath (initial k) xs ys (ps (L/2)) := by
    have h := PairPath.ofFn (L/2) q ps hp.2.1
    rw [hstart] at h
    exact h
  have hfold : foldPrefix L q = p := ready_fold hr
  have hin : xs = p.pairs := congrArg Word.pairs hfold
  have hcenter : inputCenter L q = p.center := congrArg Word.center hfold
  obtain ⟨s, hs⟩ := bounded_lift (initial k) (bounded_initial k hk)
  obtain ⟨t, ht, hrun⟩ := path_live_complete A M hpath M.start s hs
  have hstate : M.run M.start xs = a := by
    rw [hin]
    exact ha
  rw [hstate] at hrun
  have hterm : Terminal t.decode p.center := by
    rw [ht, ← hcenter]
    exact hp.2.2
  have hout : pathOutput L q ps = stepWord p := actual_output L q had
  have hword : w =
      (⟨ys ++ (terminalExtra t.decode p.center).toList,
        terminalCenter t.decode p.center⟩ : Word) := by
    rw [hw, ← hout]
    change (⟨ys ++ (terminalExtra (ps (L/2)) (inputCenter L q)).toList,
      terminalCenter (ps (L/2)) (inputCenter L q)⟩ : Word) = _
    rw [ht, hcenter]
  have hlength : ys.length = p.pairs.length :=
    (pairPath_length hpath).trans (congrArg List.length hin)
  cases hx : terminalExtra t.decode p.center with
  | none =>
    have hwp : w.pairs = ys := by
      have h := congrArg Word.pairs hword
      simpa only [hx, Option.toList_none, List.append_nil] using h
    have hwc : w.center = terminalCenter t.decode p.center :=
      congrArg Word.center hword
    have hd : d = 0 := by
      have he : p.pairs.length + d = p.pairs.length := by
        calc
          p.pairs.length + d = w.pairs.length := hcount
          _ = ys.length := congrArg List.length hwp
          _ = p.pairs.length := hlength
      omega
    refine ⟨.live a t, ?_, ?_⟩
    · apply (reached_iff_path A M w (.live a t)).mpr
      refine ⟨.live M.start s, ⟨rfl, k, hk, hs⟩, ?_⟩
      rw [hwp]
      exact hrun
    · change d = 0 ∧ a = a ∧ Terminal t.decode ci ∧
        terminalExtra t.decode ci = none ∧ terminalCenter t.decode ci = w.center
      rw [← hci]
      exact ⟨hd, rfl, hterm, hx, hwc.symm⟩
  | some o =>
    obtain ⟨c, hc⟩ := terminal_center_lift t.decode p.center hterm
    have hwp : w.pairs = ys ++ [o] := by
      have h := congrArg Word.pairs hword
      simpa only [hx, Option.toList_some] using h
    have hwc : w.center = none :=
      (congrArg Word.center hword).trans
        (terminalExtra_some_center t.decode p.center o hx)
    have hd : d = 1 := by
      have he : p.pairs.length + d = p.pairs.length + 1 := by
        calc
          p.pairs.length + d = w.pairs.length := hcount
          _ = (ys ++ [o]).length := congrArg List.length hwp
          _ = ys.length + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil]
          _ = p.pairs.length + 1 := congrArg (fun n => n+1) hlength
      exact Nat.add_left_cancel he
    have hlast : (machine A M).step (.live a t) o (.done a c) := by
      change a = a ∧ Terminal t.decode (centerValue c) ∧
        terminalExtra t.decode (centerValue c) = some o
      rw [hc]
      exact ⟨rfl, hterm, hx⟩
    refine ⟨.done a c, ?_, ?_⟩
    · apply (reached_iff_path A M w (.done a c)).mpr
      refine ⟨.live M.start s, ⟨rfl, k, hk, hs⟩, ?_⟩
      rw [hwp]
      exact path_append (machine A M) hrun
        (NFA.Path.cons hlast (NFA.Path.nil _))
    · exact ⟨hd, rfl, hc.trans hci, hwc⟩

/-- Exact complete original predecessors, with their individual count change. -/
theorem readsPredecessor_iff {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (d : Nat) (a : Fin P) (c : Option Nat) :
    readsPredecessor A M w d a c ↔
      ∃ p : Word, Ready p ∧ w = stepWord p ∧
        p.pairs.length + d = w.pairs.length ∧
        M.run M.start p.pairs = a ∧ p.center = c := by
  constructor
  · exact readsPredecessor_sound A M w d a c
  · rintro ⟨p, hr, hw, hcount, ha, hc⟩
    exact readsPredecessor_complete A M w p d a c hr hw hcount ha hc

private theorem reached_congr {B P : Nat} (A : DFA B) (M : DFA P)
    (v w : Word)
    (he : observation (observer A M) v = observation (observer A M) w)
    (s : Node B P) :
    reached A M v s ↔ reached A M w s := by
  have hs : (observer A M).run (observer A M).start v.pairs =
      (observer A M).run (observer A M).start w.pairs := congrArg Prod.fst he
  unfold reached
  rw [hs]

theorem readsPredecessor_congr {B P : Nat} (A : DFA B) (M : DFA P)
    (v w : Word)
    (he : observation (observer A M) v = observation (observer A M) w)
    (d : Nat) (a : Fin P) (c : Option Nat) :
    readsPredecessor A M v d a c ↔ readsPredecessor A M w d a c := by
  have hs : (observer A M).run (observer A M).start v.pairs =
      (observer A M).run (observer A M).start w.pairs := congrArg Prod.fst he
  have hc : v.center = w.center := congrArg Prod.snd he
  unfold readsPredecessor reached
  rw [hs, hc]

theorem observer_preserves_base {B P : Nat} (A : DFA B) (M : DFA P)
    (v w : Word)
    (he : observation (observer A M) v = observation (observer A M) w) :
    observation A v = observation A w := by
  have hr : reached A M v (.echo (A.run A.start v.pairs)) :=
    (reached_echo A M v _).mpr rfl
  have hr' := (reached_congr A M v w he _).mp hr
  have hs := (reached_echo A M w _).mp hr'
  have hc : v.center = w.center := congrArg Prod.snd he
  exact Prod.ext hs.symm hc

/-- One SAME predecessor supplies its complete parent observation. -/
theorem observer_matches_predecessor {B P : Nat} (A : DFA B) (M : DFA P)
    (v w p : Word) (d : Nat)
    (he : observation (observer A M) v = observation (observer A M) w)
    (hp : Ready p) (hv : v = stepWord p)
    (hc : p.pairs.length + d = v.pairs.length) :
    ∃ q : Word, Ready q ∧ w = stepWord q ∧
      q.pairs.length + d = w.pairs.length ∧ observation M q = observation M p := by
  have hr : readsPredecessor A M v d (M.run M.start p.pairs) p.center :=
    (readsPredecessor_iff A M v d _ _).mpr ⟨p, hp, hv, hc, rfl, rfl⟩
  have hr' := (readsPredecessor_congr A M v w he d _ _).mp hr
  obtain ⟨q, hq, hw, hcount, hstate, hcenter⟩ :=
    (readsPredecessor_iff A M w d _ _).mp hr'
  exact ⟨q, hq, hw, hcount, Prod.ext hstate hcenter⟩


/-- The physical update never decreases pair count and increases it by at most
    one. This is the original nextWidth definition, transported through Ready. -/
theorem original_pair_count (p : Word) (hp : Ready p) :
    p.pairs.length ≤ (stepWord p).pairs.length ∧
      (stepWord p).pairs.length ≤ p.pairs.length + 1 := by
  have hin := congrArg (fun w : Word => w.pairs.length) (ready_fold hp)
  have hin' : width p / 2 = p.pairs.length := by
    simpa only [foldPrefix, List.length_ofFn] using hin
  have hout : (stepWord p).pairs.length =
      nextWidth (columns p) (width p) / 2 := by
    exact List.length_ofFn
  by_cases hz : carry (columns p) (width p) = 0
  · have hw : nextWidth (columns p) (width p) = width p := if_pos hz
    rw [hw] at hout
    omega
  · have hw : nextWidth (columns p) (width p) = width p + 1 := if_neg hz
    rw [hw] at hout
    omega

/-- Direct attachment to an arbitrary admissible original coefficient row. -/
theorem original_step_read {B P : Nat} (A : DFA B) (M : DFA P)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q) :
    readsPredecessor A M
      (foldPrefix (nextWidth q L) (nextColumns q L))
      (nextWidth q L / 2 - L / 2)
      (M.run M.start (foldPrefix L q).pairs) (inputCenter L q) := by
  let p := foldPrefix L q
  let w := foldPrefix (nextWidth q L) (nextColumns q L)
  have hp : Ready p := P196.OriginalArithmeticGuard.ready_foldPrefix ha
  have hw : w = stepWord p :=
    (P196.OriginalArithmeticGuard.stepWord_foldPrefix ha).symm
  have hc := original_pair_count p hp
  rw [← hw] at hc
  have hcount : p.pairs.length + (w.pairs.length - p.pairs.length) =
      w.pairs.length := by omega
  have hr : readsPredecessor A M w
      (w.pairs.length - p.pairs.length)
      (M.run M.start p.pairs) p.center :=
    (readsPredecessor_iff A M w _ _ _).mpr
      ⟨p, hp, hw, hcount, rfl, rfl⟩
  simpa only [p, w, foldPrefix, List.length_ofFn] using hr

/-- Equal output count and equal full observer state match a SAME-count
    original predecessor, including its complete parent observation. -/
theorem observer_matches_same_count_predecessor {B P : Nat}
    (A : DFA B) (M : DFA P) (v w p : Word)
    (he : observation (observer A M) v = observation (observer A M) w)
    (hcount : v.pairs.length = w.pairs.length)
    (hp : Ready p) (hv : v = stepWord p) :
    ∃ q : Word, Ready q ∧ w = stepWord q ∧
      q.pairs.length = p.pairs.length ∧ observation M q = observation M p := by
  let d := v.pairs.length - p.pairs.length
  have hbound := original_pair_count p hp
  rw [← hv] at hbound
  have hd : p.pairs.length + d = v.pairs.length := by
    unfold d
    omega
  obtain ⟨q, hq, hw, hdelta, hobs⟩ :=
    observer_matches_predecessor A M v w p d he hp hv hd
  refine ⟨q, hq, hw, ?_, hobs⟩
  omega

/-- The exact set-valued signature used by the predecessor computation. -/
def Signature (N : Nat) : Nat → Type
  | 0 => Fin N × Option Nat
  | k+1 => (Fin N × Option Nat) × ((Nat × Signature N k) → Prop)

def signature {N : Nat} (M : DFA N) : (k : Nat) → Word → Signature N k
  | 0, w => observation M w
  | k+1, w =>
      (observation M w, fun z =>
        ∃ p : Word, Ready p ∧ w = stepWord p ∧
          p.pairs.length + z.1 = w.pairs.length ∧ signature M k p = z.2)


/-- Natural subtraction in the computational signature agrees with the
    exact additive count equation; Ready rules out truncation ambiguity. -/
theorem signature_membership_iff {N : Nat} (M : DFA N)
    (k : Nat) (w : Word) (d : Nat) (s : Signature N k) :
    (signature M (k+1) w).2 (d, s) ↔
      ∃ p : Word, Ready p ∧ w = stepWord p ∧
        d = w.pairs.length - p.pairs.length ∧ signature M k p = s := by
  change
    (∃ p : Word, Ready p ∧ w = stepWord p ∧
      p.pairs.length + d = w.pairs.length ∧ signature M k p = s) ↔ _
  constructor
  · rintro ⟨p, hp, hw, hc, hs⟩
    exact ⟨p, hp, hw, by omega, hs⟩
  · rintro ⟨p, hp, hw, hd, hs⟩
    have hb := original_pair_count p hp
    rw [← hw] at hb
    exact ⟨p, hp, hw, by omega, hs⟩

def Refines {N : Nat} {T : Type} (M : DFA N) (f : Word → T) : Prop :=
  ∀ v w : Word, observation M v = observation M w → f v = f w

theorem observer_refines_successor {B P : Nat} (A : DFA B) (M : DFA P)
    (k : Nat) (hm : Refines M (signature A k)) :
    Refines (observer A M) (signature A (k+1)) := by
  intro v w he
  apply Prod.ext
  · exact observer_preserves_base A M v w he
  · funext z
    apply propext
    change
      (∃ p : Word, Ready p ∧ v = stepWord p ∧
        p.pairs.length + z.1 = v.pairs.length ∧ signature A k p = z.2) ↔
      (∃ p : Word, Ready p ∧ w = stepWord p ∧
        p.pairs.length + z.1 = w.pairs.length ∧ signature A k p = z.2)
    constructor
    · rintro ⟨p, hp, hv, hc, hs⟩
      obtain ⟨q, hq, hw, hd, hobs⟩ :=
        observer_matches_predecessor A M v w p z.1 he hp hv hc
      exact ⟨q, hq, hw, hd, (hm q p hobs).trans hs⟩
    · rintro ⟨p, hp, hw, hc, hs⟩
      obtain ⟨q, hq, hv, hd, hobs⟩ :=
        observer_matches_predecessor A M w v p z.1 he.symm hp hw hc
      exact ⟨q, hq, hv, hd, (hm q p hobs).trans hs⟩

/-- Every fixed predecessor depth has a finite original-DFA realization.
    Equality of its full state/center observation implies equality of the exact
    nested signature; no safety or CountEscape conclusion is part of this type. -/
theorem exists_signature_observer {N : Nat} (M : DFA N) (k : Nat) :
    ∃ K : Nat, ∃ A : DFA K, Refines A (signature M k) := by
  induction k with
  | zero => exact ⟨N, M, fun _ _ h => h⟩
  | succ k ih =>
    obtain ⟨K, A, ha⟩ := ih
    exact ⟨(machine M A).maskStates.length, observer M A,
      observer_refines_successor M A k ha⟩

theorem exists_depth_two_observer {N : Nat} (M : DFA N) :
    ∃ K : Nat, ∃ A : DFA K, ∀ v w : Word,
      observation A v = observation A w → signature M 2 v = signature M 2 w :=
  exists_signature_observer M 2

#print axioms readsPredecessor_iff
#print axioms predecessor_delta_zero_or_one
#print axioms observer_preserves_base
#print axioms observer_matches_predecessor
#print axioms original_step_read
#print axioms observer_matches_same_count_predecessor
#print axioms signature_membership_iff
#print axioms observer_refines_successor
#print axioms exists_signature_observer
#print axioms exists_depth_two_observer

end P196.OriginalCountObserver.CorrelatedPredecessors
