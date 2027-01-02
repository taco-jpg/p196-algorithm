import P196.OriginalCountObserver.CorrelatedPredecessorEquality

/-!
Finite execution support for exact prefix-layer certificates. The only
enumeration in a live-node update is the original input digit and high carry.
No observer state space or set of unlisted layers is enumerated.
-/
namespace P196.OriginalCountObserver.WeightedPrefixComputation

open Agent107.FoldedTransducer Agent107.FoldedDFA
open P196.OriginalForwardImage
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem delayValue_injective (d e : Option (Fin 10))
    (h : delayValue d = delayValue e) : d = e := by
  cases d with
  | none =>
    cases e with
    | none => rfl
    | some b =>
      change Int.negSucc 0 = Int.ofNat b.val at h
      cases h
  | some a =>
    cases e with
    | none =>
      change Int.ofNat a.val = Int.negSucc 0 at h
      cases h
    | some b =>
      have hv : a.val = b.val := by
        change Int.ofNat a.val = Int.ofNat b.val at h
        exact Int.ofNat.inj h
      exact congrArg some (Fin.ext hv)

theorem smallState_decode_injective (s t : SmallState)
    (h : s.decode = t.decode) : s = t := by
  rcases s with ⟨so, sl, sh, sd, ss⟩
  rcases t with ⟨to, tl, th, td, ts⟩
  have ho : so = to := Fin.ext (congrArg State.overflow h)
  have hl : sl = tl := Fin.ext (congrArg State.low h)
  have hh : sh = th := Fin.ext (congrArg State.high h)
  have hd : sd = td := delayValue_injective sd td (congrArg State.delay h)
  have hs : ss = ts := congrArg State.started h
  cases ho
  cases hl
  cases hh
  cases hd
  cases hs
  rfl

def nextSmall (s : SmallState) (q : Fin 19) (b : Fin 2) : SmallState :=
  ⟨s.overflow, ⟨(q.val + s.low.val) / 10, by
    have hq := q.isLt
    have hl := s.low.isLt
    omega⟩, b,
    if s.overflow.val = 0 then none
    else some ⟨(q.val + b.val) % 10, Nat.mod_lt _ (by decide)⟩, true⟩

theorem nextSmall_decode (s : SmallState) (q : Fin 19) (b : Fin 2) :
    (nextSmall s q b).decode = nextState s.decode q.val b.val := by
  by_cases h : s.overflow.val = 0
  · simp only [nextSmall, SmallState.decode, nextState, h, ite_true, delayValue]
  · simp only [nextSmall, SmallState.decode, nextState, h, ite_false, delayValue]

private theorem mem_filtered {α β : Type} (xs : List α) (p : α → Prop)
    [DecidablePred p] (f : α → β) (b : β) :
    b ∈ xs.filterMap (fun a => if p a then some (f a) else none) ↔
      ∃ a, a ∈ xs ∧ p a ∧ f a = b := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    by_cases hp : p a
    · rw [if_pos hp] at he
      exact ⟨a, ha, hp, Option.some.inj he⟩
    · rw [if_neg hp] at he
      cases he
  · rintro ⟨a, ha, hp, he⟩
    refine ⟨a, ha, ?_⟩
    rw [if_pos hp, he]

def stepNode {B P : Nat} (A : DFA B) (M : DFA P) :
    Node B P → Nat → List (Node B P)
  | .echo a, o => [.echo (A.step a o)]
  | .live a s, o =>
      (List.finRange 19).flatMap (fun q =>
        (List.finRange 2).filterMap (fun b =>
          if Transition s.decode q.val (nextSmall s q b).decode ∧
              o = emit s.decode q.val b.val
          then some (.live (M.step a q.val) (nextSmall s q b))
          else none)) ++
      centers.filterMap (fun c =>
        if Terminal s.decode (centerValue c) ∧
            terminalExtra s.decode (centerValue c) = some o
        then some (.done a c) else none)
  | .done _ _, _ => []

theorem stepNode_echo {B P : Nat} (A : DFA B) (M : DFA P)
    (a : Fin B) (o : Nat) :
    stepNode A M (.echo a) o = [.echo (A.step a o)] := rfl

theorem stepNode_done {B P : Nat} (A : DFA B) (M : DFA P)
    (a : Fin P) (c : Center) (o : Nat) :
    stepNode A M (.done a c) o = [] := rfl

theorem mem_stepNode {B P : Nat} (A : DFA B) (M : DFA P)
    (s t : Node B P) (o : Nat) :
    t ∈ stepNode A M s o ↔ (machine A M).step s o t := by
  cases s with
  | echo a =>
    cases t with
    | echo b => simp only [stepNode, List.mem_singleton, Node.echo.injEq, machine, edge]
    | live b v =>
      constructor
      · intro h
        have he := List.mem_singleton.mp h
        cases he
      · intro h
        exact False.elim h
    | done b c =>
      constructor
      · intro h
        have he := List.mem_singleton.mp h
        cases he
      · intro h
        exact False.elim h
  | done a c =>
    cases t <;> simp only [stepNode, List.not_mem_nil, machine, edge]
  | live a s =>
    change t ∈ _ ++ _ ↔ _
    rw [List.mem_append, List.mem_flatMap]
    constructor
    · intro ht
      rcases ht with ⟨q, _, hq⟩ | hc
      · obtain ⟨b, _, hb, he⟩ := (mem_filtered _ _ _ t).mp hq
        cases he
        exact ⟨q.val, hb.1, hb.2, rfl⟩
      · obtain ⟨c, _, hTerminal, he⟩ := (mem_filtered _ _ _ t).mp hc
        cases he
        exact ⟨rfl, hTerminal.1, hTerminal.2⟩
    · intro ht
      cases t with
      | echo b => exact False.elim ht
      | live b v =>
        obtain ⟨q, hq, ho, hb⟩ := ht
        let qf : Fin 19 := ⟨q, by have he := hq.1; omega⟩
        have hv : nextSmall s qf v.high = v := by
          apply smallState_decode_injective
          exact (nextSmall_decode s qf v.high).trans hq.2.2.2.2.symm
        apply Or.inl
        refine ⟨qf, List.mem_ofFn.mpr ⟨qf, rfl⟩, ?_⟩
        apply (mem_filtered (List.finRange 2)
          (fun c : Fin 2 =>
            Transition s.decode qf.val (nextSmall s qf c).decode ∧
              o = emit s.decode qf.val c.val)
          (fun c : Fin 2 =>
            (Node.live (M.step a qf.val) (nextSmall s qf c) : Node B P))
          (Node.live b v : Node B P)).mpr
        refine ⟨v.high, List.mem_ofFn.mpr ⟨v.high, rfl⟩, ?_, ?_⟩
        · constructor
          · simpa only [hv] using hq
          · exact ho
        · rw [hv, hb]
      | done b c =>
        obtain ⟨hb, hc, he⟩ := ht
        apply Or.inr
        apply (mem_filtered centers
          (fun d : Center =>
            Terminal s.decode (centerValue d) ∧
              terminalExtra s.decode (centerValue d) = some o)
          (fun d : Center => (Node.done a d : Node B P))
          (Node.done b c : Node B P)).mpr
        exact ⟨c, centers_complete c, ⟨hc, he⟩, by rw [hb]⟩

def advance {B P : Nat} (A : DFA B) (M : DFA P)
    (u : List (Node B P)) (o : Nat) : List (Node B P) :=
  u.flatMap (fun s => stepNode A M s o)

theorem advance_exact {B P : Nat} (A : DFA B) (M : DFA P)
    (u v : List (Node B P)) (o : Nat)
    (h : ∀ t, t ∈ v ↔ t ∈ advance A M u o) :
    LayerStep A M u o v := by
  intro t
  rw [h t, advance, List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs, (mem_stepNode A M s t o).mp he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs, (mem_stepNode A M s t o).mpr he⟩

def initialZero : SmallState :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, none, false⟩

def initialOne : SmallState :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    some ⟨1, by decide⟩, false⟩

def initialLayer {B P : Nat} (A : DFA B) (M : DFA P) : List (Node B P) :=
  [.echo A.start, .live M.start initialZero, .live M.start initialOne]

theorem initialLayer_exact {B P : Nat} (A : DFA B) (M : DFA P) :
    InitialLayer A M (initialLayer A M) := by
  intro s
  constructor
  · intro hs
    simp only [initialLayer, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact rfl
    · exact ⟨rfl, 0, by decide, rfl⟩
    · exact ⟨rfl, 1, by decide, rfl⟩
  · intro hs
    cases s with
    | echo a =>
      change a = A.start at hs
      subst a
      exact List.mem_cons_self
    | live a s =>
      obtain ⟨ha, b, hb, hd⟩ := hs
      subst a
      have hc : b = 0 ∨ b = 1 := by omega
      rcases hc with rfl | rfl
      · have he : s = initialZero := smallState_decode_injective s initialZero hd
        subst s
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · have he : s = initialOne := smallState_decode_injective s initialOne hd
        subst s
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | done a c => exact False.elim hs

noncomputable def layerMask {B P : Nat} (A : DFA B) (M : DFA P)
    (u : List (Node B P)) : Mask (machine A M).states.length :=
  fun i => @decide ((machine A M).stateAt i ∈ u) (Classical.propDecidable _)

private theorem bool_eq_of_iff (a b : Bool)
    (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · have he : false = true := h.mpr rfl
    cases he
  · have he : false = true := h.mp rfl
    cases he
  · rfl

theorem move_layerMask {B P : Nat} (A : DFA B) (M : DFA P)
    (u v : List (Node B P)) (o : Nat)
    (h : LayerStep A M u o v) :
    (machine A M).move (layerMask A M u) o = layerMask A M v := by
  classical
  funext i
  apply bool_eq_of_iff
  constructor
  · intro he
    have hx : ∃ j, layerMask A M u j = true ∧
        (machine A M).step ((machine A M).stateAt j) o
          ((machine A M).stateAt i) := of_decide_eq_true he
    obtain ⟨j, hj, hs⟩ := hx
    have hmem : (machine A M).stateAt j ∈ u := by
      simpa only [layerMask, decide_eq_true_eq] using hj
    simpa only [layerMask, decide_eq_true_eq] using
      ((h _).mpr ⟨_, hmem, hs⟩)
  · intro he
    have hmem : (machine A M).stateAt i ∈ v := by
      simpa only [layerMask, decide_eq_true_eq] using he
    obtain ⟨s, hs, ht⟩ := (h _).mp hmem
    obtain ⟨j, hj⟩ := (machine A M).stateAt_surjective s
    apply decide_eq_true
    refine ⟨j, ?_, ?_⟩
    · simpa only [layerMask, decide_eq_true_eq, hj] using hs
    · simpa only [hj] using ht

theorem initial_mask {B P : Nat} (A : DFA B) (M : DFA P) :
    (machine A M).startMask = layerMask A M (initialLayer A M) := by
  classical
  funext i
  apply bool_eq_of_iff
  constructor
  · intro h
    have hmem : (machine A M).stateAt i ∈ initialLayer A M :=
      (initialLayer_exact A M _).mpr (of_decide_eq_true h)
    simpa only [layerMask, decide_eq_true_eq] using hmem
  · intro h
    have hmem : (machine A M).stateAt i ∈ initialLayer A M := by
      simpa only [layerMask, decide_eq_true_eq] using h
    apply decide_eq_true
    exact (initialLayer_exact A M _).mp hmem

theorem observer_step_of_layer {B P : Nat} (A : DFA B) (M : DFA P)
    (a : Fin (machine A M).maskStates.length)
    (u v : List (Node B P)) (o : Nat)
    (ha : (machine A M).decodeMask a = layerMask A M u)
    (hm : LayerStep A M u o v) :
    (observer A M).step a o =
      (machine A M).encodeMask (layerMask A M v) := by
  change (machine A M).encodeMask
    ((machine A M).move ((machine A M).decodeMask a) o) = _
  rw [ha, move_layerMask A M u v o hm]

#print axioms mem_stepNode
#print axioms advance_exact
#print axioms initialLayer_exact
#print axioms move_layerMask
#print axioms observer_step_of_layer

end P196.OriginalCountObserver.WeightedPrefixComputation
