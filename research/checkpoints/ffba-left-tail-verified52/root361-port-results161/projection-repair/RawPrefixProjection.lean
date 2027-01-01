import P196.OriginalCountObserver.CorrelatedPredecessorEquality

/-!
Exact projection of complete weighted prefix observations.

The relation below pairs states reached by the SAME input list. It does not
assume a homomorphism on unreachable subset indices. This distinction matters:
the retained determinization repeats its initial mask and also contains masks
with zero or several echo nodes.

The public keyed depth-two result specializes the parent to observer A A. It is the
soundness attachment for enumerating a complete Image481-parent source fibre
and then filtering it by the full depth-two raw observation.
-/
namespace P196.OriginalCountObserver.RawPrefixProjection

open Agent107.FoldedTransducer Agent107.FoldedDFA
open P196.OriginalForwardImage
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Equality of complete runs implies equality in the projected DFA. -/
def RunRefines {N K : Nat} (M : DFA N) (J : DFA K) : Prop :=
  ∀ xs ys : List Nat,
    M.run M.start xs = M.run M.start ys →
      J.run J.start xs = J.run J.start ys

/-- Both states arise from one and the same complete input prefix. -/
def RunLink {N K : Nat} (M : DFA N) (J : DFA K)
    (a : Fin N) (b : Fin K) : Prop :=
  ∃ xs : List Nat, M.run M.start xs = a ∧ J.run J.start xs = b

private theorem run_link_start {N K : Nat} (M : DFA N) (J : DFA K) :
    RunLink M J M.start J.start :=
  ⟨[], rfl, rfl⟩

private theorem run_link_step {N K : Nat} (M : DFA N) (J : DFA K)
    {a : Fin N} {b : Fin K} (h : RunLink M J a b) (x : Nat) :
    RunLink M J (M.step a x) (J.step b x) := by
  obtain ⟨xs, ha, hb⟩ := h
  refine ⟨xs ++ [x], ?_, ?_⟩
  · rw [DFA.run_append, DFA.run_singleton, ha]
  · rw [DFA.run_append, DFA.run_singleton, hb]

private theorem run_link_symm {N K : Nat} (M : DFA N) (J : DFA K)
    {a : Fin N} {b : Fin K} (h : RunLink M J a b) :
    RunLink J M b a := by
  obtain ⟨xs, ha, hb⟩ := h
  exact ⟨xs, hb, ha⟩

private theorem run_link_unique {N K : Nat} (M : DFA N) (J : DFA K)
    (hRefines : RunRefines M J) {a : Fin N} {b c : Fin K}
    (hb : RunLink M J a b) (hc : RunLink M J a c) : b = c := by
  obtain ⟨xs, hx, hb⟩ := hb
  obtain ⟨ys, hy, hc⟩ := hc
  have he := hRefines xs ys (hx.trans hy.symm)
  exact hb.symm.trans (he.trans hc)

/-- Live nodes keep the identical original physical state; done nodes keep
the identical input center, including the none/zero distinction. -/
def NodeLink {B C P Q : Nat} (A : DFA B) (F : DFA C)
    (M : DFA P) (J : DFA Q) : Node B P → Node C Q → Prop
  | .echo a, .echo b => RunLink A F a b
  | .live a s, .live b t => s = t ∧ RunLink M J a b
  | .done a c, .done b d => c = d ∧ RunLink M J a b
  | _, _ => False

private theorem node_link_symm {B C P Q : Nat}
    (A : DFA B) (F : DFA C) (M : DFA P) (J : DFA Q)
    {s : Node B P} {t : Node C Q} (h : NodeLink A F M J s t) :
    NodeLink F A J M t s := by
  cases s <;> cases t <;> simp only [NodeLink] at h ⊢
  all_goals first
    | exact run_link_symm _ _ h
    | exact ⟨h.1.symm, run_link_symm _ _ h.2⟩
    | exact False.elim h

private theorem start_link {B C P Q : Nat}
    (A : DFA B) (F : DFA C) (M : DFA P) (J : DFA Q)
    (s : Node B P) (hs : (machine A M).start s) :
    ∃ t : Node C Q, (machine F J).start t ∧ NodeLink A F M J s t := by
  cases s with
  | echo a =>
    change a = A.start at hs
    subst a
    exact ⟨.echo F.start, rfl, run_link_start A F⟩
  | live a s =>
    change a = M.start ∧ ∃ b, b ≤ 1 ∧ s.decode = initial b at hs
    obtain ⟨ha, hi⟩ := hs
    subst a
    exact ⟨.live J.start s, ⟨rfl, hi⟩, ⟨rfl, run_link_start M J⟩⟩
  | done a c =>
    exact False.elim hs

private theorem edge_link {B C P Q : Nat}
    (A : DFA B) (F : DFA C) (M : DFA P) (J : DFA Q)
    {s t : Node B P} {u : Node C Q} {o : Nat}
    (hl : NodeLink A F M J s u) (he : (machine A M).step s o t) :
    ∃ v : Node C Q, (machine F J).step u o v ∧ NodeLink A F M J t v := by
  cases s with
  | echo a =>
    cases u with
    | echo b =>
      cases t with
      | echo c =>
        change RunLink A F a b at hl
        change c = A.step a o at he
        subst c
        exact ⟨.echo (F.step b o), rfl, run_link_step A F hl o⟩
      | live c t => exact False.elim he
      | done c d => exact False.elim he
    | live b t => exact False.elim hl
    | done b c => exact False.elim hl
  | live a s =>
    cases u with
    | echo b => exact False.elim hl
    | live b u =>
      change s = u ∧ RunLink M J a b at hl
      obtain ⟨hu, hab⟩ := hl
      subst u
      cases t with
      | echo c => exact False.elim he
      | live c t =>
        change ∃ x, Transition s.decode x t.decode ∧
          o = emit s.decode x t.decode.high ∧ c = M.step a x at he
        obtain ⟨x, ht, ho, hc⟩ := he
        subst c
        refine ⟨.live (J.step b x) t, ?_, ?_⟩
        · exact ⟨x, ht, ho, rfl⟩
        · exact ⟨rfl, run_link_step M J hab x⟩
      | done c d =>
        change c = a ∧ Terminal s.decode (centerValue d) ∧
          terminalExtra s.decode (centerValue d) = some o at he
        obtain ⟨hc, ht, ho⟩ := he
        subst c
        exact ⟨.done b d, ⟨rfl, ht, ho⟩, ⟨rfl, hab⟩⟩
    | done b c => exact False.elim hl
  | done a c =>
    exact False.elim he

private theorem path_link {B C P Q : Nat}
    (A : DFA B) (F : DFA C) (M : DFA P) (J : DFA Q)
    {s t : Node B P} {xs : List Nat}
    (hp : NFA.Path (machine A M) s xs t)
    (u : Node C Q) (hl : NodeLink A F M J s u) :
    ∃ v : Node C Q, NFA.Path (machine F J) u xs v ∧
      NodeLink A F M J t v := by
  induction hp generalizing u with
  | nil s =>
    exact ⟨u, NFA.Path.nil u, hl⟩
  | @cons s t v a xs he hp ih =>
    obtain ⟨z, hez, hz⟩ := edge_link A F M J hl he
    obtain ⟨r, hpr, hr⟩ := ih z hz
    exact ⟨r, NFA.Path.cons hez hpr, hr⟩


/-- A canonical parent key may be its complete decoded inner layer. It is
not required to be an injective code of determinized Fin indices. -/
inductive KeyNode (B : Nat) (K : Type) where
  | echo (a : Fin B)
  | live (a : K) (s : SmallState)
  | done (a : K) (c : Center)

def nodeKey {B P : Nat} {K : Type} (key : Fin P → K) :
    Node B P → KeyNode B K
  | .echo a => .echo a
  | .live a s => .live (key a) s
  | .done a c => .done (key a) c

/-- Complete layer with canonicalized parent labels, plus the displayed
output center. Each done label separately retains its true input center. -/
def keyedPrefixObservation {B P : Nat} {K : Type}
    (A : DFA B) (M : DFA P) (key : Fin P → K) (w : Word) :
    (KeyNode B K → Prop) × Option Nat :=
  ((fun t => ∃ s, reached A M w s ∧ nodeKey key s = t), w.center)

def KeyRunRefines {P Q : Nat} {K : Type}
    (M : DFA P) (J : DFA Q) (key : Fin P → K) : Prop :=
  ∀ xs ys : List Nat,
    key (M.run M.start xs) = key (M.run M.start ys) →
      J.run J.start xs = J.run J.start ys

private def KeyRunLink {P Q : Nat} {K : Type}
    (M : DFA P) (J : DFA Q) (key : Fin P → K)
    (a : K) (b : Fin Q) : Prop :=
  ∃ xs : List Nat, key (M.run M.start xs) = a ∧ J.run J.start xs = b

private theorem key_run_link_unique {P Q : Nat} {K : Type}
    (M : DFA P) (J : DFA Q) (key : Fin P → K)
    (hRefines : KeyRunRefines M J key) {a : K} {b c : Fin Q}
    (hb : KeyRunLink M J key a b) (hc : KeyRunLink M J key a c) :
    b = c := by
  obtain ⟨xs, hx, hb⟩ := hb
  obtain ⟨ys, hy, hc⟩ := hc
  exact hb.symm.trans ((hRefines xs ys (hx.trans hy.symm)).trans hc)

private def KeyNodeLink {B C P Q : Nat} {K : Type}
    (A : DFA B) (F : DFA C) (M : DFA P) (J : DFA Q)
    (key : Fin P → K) : KeyNode B K → Node C Q → Prop
  | .echo a, .echo b => RunLink A F a b
  | .live a s, .live b t => s = t ∧ KeyRunLink M J key a b
  | .done a c, .done b d => c = d ∧ KeyRunLink M J key a b
  | _, _ => False

private theorem key_link_of_node_link {B C P Q : Nat} {K : Type}
    (A : DFA B) (F : DFA C) (M : DFA P) (J : DFA Q)
    (key : Fin P → K) {s : Node B P} {t : Node C Q}
    (h : NodeLink A F M J s t) :
    KeyNodeLink A F M J key (nodeKey key s) t := by
  cases s <;> cases t <;> simp only [NodeLink, nodeKey, KeyNodeLink] at h ⊢
  all_goals first
    | exact False.elim h
    | exact h
    | obtain ⟨hs, xs, hx, hy⟩ := h
      exact ⟨hs, xs, congrArg key hx, hy⟩

private theorem key_node_link_unique {B C P Q : Nat} {K : Type}
    (A : DFA B) (F : DFA C) (M : DFA P) (J : DFA Q)
    (key : Fin P → K)
    (hEcho : RunRefines A F) (hParent : KeyRunRefines M J key)
    {s : KeyNode B K} {t u : Node C Q}
    (ht : KeyNodeLink A F M J key s t)
    (hu : KeyNodeLink A F M J key s u) : t = u := by
  cases s <;> cases t <;> cases u <;> simp only [KeyNodeLink] at ht hu
  all_goals first
    | exact False.elim ht
    | exact False.elim hu
    | exact congrArg Node.echo (run_link_unique A F hEcho ht hu)
    | obtain ⟨hts, hta⟩ := ht
      obtain ⟨hus, hua⟩ := hu
      have ha := key_run_link_unique M J key hParent hta hua
      have hs := hts.symm.trans hus
      cases ha
      cases hs
      rfl

private theorem reached_partner {B C P Q : Nat}
    (A : DFA B) (F : DFA C) (M : DFA P) (J : DFA Q)
    (w : Word) {s : Node B P} (hs : reached A M w s) :
    ∃ t : Node C Q, reached F J w t ∧ NodeLink A F M J s t := by
  obtain ⟨u, hu, hp⟩ := (reached_iff_path A M w s).mp hs
  obtain ⟨v, hv, huv⟩ := start_link A F M J u hu
  obtain ⟨t, hpt, hst⟩ := path_link A F M J hp v huv
  exact ⟨t, (reached_iff_path F J w t).mpr ⟨v, hv, hpt⟩, hst⟩

private theorem keyed_reached_projection {B C P Q : Nat} {K : Type}
    (A : DFA B) (F : DFA C) (M : DFA P) (J : DFA Q)
    (key : Fin P → K)
    (hEcho : RunRefines A F) (hParent : KeyRunRefines M J key)
    (w : Word) (t : Node C Q) :
    reached F J w t ↔
      ∃ k, (keyedPrefixObservation A M key w).1 k ∧
        KeyNodeLink A F M J key k t := by
  constructor
  · intro ht
    obtain ⟨s, hs, hts⟩ := reached_partner F A J M w ht
    exact ⟨nodeKey key s, ⟨s, hs, rfl⟩,
      key_link_of_node_link A F M J key (node_link_symm F A J M hts)⟩
  · rintro ⟨k, ⟨s, hs, hk⟩, hkt⟩
    obtain ⟨r, hr, hsr⟩ := reached_partner A F M J w hs
    have hkr : KeyNodeLink A F M J key k r := by
      rw [← hk]
      exact key_link_of_node_link A F M J key hsr
    have he : r = t := key_node_link_unique A F M J key hEcho hParent hkr hkt
    subst r
    exact hr

/-- The projection premise is equality of complete keyed layers. It does
not ask for equality of arbitrary determinized indices. -/
theorem keyed_prefix_projection {B C P Q : Nat} {K : Type}
    (A : DFA B) (F : DFA C) (M : DFA P) (J : DFA Q)
    (key : Fin P → K)
    (hEcho : RunRefines A F) (hParent : KeyRunRefines M J key)
    (v w : Word)
    (he : keyedPrefixObservation A M key v =
      keyedPrefixObservation A M key w) :
    prefixObservation F J v = prefixObservation F J w := by
  apply Prod.ext
  · funext t
    apply propext
    change (∃ s, (machine F J).start s ∧ NFA.Path (machine F J) s v.pairs t) ↔
      (∃ s, (machine F J).start s ∧ NFA.Path (machine F J) s w.pairs t)
    rw [← reached_iff_path F J v t, ← reached_iff_path F J w t]
    rw [keyed_reached_projection A F M J key hEcho hParent v t,
      keyed_reached_projection A F M J key hEcho hParent w t]
    have hs := congrArg Prod.fst he
    constructor
    · rintro ⟨k, hk, hl⟩
      exact ⟨k, Eq.mp (congrFun hs k) hk, hl⟩
    · rintro ⟨k, hk, hl⟩
      exact ⟨k, Eq.mp (congrFun hs k).symm hk, hl⟩
  · change v.center = w.center
    exact congrArg (fun z : (KeyNode B K → Prop) × Option Nat => z.2) he

/-- The canonical key is the decoded set of complete original nodes, not
the powerset-list index. In particular the repeated initial mask has one key. -/
def decodedLayer {B P : Nat} (A : DFA B) (M : DFA P)
    (q : Fin (machine A M).maskStates.length) : Node B P → Prop :=
  fun s => ∃ i : Fin (machine A M).states.length,
    (machine A M).stateAt i = s ∧ (machine A M).decodeMask q i = true

/-- Every reached decoded inner layer has exactly its actual base echo.
The argument includes the empty input prefix. -/
theorem decoded_inner_refines_base {B : Nat} (A : DFA B) :
    KeyRunRefines (observer A A) A (decodedLayer A A) := by
  intro xs ys he
  let v : Word := ⟨xs, none⟩
  let w : Word := ⟨ys, none⟩
  have hx : decodedLayer A A
      ((observer A A).run (observer A A).start xs) (.echo (A.run A.start xs)) := by
    exact (reached_echo A A v _).mpr rfl
  have hy : decodedLayer A A
      ((observer A A).run (observer A A).start ys) (.echo (A.run A.start xs)) :=
    Eq.mp (congrFun he (.echo (A.run A.start xs))) hx
  have hr : reached A A w (.echo (A.run A.start xs)) := hy
  exact ((reached_echo A A w _).mp hr).symm

/-- The exact depth-two canonical layer used by the active source-fibre
method projects to the specified Image-parent layer. Done centers and the
original physical state are retained unchanged by the node relation. -/
theorem canonical_depth_two_prefix_projection {B C Q : Nat}
    (A : DFA B) (F : DFA C) (J : DFA Q)
    (hEcho : RunRefines A F) (hImage : RunRefines A J)
    (v w : Word)
    (he : keyedPrefixObservation A (observer A A) (decodedLayer A A) v =
      keyedPrefixObservation A (observer A A) (decodedLayer A A) w) :
    prefixObservation F J v = prefixObservation F J w := by
  exact keyed_prefix_projection A F (observer A A) J (decodedLayer A A) hEcho
    (fun xs ys h => hImage xs ys (decoded_inner_refines_base A xs ys h)) v w he

theorem run_refines_refl {N : Nat} (A : DFA N) : RunRefines A A := by
  intro xs ys h
  exact h

theorem run_refines_trans {N K L : Nat}
    (A : DFA N) (B : DFA K) (C : DFA L)
    (hab : RunRefines A B) (hbc : RunRefines B C) :
    RunRefines A C := by
  intro xs ys h
  exact hbc xs ys (hab xs ys h)

/-- Equal exact pair count handles the empty case explicitly. For nonempty
lists the accepted equality adapter removes the repeated initial-mask index. -/
theorem counted_prefix_observation_eq {B P : Nat}
    (A : DFA B) (M : DFA P) (v w : Word)
    (hc : v.pairs.length = w.pairs.length)
    (he : prefixObservation A M v = prefixObservation A M w) :
    observation (observer A M) v = observation (observer A M) w := by
  rcases v with ⟨xs, cv⟩
  rcases w with ⟨ys, cw⟩
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      have hCenter : cv = cw :=
        congrArg (fun z : (Node B P → Prop) × Option Nat => z.2) he
      exact Prod.ext rfl hCenter
    | cons b bs =>
      have hlen : 0 = bs.length + 1 := hc
      omega
  | cons a rest =>
    cases ys with
    | nil =>
      have hlen : rest.length + 1 = 0 := hc
      omega
    | cons b bs =>
      exact observation_eq_of_prefix_eq A M ⟨a :: rest, cv⟩ ⟨b :: bs, cw⟩
        (by intro h; cases h) (by intro h; cases h) he

#print axioms keyed_prefix_projection
#print axioms decoded_inner_refines_base
#print axioms canonical_depth_two_prefix_projection
#print axioms counted_prefix_observation_eq

end P196.OriginalCountObserver.RawPrefixProjection
