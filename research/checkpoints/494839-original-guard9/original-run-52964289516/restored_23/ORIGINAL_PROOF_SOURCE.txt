import P196.OriginalForwardImage.FiniteNFA
import P196.OriginalForwardImage.TransducerLists

/-!
Finite encoding of the original transition relation, including its terminal
output. The encoding contains every reachable original state; it does not
replace Transition or Terminal by a weakened relation.
-/
namespace P196.OriginalForwardImage
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

structure SmallState where
  overflow : Fin 2
  low : Fin 2
  high : Fin 2
  delay : Option (Fin 10)
  started : Bool

def delayValue : Option (Fin 10) → Int
  | none => -1
  | some d => Int.ofNat d.val

def SmallState.decode (s : SmallState) : State :=
  ⟨s.overflow.val, s.low.val, s.high.val, delayValue s.delay, s.started⟩

def BoundedState (s : State) : Prop :=
  s.overflow ≤ 1 ∧ s.low ≤ 1 ∧ s.high ≤ 1 ∧
    (s.delay = -1 ∨ ∃ d : Fin 10, s.delay = Int.ofNat d.val)

theorem SmallState.bounded (s : SmallState) : BoundedState s.decode := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change s.overflow.val ≤ 1
    have h := s.overflow.isLt
    omega
  · change s.low.val ≤ 1
    have h := s.low.isLt
    omega
  · change s.high.val ≤ 1
    have h := s.high.isLt
    omega
  · cases h : s.delay with
    | none =>
      left
      change delayValue s.delay = -1
      rw [h]
      rfl
    | some d =>
      right
      refine ⟨d, ?_⟩
      change delayValue s.delay = Int.ofNat d.val
      rw [h]
      rfl

theorem bounded_lift (s : State) (hs : BoundedState s) :
    ∃ b : SmallState, b.decode = s := by
  rcases s with ⟨o, l, h, d, started⟩
  change o ≤ 1 ∧ l ≤ 1 ∧ h ≤ 1 ∧
    (d = -1 ∨ ∃ k : Fin 10, d = Int.ofNat k.val) at hs
  rcases hs with ⟨ho, hl, hh, hd⟩
  rcases hd with hd | ⟨k, hd⟩
  · refine ⟨⟨⟨o, by omega⟩, ⟨l, by omega⟩,
      ⟨h, by omega⟩, none, started⟩, ?_⟩
    change (⟨o, l, h, -1, started⟩ : State) = ⟨o, l, h, d, started⟩
    rw [hd]
  · refine ⟨⟨⟨o, by omega⟩, ⟨l, by omega⟩,
      ⟨h, by omega⟩, some k, started⟩, ?_⟩
    change (⟨o, l, h, Int.ofNat k.val, started⟩ : State) =
      ⟨o, l, h, d, started⟩
    rw [hd]

theorem bounded_initial (b : Nat) (hb : b ≤ 1) :
    BoundedState (initial b) := by
  refine ⟨hb, Nat.zero_le 1, hb, ?_⟩
  by_cases hz : b = 0
  · left
    simp only [initial, hz, if_true]
  · right
    refine ⟨⟨1, by decide⟩, ?_⟩
    change (if b = 0 then (-1 : Int) else 1) = (1 : Int)
    exact if_neg hz

theorem bounded_transition {s t : State} {q : Nat}
    (hs : BoundedState s) (he : Transition s q t) : BoundedState t := by
  have hov : t.overflow = s.overflow := by
    simpa only [nextState] using congrArg State.overflow he.2.2.2.2
  have hlo : t.low = (q + s.low) / 10 := congrArg State.low he.2.2.2.2
  have hdelay : t.delay =
      (if s.overflow = 0 then -1 else Int.ofNat ((q + t.high) % 10)) :=
    congrArg State.delay he.2.2.2.2
  refine ⟨?_, ?_, he.2.2.1, ?_⟩
  · rw [hov]
    exact hs.1
  · rw [hlo]
    have hq := he.1
    have hl := hs.2.1
    omega
  · rw [hdelay]
    by_cases hz : s.overflow = 0
    · exact Or.inl (if_pos hz)
    · right
      refine ⟨⟨(q + t.high) % 10, Nat.mod_lt _ (by decide)⟩, ?_⟩
      exact if_neg hz

def smallDelays : List (Option (Fin 10)) :=
  none :: (List.finRange 10).map some

theorem smallDelays_complete (d : Option (Fin 10)) : d ∈ smallDelays := by
  cases d with
  | none => exact List.mem_cons_self
  | some d =>
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨d, List.mem_ofFn.mpr ⟨d, rfl⟩, rfl⟩

def allSmallStates : List SmallState :=
  (List.finRange 2).flatMap fun o =>
    (List.finRange 2).flatMap fun l =>
      (List.finRange 2).flatMap fun h =>
        smallDelays.flatMap fun d =>
          [⟨o, l, h, d, false⟩, ⟨o, l, h, d, true⟩]

theorem allSmallStates_complete (s : SmallState) : s ∈ allSmallStates := by
  rcases s with ⟨o, l, h, d, b⟩
  apply List.mem_flatMap.mpr
  refine ⟨o, List.mem_ofFn.mpr ⟨o, rfl⟩, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨l, List.mem_ofFn.mpr ⟨l, rfl⟩, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨h, List.mem_ofFn.mpr ⟨h, rfl⟩, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨d, smallDelays_complete d, ?_⟩
  cases b with
  | false => exact List.mem_cons_self
  | true => exact List.mem_cons_of_mem _ List.mem_cons_self

inductive ImageState (N : Nat)
  | live : Fin N → SmallState → ImageState N
  | done : ImageState N

def imageStates (N : Nat) : List (ImageState N) :=
  ((List.finRange N).flatMap
    (fun a => allSmallStates.map (ImageState.live a))) ++ [ImageState.done]

theorem imageStates_complete (N : Nat) (s : ImageState N) :
    s ∈ imageStates N := by
  cases s with
  | live a b =>
    apply List.mem_append.mpr
    apply Or.inl
    exact List.mem_flatMap.mpr ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩,
      List.mem_map.mpr ⟨b, allSmallStates_complete b, rfl⟩⟩
  | done => exact List.mem_append.mpr (Or.inr List.mem_cons_self)

def imageStart {N : Nat} (A : DFA N) : ImageState N → Prop
  | .live a s => a = A.start ∧ ∃ b, b ≤ 1 ∧ s.decode = initial b
  | .done => False

def imageStep {N : Nat} (A : DFA N) :
    ImageState N → Nat → ImageState N → Prop
  | .live a s, o, .live a' t =>
      ∃ q, Transition s.decode q t.decode ∧
        o = emit s.decode q t.decode.high ∧ a' = A.step a q
  | .live a s, o, .done =>
      ∃ c, Terminal s.decode c ∧ A.final a c = true ∧
        terminalExtra s.decode c = some o ∧ terminalCenter s.decode c = none
  | .done, _, _ => False

def imageFinal {N : Nat} (A : DFA N) : ImageState N → Option Nat → Prop
  | .live a s, oc =>
      ∃ c, Terminal s.decode c ∧ A.final a c = true ∧
        terminalExtra s.decode c = none ∧ terminalCenter s.decode c = oc
  | .done, oc => oc = none

def imageNFA {N : Nat} (A : DFA N) : NFA (ImageState N) where
  states := imageStates N
  complete := imageStates_complete N
  start := imageStart A
  step := imageStep A
  final := imageFinal A

def imageMeaning {N : Nat} (A : DFA N) :
    ImageState N → List Nat → Option Nat → Prop
  | .live a s, xs, c => OutputRun A a s.decode xs c
  | .done, xs, c => xs = [] ∧ c = none

theorem image_path_sound {N : Nat} (A : DFA N)
    {s t : ImageState N} {xs : List Nat}
    (hp : NFA.Path (imageNFA A) s xs t)
    (c : Option Nat) (hf : imageFinal A t c) :
    imageMeaning A s xs c := by
  induction hp generalizing c with
  | nil s =>
    cases s with
    | live a b =>
      obtain ⟨ci, ht, ha, he, hc⟩ := hf
      change OutputRun A a b.decode [] c
      rw [← hc]
      exact OutputRun.finish ht ha he
    | done => exact ⟨rfl, hf⟩
  | @cons s t u o xs hedge hpath ih =>
    have ht := ih c hf
    cases s with
    | done => exact False.elim hedge
    | live a b =>
      cases t with
      | live a' b' =>
        obtain ⟨q, he, ho, ha⟩ := hedge
        change OutputRun A a' b'.decode xs c at ht
        rw [ha] at ht
        change OutputRun A a b.decode (o :: xs) c
        rw [ho]
        exact OutputRun.next he ht
      | done =>
        obtain ⟨ci, he, ha, ho, hc⟩ := hedge
        rcases ht with ⟨rfl, rfl⟩
        change OutputRun A a b.decode [o] none
        simpa only [hc] using (OutputRun.extra he ha ho)

theorem image_run_complete {N : Nat} {A : DFA N}
    {a : Fin N} {s : State} {xs : List Nat} {c : Option Nat}
    (hr : OutputRun A a s xs c) (b : SmallState) (hb : b.decode = s) :
    ∃ t, NFA.Path (imageNFA A) (ImageState.live a b) xs t ∧
      imageFinal A t c := by
  induction hr generalizing b with
  | @finish a s ci ht ha he =>
    refine ⟨ImageState.live a b, NFA.Path.nil _, ?_⟩
    change ∃ c', Terminal b.decode c' ∧ A.final a c' = true ∧
      terminalExtra b.decode c' = none ∧
      terminalCenter b.decode c' = terminalCenter s ci
    refine ⟨ci, ?_, ha, ?_, ?_⟩
    · simpa only [hb] using ht
    · simpa only [hb] using he
    · rw [hb]
  | @extra a s ci o ht ha he =>
    have hc := terminalExtra_some_center s ci o he
    refine ⟨ImageState.done, NFA.Path.cons ?_ (NFA.Path.nil _), hc⟩
    change ∃ c', Terminal b.decode c' ∧ A.final a c' = true ∧
      terminalExtra b.decode c' = some o ∧ terminalCenter b.decode c' = none
    refine ⟨ci, ?_, ha, ?_, ?_⟩
    · simpa only [hb] using ht
    · simpa only [hb] using he
    · simpa only [hb] using hc
  | @next a s t q ys oc he htail ih =>
    have hs : BoundedState s := by simpa only [hb] using b.bounded
    obtain ⟨b', hb'⟩ := bounded_lift t (bounded_transition hs he)
    obtain ⟨u, hp, hf⟩ := ih b' hb'
    refine ⟨u, NFA.Path.cons ?_ hp, hf⟩
    change ∃ q', Transition b.decode q' b'.decode ∧
      emit s q t.high = emit b.decode q' b'.decode.high ∧
      A.step a q = A.step a q'
    refine ⟨q, ?_, ?_, rfl⟩
    · simpa only [hb, hb'] using he
    · rw [hb, hb']

theorem imageNFA_accepts {N : Nat} (A : DFA N) (v : Word) :
    (imageNFA A).accepts v ↔ OutputRelation A v := by
  constructor
  · rintro ⟨s, t, hs, hp, hf⟩
    have hm := image_path_sound A hp v.center hf
    cases s with
    | done => exact False.elim hs
    | live a b =>
      obtain ⟨ha, k, hk, he⟩ := hs
      change OutputRun A a b.decode v.pairs v.center at hm
      rw [ha, he] at hm
      exact ⟨k, hk, hm⟩
  · rintro ⟨k, hk, hr⟩
    obtain ⟨b, hb⟩ := bounded_lift (initial k) (bounded_initial k hk)
    obtain ⟨t, hp, hf⟩ := image_run_complete hr b hb
    refine ⟨ImageState.live A.start b, t, ?_, hp, hf⟩
    exact ⟨rfl, k, hk, hb⟩

/-- Exact forward image of any original folded-word DFA on Ready inputs. -/
theorem exists_forward_image (N : Nat) (A : DFA N) :
    ∃ K : Nat, ∃ B : DFA K, ∀ v : Word,
      B.accepts v ↔
        ∃ w : Word, Ready w ∧ A.accepts w ∧ v = stepWord w := by
  obtain ⟨K, B, hB⟩ := NFA.exists_dfa (imageNFA A)
  refine ⟨K, B, ?_⟩
  intro v
  exact (hB v).trans ((imageNFA_accepts A v).trans
    (outputRelation_iff_step A v))

#print axioms SmallState.bounded
#print axioms bounded_lift
#print axioms bounded_initial
#print axioms bounded_transition
#print axioms allSmallStates_complete
#print axioms imageStates_complete
#print axioms image_path_sound
#print axioms image_run_complete
#print axioms imageNFA_accepts
#print axioms exists_forward_image

end P196.OriginalForwardImage
