import P196.VerticalStack.LiteralCore
import P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA

/- Exact declaration reuse from the supplied vertical source owners.
Only imports and the two unused BadReader-dependent tails are excluded.
All retained proof bodies remain literal. Fresh source; no legacy native credit. -/

/- Original defining source 456efc61bee47befcc40a198fa34c8128ef6334e; all declarations. -/
namespace Fusion196.VerticalStack

open Agent107.FoldedTransducer Agent107.FoldedDFA

inductive Signal where
| center : Option Nat → Signal
| pair : Nat → Signal
deriving DecidableEq

def afterTerminal (p : State) (c : Option Nat) : Signal :=
  match terminalExtra p c with
  | none => Signal.center (terminalCenter p c)
  | some a => Signal.pair a

theorem extra_center_none (p : State) (c : Option Nat) (a : Nat)
    (he : terminalExtra p c = some a) : terminalCenter p c = none := by
  by_cases hg : p.overflow=0
  · simp [terminalExtra,hg] at he
  · cases c with
    | none => simp [terminalExtra,hg] at he
    | some v => simp [terminalCenter,hg]

/-- A finite sequential scan along the temporal axis. Center input consumes
a port without outputting a port; pair input updates a port and outputs it. -/
inductive Scan : Signal → List State → Signal → List State → Prop
| nil (s : Signal) : Scan s [] s []
| pair {p r : State} {ps rs : List State} {a : Nat} {s : Signal} :
    Transition p a r → Scan (Signal.pair (emit p a r.high)) ps s rs →
    Scan (Signal.pair a) (p::ps) s (r::rs)
| terminal {p : State} {ps rs : List State} {c : Option Nat} {s : Signal} :
    Terminal p c → Scan (afterTerminal p c) ps s rs →
    Scan (Signal.center c) (p::ps) s rs

theorem scan_pair_forward {a : Nat} {ps rs : List State} {s : Signal}
    (h : Scan (Signal.pair a) ps s rs) :
    ∃ b, s = Signal.pair b ∧ Column ps a rs b := by
  induction ps generalizing a rs s with
  | nil =>
    cases h
    exact ⟨a,rfl,Column.nil a⟩
  | cons p ps ih =>
    cases h with
    | pair ht hs =>
      obtain ⟨b,rfl,hc⟩ := ih hs
      exact ⟨b,rfl,Column.cons ht hc⟩

theorem scan_pair_backward {a b : Nat} {ps rs : List State}
    (h : Column ps a rs b) : Scan (Signal.pair a) ps (Signal.pair b) rs := by
  induction h with
  | nil => exact Scan.nil _
  | cons ht _ ih => exact Scan.pair ht ih

theorem column_length {a b : Nat} {ps rs : List State}
    (h : Column ps a rs b) : ps.length = rs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem scan_center_done {c d : Option Nat} {ps rs : List State}
    (h : Scan (Signal.center c) ps (Signal.center d) rs) :
    rs=[] ∧ Vertical ps [] c [] d := by
  induction ps generalizing c d rs with
  | nil =>
    cases h
    exact ⟨rfl,Vertical.end _⟩
  | cons p ps ih =>
    cases h with
    | terminal ht hs =>
      cases he : terminalExtra p c with
      | none =>
        have hcs : Scan (Signal.center (terminalCenter p c)) ps (Signal.center d) rs := by
          simpa [afterTerminal,he] using hs
        obtain ⟨rfl,hv⟩ := ih hcs
        exact ⟨rfl,Vertical.terminal ht (by simpa [he] using hv)⟩
      | some a =>
        have hps : Scan (Signal.pair a) ps (Signal.center d) rs := by
          simpa [afterTerminal,he] using hs
        obtain ⟨b,hb,_⟩ := scan_pair_forward hps
        cases hb

theorem scan_center_pair_length {c : Option Nat} {b : Nat} {ps rs : List State}
    (h : Scan (Signal.center c) ps (Signal.pair b) rs) :
    rs.length < ps.length := by
  induction ps generalizing c b rs with
  | nil => cases h
  | cons p ps ih =>
    cases h with
    | terminal ht hs =>
      cases he : terminalExtra p c with
      | none =>
        have hcs : Scan (Signal.center (terminalCenter p c)) ps (Signal.pair b) rs := by
          simpa [afterTerminal,he] using hs
        have := ih hcs
        simp only [List.length_cons]; omega
      | some a =>
        have hps : Scan (Signal.pair a) ps (Signal.pair b) rs := by
          simpa [afterTerminal,he] using hs
        obtain ⟨y,hy,hc⟩ := scan_pair_forward hps
        cases hy
        have := column_length hc
        simp only [List.length_cons]; omega

theorem scan_center_pair_sound {c d : Option Nat} {b : Nat} {ps rs : List State}
    (h : Scan (Signal.center c) ps (Signal.pair b) rs) (ys : List Nat)
    (hv : Vertical rs [] none ys d) :
    Vertical ps [] c (b::ys) d := by
  induction ps generalizing c b rs with
  | nil => cases h
  | cons p ps ih =>
    cases h with
    | terminal ht hs =>
      apply Vertical.terminal ht
      cases he : terminalExtra p c with
      | none =>
        have hcs : Scan (Signal.center (terminalCenter p c)) ps (Signal.pair b) rs := by
          simpa [afterTerminal,he] using hs
        simpa [he] using ih hcs hv
      | some a =>
        have hps : Scan (Signal.pair a) ps (Signal.pair b) rs := by
          simpa [afterTerminal,he] using hs
        obtain ⟨y,hy,hc⟩ := scan_pair_forward hps
        cases hy
        have hnone := extra_center_none p c a he
        simpa [he,hnone] using Vertical.pair hc hv

theorem vertical_center_nil_scan {c d : Option Nat} {ps : List State}
    (hv : Vertical ps [] c [] d) : Scan (Signal.center c) ps (Signal.center d) [] := by
  induction ps generalizing c d with
  | nil =>
    cases hv
    exact Scan.nil _
  | cons p ps ih =>
    cases hv with
    | terminal ht hv =>
      apply Scan.terminal ht
      cases he : terminalExtra p c with
      | none =>
        have h : Vertical ps [] (terminalCenter p c) [] d := by simpa [he] using hv
        simpa [afterTerminal,he] using ih h
      | some a =>
        rw [he] at hv
        cases hv

theorem vertical_center_cons_scan {c d : Option Nat} {ps : List State} {b : Nat} {ys : List Nat}
    (hv : Vertical ps [] c (b::ys) d) :
    ∃ rs, Scan (Signal.center c) ps (Signal.pair b) rs ∧ Vertical rs [] none ys d := by
  induction ps generalizing c b ys d with
  | nil => cases hv
  | cons p ps ih =>
    cases hv with
    | terminal ht hv =>
      cases he : terminalExtra p c with
      | none =>
        have h : Vertical ps [] (terminalCenter p c) (b::ys) d := by simpa [he] using hv
        obtain ⟨rs,hs,hv'⟩ := ih h
        exact ⟨rs,Scan.terminal ht (by simpa [afterTerminal,he] using hs),hv'⟩
      | some a =>
        have hnone := extra_center_none p c a he
        simp only [he,Option.toList_some,hnone] at hv
        cases hv with
        | pair hc hv' =>
          exact ⟨_,Scan.terminal ht (by simpa [afterTerminal,he] using scan_pair_backward hc),hv'⟩

/-- The actual vertical configurations consist of remaining ports and one
state of the final reader. -/
def DeleteStep {N : Nat} (M : DFA N) (c : Option Nat)
    (ps : List State) (u : Fin N) (rs : List State) (v : Fin N) : Prop :=
  ∃ b, Scan (Signal.center c) ps (Signal.pair b) rs ∧ v = M.step u b

def Done {N : Nat} (M : DFA N) (c : Option Nat) (ps : List State) (u : Fin N) : Prop :=
  ∃ d, Scan (Signal.center c) ps (Signal.center d) [] ∧ M.final u d = true

inductive FinishAccepted {N : Nat} (M : DFA N) :
    Option Nat → List State → Fin N → Prop
| done {c ps u} : Done M c ps u → FinishAccepted M c ps u
| next {c ps rs u v} : DeleteStep M c ps u rs v →
    FinishAccepted M none rs v → FinishAccepted M c ps u

theorem finish_accepted_sound {N : Nat} (M : DFA N) {c : Option Nat}
    {ps : List State} {u : Fin N} (h : FinishAccepted M c ps u) :
    ∃ ys d, Vertical ps [] c ys d ∧ M.final (M.run u ys) d = true := by
  induction h with
  | done hd =>
    obtain ⟨d,hs,hf⟩ := hd
    exact ⟨[],d,(scan_center_done hs).2,by simpa using hf⟩
  | next hstep _ ih =>
    obtain ⟨b,hs,rfl⟩ := hstep
    obtain ⟨ys,d,hv,hf⟩ := ih
    exact ⟨b::ys,d,scan_center_pair_sound hs ys hv,by simpa using hf⟩

theorem finish_accepted_complete {N : Nat} (M : DFA N) {c d : Option Nat}
    {ps : List State} {u : Fin N} {ys : List Nat}
    (hv : Vertical ps [] c ys d) (hf : M.final (M.run u ys) d = true) :
    FinishAccepted M c ps u := by
  induction ys generalizing ps c u with
  | nil =>
    exact FinishAccepted.done ⟨d,vertical_center_nil_scan hv,by simpa using hf⟩
  | cons b ys ih =>
    obtain ⟨rs,hs,hv'⟩ := vertical_center_cons_scan hv
    exact FinishAccepted.next ⟨b,hs,rfl⟩ (ih hv' (by simpa using hf))

def StackInit {N : Nat} (M : DFA N) (a : Nat) (rs : List State) (v : Fin N) : Prop :=
  ∃ ps b, initStack ps ∧ Column ps a rs b ∧ v = M.step M.start b

theorem stack_init_iff_vertical {N : Nat} (M : DFA N) (a : Nat) (c : Option Nat) :
    (∃ rs v, StackInit M a rs v ∧ FinishAccepted M c rs v) ↔
    (∃ ps ys d, initStack ps ∧ Vertical ps [a] c ys d ∧ M.accepts ⟨ys,d⟩) := by
  constructor
  · rintro ⟨rs,v,⟨ps,b,hp,hc,rfl⟩,hf⟩
    obtain ⟨ys,d,hv,hfinal⟩ := finish_accepted_sound M hf
    exact ⟨ps,b::ys,d,hp,Vertical.pair hc hv,by simpa [DFA.accepts] using hfinal⟩
  · rintro ⟨ps,ys,d,hp,hv,hf⟩
    cases hv with
    | pair hc hv =>
      exact ⟨_,_,⟨ps,_,hp,hc,rfl⟩,
        finish_accepted_complete M hv (by simpa [DFA.accepts] using hf)⟩

theorem invariant_no_finish {N : Nat} (M : DFA N)
    (P : List State → Fin N → Prop)
    (hsafe : ∀ ps u, P ps u → ¬ Done M none ps u)
    (hclosed : ∀ ps u rs v, P ps u → DeleteStep M none ps u rs v → P rs v)
    {ps : List State} {u : Fin N} (hp : P ps u) :
    ¬ FinishAccepted M none ps u := by
  intro hf
  generalize he : (none : Option Nat) = c at hf
  induction hf with
  | done hd =>
    cases he
    exact hsafe _ _ hp hd
  | next hs _ ih =>
    cases he
    exact ih (hclosed _ _ _ _ hp hs) rfl

#print axioms scan_center_pair_length
#print axioms finish_accepted_sound
#print axioms finish_accepted_complete
#print axioms stack_init_iff_vertical
#print axioms invariant_no_finish

end Fusion196.VerticalStack

/- Original defining source 361b81b96f40b698177f694b637b6070525b2490; all declarations. -/
namespace Fusion196.VerticalStack

open Agent107.FoldedTransducer Agent107.FoldedDFA

/-- A complete ordinary prefix, with no guessed terminal. -/
inductive PairPrefix : State → List Nat → List Nat → State → Prop
| nil (p : State) : PairPrefix p [] [] p
| cons {p r t : State} {a : Nat} {xs ys : List Nat} :
    Transition p a r → PairPrefix r xs ys t →
    PairPrefix p (a::xs) (emit p a r.high::ys) t

theorem row_pairs_mono {p : State} {xs ys : List Nat} {c d : Option Nat}
    (h : Row p xs c ys d) : xs.length≤ys.length := by
  induction h with
  | done ht => simp
  | cons ht hr ih => simp only [List.length_cons]; omega

theorem row_pair_prefix {p : State} {xs ys : List Nat} {c d : Option Nat}
    (h : Row p xs c ys d) (k : Nat) (hk : k≤xs.length) :
    ∃ r, PairPrefix p (xs.take k) (ys.take k) r := by
  induction k generalizing p xs ys c d with
  | zero => exact ⟨p,PairPrefix.nil p⟩
  | succ k ih =>
    cases h with
    | done ht => simp at hk
    | cons ht hr =>
      obtain ⟨r,hp⟩ := ih hr (by simp only [List.length_cons] at hk; omega)
      exact ⟨r,PairPrefix.cons ht hp⟩

/-- Causal view of the unread right suffix. A full view includes the true
center; a truncated view remembers only the first k ordinary pairs. -/
inductive CausalView where
| full : List Nat → Option Nat → CausalView
| truncated : List Nat → CausalView
deriving DecidableEq

def causalView (k : Nat) (xs : List Nat) (c : Option Nat) : CausalView :=
  if xs.length≤k then .full xs c else .truncated (xs.take k)

/-- For a truncated suffix the unobserved inner carry is existential.
Once truncated, the ordinary prefix length never decreases. -/
inductive CausalStep (k : Nat) : State → CausalView → CausalView → Prop
| full {p : State} {xs ys : List Nat} {c d : Option Nat} :
    Row p xs c ys d →
    CausalStep k p (.full xs c) (causalView k ys d)
| truncated {p r : State} {xs ys : List Nat} :
    PairPrefix p xs ys r →
    CausalStep k p (.truncated xs) (.truncated ys)

theorem row_causal_step (k : Nat) {p : State} {xs ys : List Nat} {c d : Option Nat}
    (h : Row p xs c ys d) :
    CausalStep k p (causalView k xs c) (causalView k ys d) := by
  by_cases hx : xs.length≤k
  · simp only [causalView,if_pos hx]
    exact CausalStep.full h
  · have hy := row_pairs_mono h
    have hk : k≤xs.length := by omega
    have hny : ¬ ys.length≤k := by omega
    obtain ⟨r,hr⟩ := row_pair_prefix h k hk
    simp only [causalView,if_neg hx,if_neg hny]
    exact CausalStep.truncated hr

inductive CausalTrace (k : Nat) : List State → CausalView → CausalView → Prop
| nil (v : CausalView) : CausalTrace k [] v v
| cons {p : State} {ps : List State} {v w z : CausalView} :
    CausalStep k p v w → CausalTrace k ps w z → CausalTrace k (p::ps) v z

theorem vertical_causal_trace (k : Nat) {ps : List State} {xs ys : List Nat}
    {c d : Option Nat} (h : Vertical ps xs c ys d) :
    CausalTrace k ps (causalView k xs c) (causalView k ys d) := by
  induction ps generalizing xs ys c d with
  | nil =>
    obtain ⟨rfl,rfl⟩ := (vertical_nil _ _ _ _).mp h
    exact CausalTrace.nil _
  | cons p ps ih =>
    obtain ⟨zs,e,hr,hv⟩ := vertical_cons_forward p ps xs c ys d h
    exact CausalTrace.cons (row_causal_step k hr) (ih hv)

/-- A finite reader's acceptance is possible under a causal view. In a
truncated view we allow any unseen tail and center. -/
def ViewMayAccept {N : Nat} (M : DFA N) (u : Fin N) : CausalView → Prop
| .full xs c => M.final (M.run u xs) c=true
| .truncated pre => ∃ tail d, M.final (M.run u (pre++tail)) d=true

theorem causal_view_may_accept {N : Nat} (M : DFA N) (u : Fin N)
    (k : Nat) (xs : List Nat) (c : Option Nat)
    (h : M.final (M.run u xs) c=true) :
    ViewMayAccept M u (causalView k xs c) := by
  by_cases hx : xs.length≤k
  · simpa [causalView,hx,ViewMayAccept] using h
  · simp only [causalView,if_neg hx,ViewMayAccept]
    exact ⟨xs.drop k,c,by simpa [List.take_append_drop] using h⟩

def CausalPossible {N : Nat} (M : DFA N) (k : Nat)
    (ps : List State) (u : Fin N) : Prop :=
  ∃ v, CausalTrace k ps (.full [] none) v ∧ ViewMayAccept M u v

theorem finish_causal_possible {N : Nat} (M : DFA N) (k : Nat)
    {ps : List State} {u : Fin N} (h : FinishAccepted M none ps u) :
    CausalPossible M k ps u := by
  obtain ⟨ys,d,hv,hf⟩ := finish_accepted_sound M h
  exact ⟨causalView k ys d,by simpa [causalView] using vertical_causal_trace k hv,
    causal_view_may_accept M u k ys d hf⟩

#print axioms row_pair_prefix
#print axioms finish_causal_possible

end Fusion196.VerticalStack

/- Original defining source 44e41fac788f8a6cab3c9083776080a5097024b9; all declarations. -/
namespace Fusion196.VerticalStack

open Agent107.FoldedTransducer

/-- Numeric alphabet of 44 started ports, in the exact compiler order. -/
def portCode (x : Nat) : State :=
  if x<4 then ⟨0,x/2,x%2,-1,true⟩
  else let k:=x-4; ⟨1,k/20,(k/10)%2,Int.ofNat (k%10),true⟩

def encodeStarted (p : State) : Nat :=
  if p.overflow=0 then 2*p.low+p.high
  else 4+20*p.low+10*p.high+p.delay.toNat

def signalCode (s : Nat) : Signal :=
  if s=0 then Signal.center none
  else if s<11 then Signal.center (some (2*(s-1)))
  else Signal.pair (s-11)

def encodeCenter (c : Option Nat) : Nat :=
  match c with | none => 0 | some a => 1+a/2

def encodeSignal (s : Signal) : Nat :=
  match s with | Signal.center c => encodeCenter c | Signal.pair a => 11+a

def encodeOutput (r : Signal × Option State) : Nat × Option Nat :=
  (encodeSignal r.1,r.2.map encodeStarted)

def decodeOutput (r : Nat × Option Nat) : Signal × Option State :=
  (signalCode r.1,r.2.map portCode)

/-- Local exact sequential port relation, using only the original arithmetic. -/
def semanticPortStep (s : Signal) (p : State) : List (Signal × Option State) :=
  match s with
  | Signal.center c =>
      if Terminal p c then [(afterTerminal p c, none)] else []
  | Signal.pair a =>
      [0,1].filterMap fun b =>
        let r := nextState p a b
        if Transition p a r then some (Signal.pair (emit p a b), some r) else none

/-- The independent numeric formula used by the vertical NFA compiler. -/
def numericPortStep (s x : Nat) : List (Nat × Option Nat) :=
  let p := portCode x
  let g := p.overflow
  let l := p.low
  let h := p.high
  let d := p.delay.toNat
  if s<11 then
    let c := if s=0 then none else some (2*(s-1))
    if (match c with | none => l | some a => (a+l)/10) ≠ h then []
    else if g=1 then
      match c with
      | none => [(1+d,none)]
      | some a => [(11+(a+l)%10+d,none)]
    else
      match c with
      | none => [(0,none)]
      | some a => [(1+(a+l)%10,none)]
  else
    let q := s-11
    [0,1].filterMap fun b =>
      if (q+b)/10=h then
        let v := (q+l)/10
        let y := (q+l)%10 + (if g=1 then d else (q+b)%10)
        let e := if g=1 then 4+20*v+10*b+(q+b)%10 else 2*v+b
        some (11+y,some e)
      else none

/-- Exhaustive finite equality for every valid signal and started port. -/
theorem numeric_port_exact (s : Fin 30) (x : Fin 44) :
    (numericPortStep s.val x.val).map decodeOutput =
      semanticPortStep (signalCode s.val) (portCode x.val) := by
  revert s x
  decide

theorem numeric_port_bounds (s : Fin 30) (x : Fin 44) :
    ∀ r ∈ numericPortStep s.val x.val, r.1<30 ∧ ∀ a ∈ r.2, a<44 := by
  revert s x
  decide

theorem semantic_center_mem (p : State) (c : Option Nat) (s : Signal)
    (r : Option State) :
    (s,r) ∈ semanticPortStep (Signal.center c) p ↔
      Terminal p c ∧ s = afterTerminal p c ∧ r=none := by
  simp [semanticPortStep]

theorem semantic_pair_mem (p : State) (a : Nat) (s : Signal) (r : Option State) :
    (s,r) ∈ semanticPortStep (Signal.pair a) p ↔
      ∃ t, Transition p a t ∧ s = Signal.pair (emit p a t.high) ∧ r=some t := by
  constructor
  · intro h
    unfold semanticPortStep at h
    obtain ⟨b,hb,hr⟩ := List.mem_filterMap.mp h
    dsimp at hr
    by_cases ht : Transition p a (nextState p a b)
    · simp only [if_pos ht,Option.some.injEq] at hr
      cases hr
      exact ⟨_,ht,rfl,rfl⟩
    · simp [ht] at hr
  · rintro ⟨t,ht,rfl,rfl⟩
    unfold semanticPortStep
    obtain ⟨ha,hs,hb,hh,he⟩ := ht
    have ht' : Transition p a (nextState p a t.high) := by
      rw [← he]
      exact ⟨ha,hs,hb,hh,he⟩
    apply List.mem_filterMap.mpr
    refine ⟨t.high,by simp; omega,?_⟩
    simp [ht',← he]
    exact ⟨ha,hs,hb,hh,he⟩

#print axioms numeric_port_exact
#print axioms numeric_port_bounds
#print axioms semantic_pair_mem

end Fusion196.VerticalStack

/- Original defining source 4f044c65c2cac127fa84abe90d847d0bb355835f; all declarations. -/
namespace Fusion196.VerticalStack
open Agent107.FoldedTransducer Agent107.FoldedDFA

/-- Pair prefix, now driven by numericPortStep in the transposed orientation:
the signal is the current ordinary coefficient and the port advances spatially. -/
inductive NumericPairPrefix : Nat → List Nat → List Nat → Nat → Prop
| nil (p : Nat) : NumericPairPrefix p [] [] p
| cons {p r t a b : Nat} {xs ys : List Nat} :
    (11+b,some r) ∈ numericPortStep (11+a) p →
    NumericPairPrefix r xs ys t →
    NumericPairPrefix p (a::xs) (b::ys) t

theorem numeric_pair_complete {x a : Nat} {r : State} (hx : x<44)
    (h : Transition (portCode x) a r) :
    ∃ y, y<44 ∧ portCode y=r ∧
      (11+emit (portCode x) a r.high,some y) ∈ numericPortStep (11+a) x := by
  have ha : 11+a<30 := by have := h.1; omega
  have hm : (Signal.pair (emit (portCode x) a r.high),some r) ∈
      semanticPortStep (signalCode (11+a)) (portCode x) := by
    have hs : signalCode (11+a)=Signal.pair a := by
      have h0 : 11+a≠0 := by omega
      have h1 : ¬ 11+a<11 := by omega
      simp [signalCode,h0,h1]
      omega
    rw [hs]
    exact (semantic_pair_mem _ _ _ _).mpr ⟨r,h,rfl,rfl⟩
  rw [← numeric_port_exact ⟨11+a,ha⟩ ⟨x,hx⟩] at hm
  obtain ⟨⟨t,o⟩,ht,he⟩ := List.mem_map.mp hm
  have hb := numeric_port_bounds ⟨11+a,ha⟩ ⟨x,hx⟩ (t,o) ht
  have hsig : signalCode t=Signal.pair (emit (portCode x) a r.high) :=
    congrArg Prod.fst he
  have hout : o.map portCode=some r := congrArg Prod.snd he
  cases o with
  | none => simp at hout
  | some y =>
    have hy : y<44 := hb.2 y (by simp)
    have hpy : portCode y=r := by simpa using hout
    have ht' : t=11+emit (portCode x) a r.high := by
      unfold signalCode at hsig
      split at hsig
      · contradiction
      · split at hsig
        · contradiction
        · simp at hsig; omega
    exact ⟨y,hy,hpy,by simpa [ht'] using ht⟩

theorem pair_prefix_numeric_complete {x : Nat} {r : State} {xs ys : List Nat}
    (hx : x<44) (h : PairPrefix (portCode x) xs ys r) :
    ∃ y, y<44 ∧ portCode y=r ∧ NumericPairPrefix x xs ys y := by
  induction xs generalizing x ys r with
  | nil =>
    cases h
    exact ⟨x,hx,rfl,NumericPairPrefix.nil _⟩
  | cons a xs ih =>
    cases h with
    | cons ht hp =>
      obtain ⟨z,hz,hr,hn⟩ := numeric_pair_complete hx ht
      rw [← hr] at hp
      obtain ⟨y,hy,hy',hpath⟩ := ih hz hp
      exact ⟨y,hy,hy',NumericPairPrefix.cons hn hpath⟩

def numericFinish (s : Nat) : List Nat × Option Nat :=
  match signalCode s with
  | Signal.center c => ([],c)
  | Signal.pair a => ([a],none)

theorem terminal_numeric_complete {x : Nat} {c : Option Nat}
    (hx : x<44) (h : Terminal (portCode x) c) :
    ∃ t, (t,none) ∈ numericPortStep (encodeCenter c) x ∧
      numericFinish t = ((terminalExtra (portCode x) c).toList,terminalCenter (portCode x) c) := by
  have hc : encodeCenter c<11 ∧ signalCode (encodeCenter c)=Signal.center c := by
    cases c with
    | none => decide
    | some a =>
      have ht := h.2
      simp at ht
      have ha : 1+a/2<11 := by omega
      have h0 : 1+a/2≠0 := by omega
      refine ⟨ha,?_⟩
      simp [encodeCenter,signalCode,h0,ha]
      omega
  have hm : (afterTerminal (portCode x) c,none) ∈
      semanticPortStep (signalCode (encodeCenter c)) (portCode x) := by
    rw [hc.2]
    exact (semantic_center_mem _ _ _ _).mpr ⟨h,rfl,rfl⟩
  rw [← numeric_port_exact ⟨encodeCenter c,by omega⟩ ⟨x,hx⟩] at hm
  obtain ⟨⟨t,o⟩,ht,he⟩ := List.mem_map.mp hm
  have hsig : signalCode t=afterTerminal (portCode x) c := congrArg Prod.fst he
  have hout : o.map portCode=none := congrArg Prod.snd he
  cases o with
  | some y => simp at hout
  | none =>
    refine ⟨t,ht,?_⟩
    rw [numericFinish,hsig]
    cases he : terminalExtra (portCode x) c with
    | none => simp [afterTerminal,he]
    | some a => simp [afterTerminal,he,extra_center_none _ _ _ he]

def NumericRow (p : Nat) (xs : List Nat) (c : Option Nat)
    (ys : List Nat) (d : Option Nat) : Prop :=
  ∃ r t zs, NumericPairPrefix p xs zs r ∧
    (t,none) ∈ numericPortStep (encodeCenter c) r ∧
    ys=zs++(numericFinish t).1 ∧ d=(numericFinish t).2

theorem numeric_row_complete {x : Nat} {xs ys : List Nat} {c d : Option Nat}
    (hx : x<44) (h : Row (portCode x) xs c ys d) :
    NumericRow x xs c ys d := by
  induction xs generalizing x ys d with
  | nil =>
    cases h with
    | done ht =>
      obtain ⟨t,ht',he⟩ := terminal_numeric_complete hx ht
      exact ⟨x,t,[],NumericPairPrefix.nil _,ht',by simp [he],by simp [he]⟩
  | cons a xs ih =>
    cases h with
    | cons ht hr =>
      obtain ⟨r,hxr,hpr,hn⟩ := numeric_pair_complete hx ht
      rw [← hpr] at hr
      obtain ⟨p,t,zs,hp,he,hys,hd⟩ := ih hxr hr
      exact ⟨p,t,_::zs,NumericPairPrefix.cons hn hp,he,by simp [hys],hd⟩

inductive NumericCausalStep (k : Nat) : Nat → CausalView → CausalView → Prop
| full {p : Nat} {xs ys : List Nat} {c d : Option Nat} :
    NumericRow p xs c ys d →
    NumericCausalStep k p (.full xs c) (causalView k ys d)
| truncated {p r : Nat} {xs ys : List Nat} :
    NumericPairPrefix p xs ys r →
    NumericCausalStep k p (.truncated xs) (.truncated ys)

theorem causal_step_numeric_complete {k x : Nat} {a b : CausalView}
    (hx : x<44) (h : CausalStep k (portCode x) a b) :
    NumericCausalStep k x a b := by
  cases h with
  | full hr => exact NumericCausalStep.full (numeric_row_complete hx hr)
  | truncated hp =>
    obtain ⟨_,_,_,hn⟩ := pair_prefix_numeric_complete hx hp
    exact NumericCausalStep.truncated hn

inductive NumericCausalTrace (k : Nat) : List Nat → CausalView → CausalView → Prop
| nil (v : CausalView) : NumericCausalTrace k [] v v
| cons {x : Nat} {xs : List Nat} {a b c : CausalView} :
    NumericCausalStep k x a b → NumericCausalTrace k xs b c →
    NumericCausalTrace k (x::xs) a c

theorem causal_trace_numeric_complete {k : Nat} {xs : List Nat} {a b : CausalView}
    (hx : ∀ x∈xs,x<44) (h : CausalTrace k (xs.map portCode) a b) :
    NumericCausalTrace k xs a b := by
  induction xs generalizing a b with
  | nil => cases h; exact NumericCausalTrace.nil _
  | cons x xs ih =>
    cases h with
    | cons hs ht =>
      exact NumericCausalTrace.cons (causal_step_numeric_complete (hx x (by simp)) hs)
        (ih (fun y hy=>hx y (by simp [hy])) ht)

theorem finish_numeric_causal_possible {N : Nat} (M : DFA N) (k : Nat)
    {xs : List Nat} {u : Fin N} (hx : ∀ x∈xs,x<44)
    (h : FinishAccepted M none (xs.map portCode) u) :
    ∃ v, NumericCausalTrace k xs (.full [] none) v ∧ ViewMayAccept M u v := by
  obtain ⟨v,ht,hv⟩ := finish_causal_possible M k h
  exact ⟨v,causal_trace_numeric_complete hx ht,hv⟩

#print axioms numeric_row_complete
#print axioms finish_numeric_causal_possible

end Fusion196.VerticalStack

/- Original defining source a72ca018e6576bed732d71a9af71d7f04a78da27; prefix before theorem bad_sink_run. -/
namespace Fusion196.VerticalStack
open Agent107.FoldedTransducer Agent107.FoldedDFA

def numericPairOutputs : Nat → List Nat → List (Nat × List Nat)
| p,[] => [(p,[])]
| p,a::xs => (numericPortStep (11+a) p).flatMap fun (s,o) =>
    match o with
    | none => []
    | some r => (numericPairOutputs r xs).map fun (t,ys) => (t,(s-11)::ys)

theorem numeric_pair_outputs_complete {p r : Nat} {xs ys : List Nat}
    (h : NumericPairPrefix p xs ys r) : (r,ys) ∈ numericPairOutputs p xs := by
  induction h with
  | nil => simp [numericPairOutputs]
  | @cons p r t a b xs ys ht hp ih =>
    simp only [numericPairOutputs,List.mem_flatMap]
    refine ⟨(11+b,some r),ht,?_⟩
    simp only [List.mem_map]
    exact ⟨(t,ys),ih,by simp; omega⟩

def numericRowOutputs (p : Nat) (xs : List Nat) (c : Option Nat) :
    List (List Nat × Option Nat) :=
  (numericPairOutputs p xs).flatMap fun (r,zs) =>
    (numericPortStep (encodeCenter c) r).filterMap fun (t,o) =>
      match o with
      | none => some (zs++(numericFinish t).1,(numericFinish t).2)
      | some _ => none

theorem numeric_row_outputs_complete {p : Nat} {xs ys : List Nat} {c d : Option Nat}
    (h : NumericRow p xs c ys d) : (ys,d) ∈ numericRowOutputs p xs c := by
  obtain ⟨r,t,zs,hp,ht,he,hd⟩ := h
  simp only [numericRowOutputs,List.mem_flatMap]
  refine ⟨(r,zs),numeric_pair_outputs_complete hp,?_⟩
  simp only [List.mem_filterMap]
  exact ⟨(t,none),ht,by simp [he,hd]⟩

def numericCausalNext (k p : Nat) : CausalView → List CausalView
| .full xs c => (numericRowOutputs p xs c).map fun (ys,d) => causalView k ys d
| .truncated xs => (numericPairOutputs p xs).map fun (_,ys) => .truncated ys

theorem numeric_causal_next_complete {k p : Nat} {a b : CausalView}
    (h : NumericCausalStep k p a b) : b ∈ numericCausalNext k p a := by
  cases h with
  | full hr =>
    simp only [numericCausalNext,List.mem_map]
    exact ⟨_,numeric_row_outputs_complete hr,rfl⟩
  | truncated hp =>
    simp only [numericCausalNext,List.mem_map]
    exact ⟨_,numeric_pair_outputs_complete hp,rfl⟩

def numericCausalRun (k : Nat) : List Nat → List CausalView → List CausalView
| [],vs => vs
| p::ps,vs => numericCausalRun k ps (vs.flatMap (numericCausalNext k p))

theorem numeric_causal_run_complete {k : Nat} {ps : List Nat} {a b : CausalView}
    (h : NumericCausalTrace k ps a b) (vs : List CausalView) (ha : a∈vs) :
    b∈numericCausalRun k ps vs := by
  induction h generalizing vs with
  | nil => exact ha
  | cons hs ht ih =>
    exact ih _ (List.mem_flatMap.mpr ⟨_,ha,numeric_causal_next_complete hs⟩)

end Fusion196.VerticalStack

/- Original defining source 290f4a59615d207d080e2f16b29ef34a0be3fc55; all declarations. -/
namespace Fusion196.VerticalStack

def DigitBound (xs : List Nat) : Prop := ∀ a∈xs,a≤18

def CenterBound : Option Nat → Prop
| none => True
| some a => a≤18 ∧ a%2=0

def CausalViewBound (k : Nat) : CausalView → Prop
| .full xs c => xs.length≤k ∧ DigitBound xs ∧ CenterBound c
| .truncated xs => xs.length=k ∧ DigitBound xs

theorem numeric_pair_outputs_bounds {p r : Nat} {xs ys : List Nat}
    (hp : p<44) (hx : DigitBound xs)
    (h : (r,ys)∈numericPairOutputs p xs) :
    r<44 ∧ ys.length=xs.length ∧ DigitBound ys := by
  induction xs generalizing p r ys with
  | nil =>
    simp [numericPairOutputs] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hp,rfl,by simp [DigitBound]⟩
  | cons a xs ih =>
    simp only [numericPairOutputs,List.mem_flatMap] at h
    obtain ⟨⟨s,o⟩,hs,hr⟩ := h
    cases o with
    | none => simp at hr
    | some t =>
      have ha : a≤18 := hx a (by simp)
      have hb := numeric_port_bounds ⟨11+a,by omega⟩ ⟨p,hp⟩ (s,some t) hs
      have ht : t<44 := hb.2 t (by simp)
      simp only [List.mem_map] at hr
      obtain ⟨⟨r',zs⟩,hz,he⟩ := hr
      have hr0 : r'=r := congrArg Prod.fst he
      have hzs : (s-11)::zs=ys := congrArg Prod.snd he
      subst r'
      subst ys
      obtain ⟨hr,hl,hzb⟩ := ih ht (fun x hm=>hx x (by simp [hm])) hz
      refine ⟨hr,by simp [hl],?_⟩
      intro x hm
      rcases List.mem_cons.mp hm with rfl|hm
      · have := hb.1; omega
      · exact hzb x hm

theorem encode_center_bound {c : Option Nat} (h : CenterBound c) :
    encodeCenter c<11 := by
  cases c with
  | none => decide
  | some a =>
    simp only [CenterBound] at h
    simp [encodeCenter]
    omega

theorem numeric_finish_bounds {s : Nat} (hs : s<30) :
    DigitBound (numericFinish s).1 ∧ CenterBound (numericFinish s).2 := by
  by_cases h0 : s=0
  · simp [numericFinish,signalCode,h0,DigitBound,CenterBound]
  · by_cases h1 : s<11
    · simp [numericFinish,signalCode,h0,h1,DigitBound,CenterBound]
      omega
    · simp [numericFinish,signalCode,h0,h1,DigitBound,CenterBound]
      omega

theorem numeric_row_outputs_bounds {p : Nat} {xs ys : List Nat} {c d : Option Nat}
    (hp : p<44) (hx : DigitBound xs) (hc : CenterBound c)
    (h : (ys,d)∈numericRowOutputs p xs c) :
    DigitBound ys ∧ CenterBound d := by
  simp only [numericRowOutputs,List.mem_flatMap] at h
  obtain ⟨⟨r,zs⟩,hr,hout⟩ := h
  obtain ⟨hxr,hl,hzb⟩ := numeric_pair_outputs_bounds hp hx hr
  simp only [List.mem_filterMap] at hout
  obtain ⟨⟨t,o⟩,ht,he⟩ := hout
  cases o with
  | some a => simp at he
  | none =>
    have hc' := encode_center_bound hc
    have hb := numeric_port_bounds ⟨encodeCenter c,by omega⟩ ⟨r,hxr⟩ (t,none) ht
    obtain ⟨hdb,hcb⟩ := numeric_finish_bounds hb.1
    have h1 : zs++(numericFinish t).1=ys := congrArg Prod.fst (Option.some.inj he)
    have h2 : (numericFinish t).2=d := congrArg Prod.snd (Option.some.inj he)
    subst ys
    subst d
    refine ⟨?_,hcb⟩
    intro a hm
    rcases List.mem_append.mp hm with hm|hm
    · exact hzb a hm
    · exact hdb a hm

theorem causal_view_bound (k : Nat) {xs : List Nat} {c : Option Nat}
    (hx : DigitBound xs) (hc : CenterBound c) :
    CausalViewBound k (causalView k xs c) := by
  by_cases h : xs.length≤k
  · simp [causalView,h,CausalViewBound,hx,hc]
  · simp only [causalView,if_neg h,CausalViewBound]
    have hk : k≤xs.length := by omega
    refine ⟨by simp [List.length_take,Nat.min_eq_left hk],?_⟩
    intro a hm
    have : a∈xs.take k++xs.drop k := List.mem_append_left _ hm
    exact hx a (by simpa using this)

theorem numeric_causal_next_bound {k p : Nat} {a b : CausalView}
    (hp : p<44) (ha : CausalViewBound k a)
    (h : b∈numericCausalNext k p a) : CausalViewBound k b := by
  cases a with
  | full xs c =>
    simp only [numericCausalNext,List.mem_map] at h
    obtain ⟨⟨ys,d⟩,hr,rfl⟩ := h
    obtain ⟨_,hx,hc⟩ := ha
    obtain ⟨hy,hd⟩ := numeric_row_outputs_bounds hp hx hc hr
    exact causal_view_bound k hy hd
  | truncated xs =>
    simp only [numericCausalNext,List.mem_map] at h
    obtain ⟨⟨r,ys⟩,hr,rfl⟩ := h
    obtain ⟨hl,hx⟩ := ha
    obtain ⟨_,hys,hy⟩ := numeric_pair_outputs_bounds hp hx hr
    exact ⟨hys.trans hl,hy⟩

theorem numeric_causal_run_bound {k : Nat} {ps : List Nat} {vs : List CausalView}
    (hp : ∀ p∈ps,p<44) (hv : ∀ a∈vs,CausalViewBound k a) :
    ∀ b∈numericCausalRun k ps vs,CausalViewBound k b := by
  induction ps generalizing vs with
  | nil => exact hv
  | cons p ps ih =>
    simp only [numericCausalRun]
    apply ih (fun q hq=>hp q (by simp [hq]))
    intro a ha
    obtain ⟨b,hb,hn⟩ := List.mem_flatMap.mp ha
    exact numeric_causal_next_bound (hp p (by simp)) (hv b hb) hn

#print axioms numeric_causal_run_bound

end Fusion196.VerticalStack

/- Original defining source 7f1e8ee77e825a263673194463e66a04b149f0f2; prefix before theorem bad_view_accepts_some_tail. -/
namespace Fusion196.VerticalStack
open Agent107.FoldedTransducer Agent107.FoldedDFA

theorem numeric_pair_step_sound {p a s r : Nat} (hp : p<44) (ha : a≤18)
    (h : (s,some r)∈numericPortStep (11+a) p) :
    r<44 ∧ 11≤s ∧ Transition (portCode p) a (portCode r) ∧
      s-11=emit (portCode p) a (portCode r).high := by
  have hb := numeric_port_bounds ⟨11+a,by omega⟩ ⟨p,hp⟩ (s,some r) h
  have hsig : signalCode (11+a)=Signal.pair a := by
    have h0 : 11+a≠0 := by omega
    have h1 : ¬11+a<11 := by omega
    simp [signalCode,h0,h1]; omega
  have hm : (signalCode s,some (portCode r)) ∈ semanticPortStep (Signal.pair a) (portCode p) := by
    rw [←hsig,←numeric_port_exact ⟨11+a,by omega⟩ ⟨p,hp⟩]
    exact List.mem_map.mpr ⟨(s,some r),h,rfl⟩
  obtain ⟨t,ht,he,hr⟩ := (semantic_pair_mem _ _ _ _).mp hm
  simp at hr
  subst t
  have hlow : 11≤s := by
    unfold signalCode at he
    split at he
    · contradiction
    · split at he
      · contradiction
      · omega
  have h0 : s≠0 := by omega
  have h1 : ¬s<11 := by omega
  simp [signalCode,h0,h1] at he
  exact ⟨hb.2 r (by simp),hlow,ht,he⟩

theorem numeric_pair_outputs_sound {p r : Nat} {xs ys : List Nat}
    (hp : p<44) (hx : DigitBound xs)
    (h : (r,ys)∈numericPairOutputs p xs) :
    r<44 ∧ PairPrefix (portCode p) xs ys (portCode r) := by
  induction xs generalizing p r ys with
  | nil =>
    simp [numericPairOutputs] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hp,PairPrefix.nil _⟩
  | cons a xs ih =>
    simp only [numericPairOutputs,List.mem_flatMap] at h
    obtain ⟨⟨s,o⟩,hs,hr⟩ := h
    cases o with
    | none => simp at hr
    | some t =>
      obtain ⟨ht,hl,hh,he⟩ := numeric_pair_step_sound hp (hx a (by simp)) hs
      simp only [List.mem_map] at hr
      obtain ⟨⟨r',zs⟩,hz,heq⟩ := hr
      have h1 : r'=r := congrArg Prod.fst heq
      have h2 : (s-11)::zs=ys := congrArg Prod.snd heq
      subst r'
      subst ys
      obtain ⟨hxr,hp'⟩ := ih ht (fun x hm=>hx x (by simp [hm])) hz
      rw [he]
      exact ⟨hxr,PairPrefix.cons hh hp'⟩

theorem center_code_exact {c : Option Nat} (hc : CenterBound c) :
    signalCode (encodeCenter c)=Signal.center c := by
  cases c with
  | none => rfl
  | some a =>
    simp only [CenterBound] at hc
    have ha : 1+a/2<11 := by omega
    have h0 : 1+a/2≠0 := by omega
    simp [encodeCenter,signalCode,h0,ha]
    omega

theorem numeric_terminal_sound {p t : Nat} {c : Option Nat}
    (hp : p<44) (hc : CenterBound c)
    (h : (t,none)∈numericPortStep (encodeCenter c) p) :
    Terminal (portCode p) c ∧
    numericFinish t=((terminalExtra (portCode p) c).toList,terminalCenter (portCode p) c) := by
  have hc' := encode_center_bound hc
  have hm : (signalCode t,none) ∈ semanticPortStep (Signal.center c) (portCode p) := by
    rw [←center_code_exact hc,←numeric_port_exact ⟨encodeCenter c,by omega⟩ ⟨p,hp⟩]
    exact List.mem_map.mpr ⟨(t,none),h,rfl⟩
  obtain ⟨ht,he,_⟩ := (semantic_center_mem _ _ _ _).mp hm
  refine ⟨ht,?_⟩
  rw [numericFinish,he]
  cases hx : terminalExtra (portCode p) c with
  | none => simp [afterTerminal,hx]
  | some a => simp [afterTerminal,hx,extra_center_none _ _ _ hx]

theorem pair_prefix_row_done {p r : State} {xs ys : List Nat} {c : Option Nat}
    (h : PairPrefix p xs ys r) (ht : Terminal r c) :
    Row p xs c (ys++(terminalExtra r c).toList) (terminalCenter r c) := by
  induction h with
  | nil => exact Row.done ht
  | cons he hp ih => exact Row.cons he (ih ht)

theorem numeric_row_outputs_sound {p : Nat} {xs ys : List Nat} {c d : Option Nat}
    (hp : p<44) (hx : DigitBound xs) (hc : CenterBound c)
    (h : (ys,d)∈numericRowOutputs p xs c) :
    Row (portCode p) xs c ys d := by
  simp only [numericRowOutputs,List.mem_flatMap] at h
  obtain ⟨⟨r,zs⟩,hr,hout⟩ := h
  obtain ⟨hxr,hp'⟩ := numeric_pair_outputs_sound hp hx hr
  simp only [List.mem_filterMap] at hout
  obtain ⟨⟨t,o⟩,ht,he⟩ := hout
  cases o with
  | some a => simp at he
  | none =>
    obtain ⟨ht',hf⟩ := numeric_terminal_sound hxr hc ht
    have h1 : zs++(numericFinish t).1=ys := congrArg Prod.fst (Option.some.inj he)
    have h2 : (numericFinish t).2=d := congrArg Prod.snd (Option.some.inj he)
    rw [hf] at h1 h2
    rw [←h1,←h2]
    exact pair_prefix_row_done hp' ht'

theorem numeric_causal_next_sound {k p : Nat} {a b : CausalView}
    (hp : p<44) (ha : CausalViewBound k a)
    (h : b∈numericCausalNext k p a) : CausalStep k (portCode p) a b := by
  cases a with
  | full xs c =>
    obtain ⟨_,hx,hc⟩ := ha
    simp only [numericCausalNext,List.mem_map] at h
    obtain ⟨⟨ys,d⟩,hr,rfl⟩ := h
    exact CausalStep.full (numeric_row_outputs_sound hp hx hc hr)
  | truncated xs =>
    obtain ⟨_,hx⟩ := ha
    simp only [numericCausalNext,List.mem_map] at h
    obtain ⟨⟨r,ys⟩,hr,rfl⟩ := h
    exact CausalStep.truncated (numeric_pair_outputs_sound hp hx hr).2

theorem numeric_causal_run_sound {k : Nat} {ps : List Nat} {vs : List CausalView}
    (hp : ∀ p∈ps,p<44) (hv : ∀ a∈vs,CausalViewBound k a)
    {b : CausalView} (h : b∈numericCausalRun k ps vs) :
    ∃ a∈vs,CausalTrace k (ps.map portCode) a b := by
  induction ps generalizing vs with
  | nil => exact ⟨b,h,CausalTrace.nil _⟩
  | cons p ps ih =>
    have hp0 := hp p (by simp)
    have hnext : ∀ a∈vs.flatMap (numericCausalNext k p),CausalViewBound k a := by
      intro a ha
      obtain ⟨z,hz,hn⟩ := List.mem_flatMap.mp ha
      exact numeric_causal_next_bound hp0 (hv z hz) hn
    obtain ⟨a,ha,ht⟩ := ih (fun q hq=>hp q (by simp [hq])) hnext h
    obtain ⟨z,hz,hn⟩ := List.mem_flatMap.mp ha
    exact ⟨z,hz,CausalTrace.cons (numeric_causal_next_sound hp0 (hv z hz) hn) ht⟩

end Fusion196.VerticalStack

/- Original defining source 39e9257aa6afafd73f46618131796762b01e6b3c; all declarations. -/
namespace Fusion196.VerticalStack
open Agent107.FoldedTransducer Agent107.FoldedDFA

def prependView (a : Nat) : CausalView → CausalView
| .full xs c => .full (a::xs) c
| .truncated xs => .truncated (a::xs)

theorem prepend_causal_view (k a : Nat) (xs : List Nat) (c : Option Nat) :
    prependView a (causalView k xs c)=causalView (k+1) (a::xs) c := by
  by_cases h : xs.length≤k
  · have h' : (a::xs).length≤k+1 := by simp; omega
    simp [causalView,h,h',prependView]
  · have h' : ¬(a::xs).length≤k+1 := by simp; omega
    simp [causalView,h,h',prependView]

theorem prepend_causal_step {k a : Nat} {p r : State} {v w : CausalView}
    (ht : Transition p a r) (h : CausalStep k r v w) :
    CausalStep (k+1) p (prependView a v) (prependView (emit p a r.high) w) := by
  cases h with
  | full hr =>
    rw [prepend_causal_view]
    exact CausalStep.full (Row.cons ht hr)
  | truncated hp =>
    exact CausalStep.truncated (PairPrefix.cons ht hp)

theorem column_lift_causal {k a b : Nat} {ps rs : List State} {v w : CausalView}
    (hc : Column ps a rs b) (ht : CausalTrace k rs v w) :
    CausalTrace (k+1) ps (prependView a v) (prependView b w) := by
  induction hc generalizing v w with
  | nil =>
    cases ht
    exact CausalTrace.nil _
  | cons hcol hrest ih =>
    cases ht with
    | cons hs ht =>
      exact CausalTrace.cons (prepend_causal_step hcol hs) (ih ht)

/-- The exact deleted spatial column shifts the causal view by one.
No bound on time horizon or physical width is assumed. -/
theorem scan_center_lift_causal {k b : Nat} {c : Option Nat}
    {ps rs : List State} {v : CausalView}
    (hs : Scan (.center c) ps (.pair b) rs)
    (ht : CausalTrace k rs (.full [] none) v) :
    CausalTrace (k+1) ps (.full [] c) (prependView b v) := by
  induction ps generalizing c b rs with
  | nil => cases hs
  | cons p ps ih =>
    cases hs with
    | terminal hterm hscan =>
      cases he : terminalExtra p c with
      | none =>
        have hscan' : Scan (.center (terminalCenter p c)) ps (.pair b) rs := by
          simpa [afterTerminal,he] using hscan
        have hrow : Row p [] c [] (terminalCenter p c) := by
          simpa [he] using Row.done hterm
        have hstep : CausalStep (k+1) p (.full [] c) (.full [] (terminalCenter p c)) := by
          simpa [causalView] using CausalStep.full (k:=k+1) hrow
        exact CausalTrace.cons hstep (ih hscan' ht)
      | some a =>
        have hscan' : Scan (.pair a) ps (.pair b) rs := by
          simpa [afterTerminal,he] using hscan
        obtain ⟨y,hy,hcol⟩ := scan_pair_forward hscan'
        cases hy
        have hrow : Row p [] c [a] none := by
          simpa [he,extra_center_none _ _ _ he] using Row.done hterm
        have hstep : CausalStep (k+1) p (.full [] c) (.full [a] none) := by
          simpa [causalView] using CausalStep.full (k:=k+1) hrow
        exact CausalTrace.cons hstep (column_lift_causal hcol ht)

theorem prepend_view_may_accept {N : Nat} (M : DFA N) (u : Fin N) (b : Nat)
    {v : CausalView} (h : ViewMayAccept M (M.step u b) v) :
    ViewMayAccept M u (prependView b v) := by
  cases v with
  | full xs c =>
    simpa [ViewMayAccept,prependView,DFA.run_cons] using h
  | truncated xs =>
    obtain ⟨tail,d,hf⟩ := h
    exact ⟨tail,d,by simpa [prependView,DFA.run_cons] using hf⟩

theorem delete_causal_lift {N : Nat} (M : DFA N) (k : Nat)
    {ps rs : List State} {u v : Fin N} (hs : DeleteStep M none ps u rs v)
    (ht : CausalPossible M k rs v) :
    CausalPossible M (k+1) ps u := by
  obtain ⟨b,hscan,rfl⟩ := hs
  obtain ⟨w,htrace,haccept⟩ := ht
  exact ⟨prependView b w,scan_center_lift_causal hscan htrace,
    prepend_view_may_accept M u b haccept⟩

/-- Shrinking the view permits more possible completions, never fewer. -/
def shrinkView (k : Nat) : CausalView → CausalView
| .full xs c => causalView k xs c
| .truncated xs => .truncated (xs.take k)

theorem shrink_causal_view {k j : Nat} (h : k≤j) (xs : List Nat) (c : Option Nat) :
    shrinkView k (causalView j xs c)=causalView k xs c := by
  by_cases hj : xs.length≤j
  · simp [causalView,hj,shrinkView]
  · have hk : ¬xs.length≤k := by omega
    simp [causalView,hj,hk,shrinkView,List.take_take,Nat.min_eq_left h]

theorem pair_prefix_take {p r : State} {xs ys : List Nat}
    (h : PairPrefix p xs ys r) (k : Nat) :
    ∃ t, PairPrefix p (xs.take k) (ys.take k) t := by
  induction k generalizing p r xs ys with
  | zero => exact ⟨p,PairPrefix.nil p⟩
  | succ k ih =>
    cases h with
    | nil => exact ⟨p,PairPrefix.nil p⟩
    | cons hs hp =>
      obtain ⟨t,ht⟩ := ih hp
      exact ⟨t,PairPrefix.cons hs ht⟩

theorem shrink_causal_step {k j : Nat} (hkj : k≤j)
    {p : State} {a b : CausalView} (h : CausalStep j p a b) :
    CausalStep k p (shrinkView k a) (shrinkView k b) := by
  cases h with
  | full hr =>
    rw [shrink_causal_view hkj]
    exact row_causal_step k hr
  | truncated hp =>
    obtain ⟨t,ht⟩ := pair_prefix_take hp k
    exact CausalStep.truncated ht

theorem shrink_causal_trace {k j : Nat} (hkj : k≤j)
    {ps : List State} {a b : CausalView} (h : CausalTrace j ps a b) :
    CausalTrace k ps (shrinkView k a) (shrinkView k b) := by
  induction h with
  | nil => exact CausalTrace.nil _
  | cons hs ht ih => exact CausalTrace.cons (shrink_causal_step hkj hs) ih

theorem shrink_view_may_accept {N : Nat} (M : DFA N) (u : Fin N) (k : Nat)
    {v : CausalView} (h : ViewMayAccept M u v) :
    ViewMayAccept M u (shrinkView k v) := by
  cases v with
  | full xs c => exact causal_view_may_accept M u k xs c h
  | truncated xs =>
    obtain ⟨tail,d,hf⟩ := h
    refine ⟨xs.drop k++tail,d,?_⟩
    simpa [shrinkView,← List.append_assoc,List.take_append_drop] using hf

theorem causal_possible_mono {N : Nat} (M : DFA N) {k j : Nat}
    (hkj : k≤j) {ps : List State} {u : Fin N}
    (h : CausalPossible M j ps u) : CausalPossible M k ps u := by
  obtain ⟨v,ht,hv⟩ := h
  exact ⟨shrinkView k v,by simpa [shrinkView,causalView] using shrink_causal_trace hkj ht,
    shrink_view_may_accept M u k hv⟩

/-- Same-size causal viability is backward closed under every true deletion.
Consequently dead_k is a globally forward-closed safe language. -/
theorem delete_causal_backward {N : Nat} (M : DFA N) (k : Nat)
    {ps rs : List State} {u v : Fin N} (hs : DeleteStep M none ps u rs v)
    (ht : CausalPossible M k rs v) :
    CausalPossible M k ps u :=
  causal_possible_mono M (by omega : k≤k+1) (delete_causal_lift M k hs ht)

theorem two_delete_causal_lift {N : Nat} (M : DFA N) (k : Nat)
    {ps rs ts : List State} {u v w : Fin N}
    (hs : DeleteStep M none ps u rs v)
    (ht : DeleteStep M none rs v ts w)
    (hl : CausalPossible M k ts w) :
    CausalPossible M (k+2) ps u :=
  delete_causal_lift M (k+1) hs (delete_causal_lift M k ht hl)

theorem causal_dead_delete_closed {N : Nat} (M : DFA N) (k : Nat)
    {ps rs : List State} {u v : Fin N} (hs : DeleteStep M none ps u rs v)
    (hd : ¬ CausalPossible M k ps u) : ¬ CausalPossible M k rs v := by
  intro h
  exact hd (delete_causal_backward M k hs h)

#print axioms two_delete_causal_lift
#print axioms causal_dead_delete_closed

end Fusion196.VerticalStack

#print axioms Fusion196.VerticalStack.numeric_causal_run_sound
#print axioms Fusion196.VerticalStack.causal_trace_numeric_complete
