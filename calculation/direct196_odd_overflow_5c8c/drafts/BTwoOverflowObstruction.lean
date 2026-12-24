import P196.Direct196Overflow.ZeroGapBFull
import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
A necessary product for an even-source overflow, a second overflow, and a
nongrowth step into the complete symmetric B middle. The finite invariant
has twelve affine port rows. It is a relaxation of the exact 67-state
product; its 68 bounded port assignments are not occurrence claims.
All physical transitions and centre predicates remain the original
Agent107 definitions. No actual196 history is assumed in this module.
-/
namespace Direct196Overflow.BTwoOverflowObstruction

open Agent107.FoldedTransducer (Transition emit initial nextState)
open ZeroGapBFull (Edge)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

abbrev FState := Agent107.FoldedTransducer.State
abbrev GState := ZeroGapBSecond.State

structure State where
  first : FState
  second : FState
  third : FState
  left : GState
  right : GState

/-- Three original transitions on the same emitted coefficients. -/
def RawStep (a y : Nat) (p o n p' o' n' : FState) : Prop :=
  Transition p a p' ∧
  Transition o (emit p a p'.high) o' ∧
  Transition n (emit o (emit p a p'.high) o'.high) n' ∧
  emit n (emit o (emit p a p'.high) o'.high) n'.high = y

/-- The right grammar edge is read backwards toward the physical centre. -/
def Step (s : State) (a : Nat) (t : State) : Prop :=
  ∃ y, RawStep a y s.first s.second s.third t.first t.second t.third ∧
    Edge s.left y t.left ∧ Edge t.right y s.right

/-- Begin after the two fixed target coefficients2,17. -/
def PrefixTwo (s : State) : Prop :=
  s.left = ZeroGapBSecond.State.s11 ∧ s.right = ZeroGapBSecond.State.s11 ∧
    ∃ a b : Nat, ∃ p o n : FState,
      RawStep a 2 (initial 1) (initial 1) (initial 0) p o n ∧
      RawStep b 17 p o n s.first s.second s.third

def lastInput (p o : FState) : Nat :=
  (2 * p.delay.toNat + o.low) % 10 + o.delay.toNat

/-- Both original overflow centres and the last actual nongrowth
transition are retained. The two grammar states meet after that letter. -/
def Terminal (s : State) : Prop :=
  Agent107.FoldedTransducer.Terminal s.first none ∧
  Agent107.FoldedTransducer.Terminal s.second
    (some (2 * s.first.delay.toNat)) ∧
  ∃ n' : FState, ∃ g : GState,
    Transition s.third (lastInput s.first s.second) n' ∧
    Agent107.FoldedTransducer.Terminal n' none ∧
    Edge s.left (emit s.third (lastInput s.first s.second) n'.high) g ∧
    Edge g (emit s.third (lastInput s.first s.second) n'.high) s.right

structure Ports where
  pl : Nat
  ph : Nat
  pd : Nat
  ol : Nat
  oh : Nat
  od : Nat
  nl : Nat
  nh : Nat
  deriving DecidableEq

def ports (p o n : FState) : Ports :=
  ⟨p.low,p.high,p.delay.toNat,o.low,o.high,o.delay.toNat,n.low,n.high⟩

def Bounded (u : Ports) : Prop :=
  u.pl ≤ 1 ∧ u.ph ≤ 1 ∧ u.pd ≤ 9 ∧
  u.ol ≤ 1 ∧ u.oh ≤ 1 ∧ u.od ≤ 9 ∧ u.nl ≤ 1 ∧ u.nh ≤ 1

def Modes (p o n : FState) : Prop :=
  p.overflow = 1 ∧ o.overflow = 1 ∧ n.overflow = 0

def firstOut (u : Ports) (a : Nat) : Nat := (a + u.pl) % 10 + u.pd
def secondOut (u : Ports) (a : Nat) : Nat :=
  (firstOut u a + u.ol) % 10 + u.od
def output (u : Ports) (a e : Nat) : Nat :=
  (secondOut u a + u.nl) % 10 + (secondOut u a + e) % 10

def Controls (u : Ports) (a b c e : Nat) : Prop :=
  a ≤ 18 ∧ b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧
  (a + b) / 10 = u.ph ∧
  (firstOut u a + c) / 10 = u.oh ∧
  (secondOut u a + e) / 10 = u.nh

instance (u : Ports) (a b c e : Nat) : Decidable (Controls u a b c e) := by
  unfold Controls
  infer_instance

def advance (u : Ports) (a b c e : Nat) : Ports :=
  ⟨(a + u.pl) / 10,b,(a + b) % 10,
    (firstOut u a + u.ol) / 10,c,(firstOut u a + c) % 10,
    (secondOut u a + u.nl) / 10,e⟩

def reflect : GState → GState
  | .s00 => .s00
  | .s01 => .s10
  | .s11 => .s11
  | .s10 => .s01

structure Row where
  firstBalance : Nat
  secondBalance : Nat
  secondLow : Nat
  thirdLow : Nat
  thirdHigh : Nat
  grammar : GState

/-- Balances are shifted by1, so no truncated signed subtraction occurs. -/
def rows : List Row :=
  [⟨9,8,0,0,1,.s11⟩,
   ⟨2,0,0,1,0,.s10⟩,
   ⟨9,0,0,1,0,.s10⟩,
   ⟨0,3,1,0,1,.s00⟩,
   ⟨4,3,1,0,1,.s00⟩,
   ⟨7,6,1,0,0,.s10⟩,
   ⟨4,11,1,0,1,.s10⟩,
   ⟨2,5,0,1,1,.s10⟩,
   ⟨7,11,1,0,1,.s10⟩,
   ⟨11,3,0,1,0,.s00⟩,
   ⟨7,8,0,1,1,.s00⟩,
   ⟨8,5,1,1,1,.s01⟩]

def rowMatches (r : Row) (u : Ports) (g : GState) : Bool :=
  (u.pd + u.pl + 1 == r.firstBalance + u.ph) &&
  (u.od + u.ol + 1 == r.secondBalance + u.oh) &&
  (u.ol == r.secondLow) && (u.nl == r.thirdLow) &&
  (u.nh == r.thirdHigh) && decide (g = r.grammar)

def goodPorts (u : Ports) (g : GState) : Bool :=
  rows.any (fun r => rowMatches r u g)

def Good (s : State) : Prop :=
  Modes s.first s.second s.third ∧
  Bounded (ports s.first s.second s.third) ∧
  goodPorts (ports s.first s.second s.third) s.left = true ∧
  s.right = reflect s.left

private def decode (g : Fin 4) : GState :=
  match g.val with
  | 0 => .s00
  | 1 => .s01
  | 2 => .s11
  | _ => .s10

private def encode : GState → Fin 4
  | .s00 => ⟨0,by decide⟩
  | .s01 => ⟨1,by decide⟩
  | .s11 => ⟨2,by decide⟩
  | .s10 => ⟨3,by decide⟩

private theorem decode_encode (g : GState) : decode (encode g) = g := by
  cases g <;> rfl

private def finitePorts (pl ph : Fin 2) (pd : Fin 10)
    (ol oh : Fin 2) (od : Fin 10) (nl nh : Fin 2) : Ports :=
  ⟨pl.val,ph.val,pd.val,ol.val,oh.val,od.val,nl.val,nh.val⟩

private def initialPorts : Ports := ⟨0,1,1,0,1,1,0,0⟩

instance (g j : GState) (a : Nat) : Decidable (Edge g a j) := by
  unfold Edge
  infer_instance

private def ClosedAt (g : GState) : Prop :=
  ∀ (pl ph : Fin 2) (pd : Fin 10) (ol oh : Fin 2)
      (od : Fin 10) (nl nh : Fin 2),
    let u := finitePorts pl ph pd ol oh od nl nh
    goodPorts u g = true →
    ∀ (a : Fin 19) (b c e : Fin 2) (j : Fin 4),
      Controls u a.val b.val c.val e.val →
      Edge g (output u a.val e.val) (decode j) →
      goodPorts (advance u a.val b.val c.val e.val) (decode j) = true

private theorem closed00 : ClosedAt ZeroGapBSecond.State.s00 := by
  unfold ClosedAt
  decide +kernel

private theorem closed01 : ClosedAt ZeroGapBSecond.State.s01 := by
  unfold ClosedAt
  decide +kernel

private theorem closed11 : ClosedAt ZeroGapBSecond.State.s11 := by
  unfold ClosedAt
  decide +kernel

private theorem closed10 : ClosedAt ZeroGapBSecond.State.s10 := by
  unfold ClosedAt
  decide +kernel

private theorem prefix_checked :
    ∀ (a : Fin 19) (b c e : Fin 2),
      Controls initialPorts a.val b.val c.val e.val →
      output initialPorts a.val e.val = 2 →
      ∀ (x : Fin 19) (f g h : Fin 2),
        Controls (advance initialPorts a.val b.val c.val e.val)
          x.val f.val g.val h.val →
        output (advance initialPorts a.val b.val c.val e.val)
          x.val h.val = 17 →
        goodPorts (advance (advance initialPorts a.val b.val c.val e.val)
          x.val f.val g.val h.val) ZeroGapBSecond.State.s11 = true := by
  decide +kernel

private def centreInput (u : Ports) : Nat :=
  (2 * u.pd + u.ol) % 10 + u.od

private def centreOutput (u : Ports) (e : Nat) : Nat :=
  (centreInput u + u.nl) % 10 + (centreInput u + e) % 10

private def CanClose (u : Ports) (g : GState) (e : Nat) (j : GState) : Prop :=
  u.pl = u.ph ∧
  (2 * u.pd + u.ol) / 10 = u.oh ∧
  (centreInput u + e) / 10 = u.nh ∧
  (centreInput u + u.nl) / 10 = e ∧
  Edge g (centreOutput u e) j ∧ Edge j (centreOutput u e) (reflect g)

instance (u : Ports) (g : GState) (e : Nat) (j : GState) :
    Decidable (CanClose u g e j) := by
  unfold CanClose
  infer_instance

private def NoTerminalAt (g : GState) : Prop :=
  ∀ (pl ph : Fin 2) (pd : Fin 10) (ol oh : Fin 2)
      (od : Fin 10) (nl nh : Fin 2),
    let u := finitePorts pl ph pd ol oh od nl nh
    goodPorts u g = true →
    ∀ (e : Fin 2) (j : Fin 4), ¬ CanClose u g e.val (decode j)

private theorem terminal00 : NoTerminalAt ZeroGapBSecond.State.s00 := by
  unfold NoTerminalAt
  decide +kernel

private theorem terminal01 : NoTerminalAt ZeroGapBSecond.State.s01 := by
  unfold NoTerminalAt
  decide +kernel

private theorem terminal11 : NoTerminalAt ZeroGapBSecond.State.s11 := by
  unfold NoTerminalAt
  decide +kernel

private theorem terminal10 : NoTerminalAt ZeroGapBSecond.State.s10 := by
  unfold NoTerminalAt
  decide +kernel

private theorem advance_bounded (u : Ports) (a b c e : Nat)
    (hu : Bounded u) (hc : Controls u a b c e) :
    Bounded (advance u a b c e) := by
  rcases hu with ⟨hpl,hph,hpd,hol,hoh,hod,hnl,hnh⟩
  rcases hc with ⟨ha,hb,hc,he,_,_,_⟩
  have hxmod := Nat.mod_lt (a + u.pl) (by decide : 0 < 10)
  have hx : firstOut u a ≤ 18 := by
    unfold firstOut
    omega
  have hymod := Nat.mod_lt (firstOut u a + u.ol) (by decide : 0 < 10)
  have hy : secondOut u a ≤ 18 := by
    unfold secondOut
    omega
  have hpmod := Nat.mod_lt (a + b) (by decide : 0 < 10)
  have homod := Nat.mod_lt (firstOut u a + c) (by decide : 0 < 10)
  change (a + u.pl) / 10 ≤ 1 ∧ b ≤ 1 ∧ (a + b) % 10 ≤ 9 ∧
    (firstOut u a + u.ol) / 10 ≤ 1 ∧ c ≤ 1 ∧
    (firstOut u a + c) % 10 ≤ 9 ∧
    (secondOut u a + u.nl) / 10 ≤ 1 ∧ e ≤ 1
  exact ⟨by omega,hb,by omega,by omega,hc,by omega,by omega,he⟩

private theorem closed_numeric (u : Ports) (g j : GState)
    (a b c e : Nat) (hu : Bounded u)
    (hg : goodPorts u g = true) (hc : Controls u a b c e)
    (hedge : Edge g (output u a e) j) :
    goodPorts (advance u a b c e) j = true := by
  rcases hu with ⟨hpl,hph,hpd,hol,hoh,hod,hnl,hnh⟩
  have hb := hc.2.1
  have hcbit := hc.2.2.1
  have he := hc.2.2.2.1
  have ha := hc.1
  have hcheck : ClosedAt g := by
    cases g with
    | s00 => exact closed00
    | s01 => exact closed01
    | s11 => exact closed11
    | s10 => exact closed10
  have hj : Edge g (output u a e) (decode (encode j)) := by
    simpa only [decode_encode] using hedge
  have h := hcheck
    ⟨u.pl,by omega⟩ ⟨u.ph,by omega⟩ ⟨u.pd,by omega⟩
    ⟨u.ol,by omega⟩ ⟨u.oh,by omega⟩ ⟨u.od,by omega⟩
    ⟨u.nl,by omega⟩ ⟨u.nh,by omega⟩ hg
    ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨e,by omega⟩
    (encode j) hc hj
  simpa only [decode_encode] using h

private theorem prefix_numeric (a b c e x f g h : Nat)
    (hfirst : Controls initialPorts a b c e)
    (hyfirst : output initialPorts a e = 2)
    (hsecond : Controls (advance initialPorts a b c e) x f g h)
    (hysecond : output (advance initialPorts a b c e) x h = 17) :
    goodPorts (advance (advance initialPorts a b c e) x f g h)
      ZeroGapBSecond.State.s11 = true := by
  have ha := hfirst.1
  have hb := hfirst.2.1
  have hc := hfirst.2.2.1
  have he := hfirst.2.2.2.1
  have hx := hsecond.1
  have hf := hsecond.2.1
  have hg := hsecond.2.2.1
  have hh := hsecond.2.2.2.1
  exact prefix_checked
    ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨e,by omega⟩
    hfirst hyfirst ⟨x,by omega⟩ ⟨f,by omega⟩ ⟨g,by omega⟩
    ⟨h,by omega⟩ hsecond hysecond

private theorem terminal_numeric (u : Ports) (g j : GState) (e : Nat)
    (hu : Bounded u) (hg : goodPorts u g = true)
    (he : e ≤ 1) (hclose : CanClose u g e j) : False := by
  rcases hu with ⟨hpl,hph,hpd,hol,hoh,hod,hnl,hnh⟩
  have hcheck : NoTerminalAt g := by
    cases g with
    | s00 => exact terminal00
    | s01 => exact terminal01
    | s11 => exact terminal11
    | s10 => exact terminal10
  have hj : CanClose u g e (decode (encode j)) := by
    simpa only [decode_encode] using hclose
  exact hcheck
    ⟨u.pl,by omega⟩ ⟨u.ph,by omega⟩ ⟨u.pd,by omega⟩
    ⟨u.ol,by omega⟩ ⟨u.oh,by omega⟩ ⟨u.od,by omega⟩
    ⟨u.nl,by omega⟩ ⟨u.nh,by omega⟩ hg
    ⟨e,by omega⟩ (encode j) hj

private theorem reflected_successor (g j k : GState) (y : Nat)
    (hl : Edge g y j) (hr : Edge k y (reflect g)) :
    k = reflect j := by
  cases g <;> cases j <;> cases k <;>
    simp_all [Edge,ZeroGapBSecond.edges,reflect]

/-- Numeric ports are a projection of the original transition relation,
not a replacement recurrence. -/
private theorem raw_step_data (a y : Nat) (p o n p' o' n' : FState)
    (hm : Modes p o n) (hs : RawStep a y p o n p' o' n') :
    Controls (ports p o n) a p'.high o'.high n'.high ∧
    output (ports p o n) a n'.high = y ∧
    ports p' o' n' = advance (ports p o n) a p'.high o'.high n'.high ∧
    Modes p' o' n' := by
  rcases hm with ⟨hpO,hoO,hnO⟩
  rcases hs with ⟨hp,ho,hn,hy⟩
  have hex : emit p a p'.high = firstOut (ports p o n) a := by
    simp [emit,hpO,firstOut,ports]
  have hey : emit o (emit p a p'.high) o'.high =
      secondOut (ports p o n) a := by
    rw [hex]
    simp [emit,hoO,secondOut,ports]
  have hpl : p'.low = (a + p.low) / 10 := by
    simpa [nextState] using
      congrArg (fun s : FState => s.low) hp.2.2.2.2
  have hpd : p'.delay.toNat = (a + p'.high) % 10 := by
    simpa [nextState,hpO] using
      congrArg (fun s : FState => s.delay.toNat) hp.2.2.2.2
  have hol : o'.low = (firstOut (ports p o n) a + o.low) / 10 := by
    simpa only [nextState,hex] using
      congrArg (fun s : FState => s.low) ho.2.2.2.2
  have hod : o'.delay.toNat =
      (firstOut (ports p o n) a + o'.high) % 10 := by
    simpa [nextState,hoO,hex] using
      congrArg (fun s : FState => s.delay.toNat) ho.2.2.2.2
  have hnl : n'.low = (secondOut (ports p o n) a + n.low) / 10 := by
    simpa only [nextState,hey] using
      congrArg (fun s : FState => s.low) hn.2.2.2.2
  have hpO' : p'.overflow = 1 := by
    simpa [nextState,hpO] using
      congrArg (fun s : FState => s.overflow) hp.2.2.2.2
  have hoO' : o'.overflow = 1 := by
    simpa [nextState,hoO] using
      congrArg (fun s : FState => s.overflow) ho.2.2.2.2
  have hnO' : n'.overflow = 0 := by
    simpa [nextState,hnO] using
      congrArg (fun s : FState => s.overflow) hn.2.2.2.2
  have hcontrols : Controls (ports p o n) a p'.high o'.high n'.high := by
    refine ⟨hp.1,hp.2.2.1,ho.2.2.1,hn.2.2.1,hp.2.2.2.1,?_,?_⟩
    · simpa only [hex] using ho.2.2.2.1
    · simpa only [hey] using hn.2.2.2.1
  rw [hey] at hy
  have hnEmit : emit n (secondOut (ports p o n) a) n'.high =
      output (ports p o n) a n'.high := by
    simp [emit,hnO,output,ports]
  refine ⟨hcontrols,hnEmit.symm.trans hy,?_,hpO',hoO',hnO'⟩
  simp only [ports,advance,hpl,hpd,hol,hod,hnl]

/-- The original two fixed output letters establish the affine invariant. -/
theorem prefix_two_good (s : State) (hs : PrefixTwo s) : Good s := by
  rcases hs with ⟨hl,hr,a,b,p,o,n,hfirst,hsecond⟩
  have hm0 : Modes (initial 1) (initial 1) (initial 0) := by
    constructor
    · rfl
    constructor <;> rfl
  obtain ⟨hc1,he1,hp1,hm1⟩ :=
    raw_step_data a 2 (initial 1) (initial 1) (initial 0) p o n hm0 hfirst
  change Controls initialPorts a p.high o.high n.high at hc1
  change output initialPorts a n.high = 2 at he1
  change ports p o n = advance initialPorts a p.high o.high n.high at hp1
  obtain ⟨hc2,he2,hp2,hm2⟩ :=
    raw_step_data b 17 p o n s.first s.second s.third hm1 hsecond
  rw [hp1] at hc2 he2 hp2
  have hgood := prefix_numeric a p.high o.high n.high b
    s.first.high s.second.high s.third.high hc1 he1 hc2 he2
  have hb0 : Bounded initialPorts := by
    unfold Bounded initialPorts
    decide
  have hb1 := advance_bounded initialPorts a p.high o.high n.high hb0 hc1
  have hb2 := advance_bounded (advance initialPorts a p.high o.high n.high)
    b s.first.high s.second.high s.third.high hb1 hc2
  refine ⟨hm2,?_,?_,?_⟩
  · rw [hp2]
    exact hb2
  · rw [hl,hp2]
    exact hgood
  · rw [hl,hr]
    rfl

/-- Every original three-stage middle transition preserves the invariant,
including the orientation of the reflected grammar. -/
theorem good_step (s t : State) (a : Nat)
    (hs : Good s) (hst : Step s a t) : Good t := by
  rcases hs with ⟨hm,hb,hg,hr⟩
  rcases hst with ⟨y,hraw,hleft,hright⟩
  obtain ⟨hc,he,hports,hm'⟩ :=
    raw_step_data a y s.first s.second s.third
      t.first t.second t.third hm hraw
  have hedge : Edge s.left
      (output (ports s.first s.second s.third) a t.third.high) t.left := by
    rw [he]
    exact hleft
  have hnext := closed_numeric (ports s.first s.second s.third)
    s.left t.left a t.first.high t.second.high t.third.high hb hg hc hedge
  rw [hr] at hright
  have hright' := reflected_successor s.left t.left t.right y hleft hright
  refine ⟨hm',?_,?_,hright'⟩
  · rw [hports]
    exact advance_bounded (ports s.first s.second s.third)
      a t.first.high t.second.high t.third.high hb hc
  · rw [hports]
    exact hnext

/-- No invariant state can satisfy the three SAME-word centre conditions
and the reflected grammar meeting. -/
theorem good_no_terminal (s : State) (hs : Good s)
    (ht : Terminal s) : False := by
  rcases hs with ⟨hm,hb,hg,hr⟩
  rcases ht with ⟨hfirst,hsecond,n',j,hn,hterminal,hleft,hright⟩
  let u := ports s.first s.second s.third
  have hp : u.pl = u.ph := hfirst.2
  have ho : (2 * u.pd + u.ol) / 10 = u.oh := hsecond.2.2.2
  have hh : (centreInput u + n'.high) / 10 = u.nh := hn.2.2.2.1
  have hl : n'.low = (centreInput u + u.nl) / 10 := by
    simpa only [nextState] using
      congrArg (fun v : FState => v.low) hn.2.2.2.2
  have hmeet : (centreInput u + u.nl) / 10 = n'.high :=
    hl.symm.trans hterminal.2
  have hem : emit s.third (lastInput s.first s.second) n'.high =
      centreOutput u n'.high := by
    simp [emit,hm.2.2,centreOutput,centreInput,u,ports,lastInput]
  rw [hem] at hleft hright
  rw [hr] at hright
  exact terminal_numeric u s.left j n'.high hb hg hn.2.2.1
    ⟨hp,ho,hh,hmeet,hleft,hright⟩

#print axioms prefix_two_good
#print axioms good_step
#print axioms good_no_terminal

end Direct196Overflow.BTwoOverflowObstruction
