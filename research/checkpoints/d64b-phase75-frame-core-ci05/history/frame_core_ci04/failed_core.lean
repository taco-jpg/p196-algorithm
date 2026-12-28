import P196.N228ClosingPrefix85.Phase75TailResidualColumns

/-! Repeated two-end removal changes the literal frame. This module retains
the original gates and both removed-column equations in the new frame.
The transformation depends only on the old frame and physical boundaries. -/
namespace N228ClosingPrefix85.Phase75ResidualFramePeeling
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge Phase75TailResidualColumns
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

inductive StripLayout where
  | neutral | evenRight | evenLeft | oddRight | oddLeft
  deriving DecidableEq, Repr

structure StripFrame where
  layout : StripLayout
  lowIn : Nat
  highIn : Nat
  move : Nat
  low0 : Nat
  low1 : Nat
  high0 : Nat
  high1 : Nat
  prefix0 : Bool
  prefix1 : Bool
  suffix0 : Bool
  suffix1 : Bool
  target : Nat
  deriving Repr

def chooseNat (a b c : Nat) : Nat := if c=0 then a else b
def chooseBool (a b : Bool) (c : Nat) : Bool := if c=0 then a else b

def stripLiteral (f : StripFrame) : LiteralFrame :=
  { lowIn := f.lowIn
    highIn := f.highIn
    move := f.move
    lowHead0 := match f.layout with | .neutral => [] | _ => [f.low0]
    highLeft0 := match f.layout with | .evenRight | .evenLeft => [f.high0] | _ => []
    highRight0 := match f.layout with | .oddRight | .oddLeft => [f.high0] | _ => []
    prefix0 := f.prefix0
    suffix0 := f.suffix0
    lowHead1 := match f.layout with | .neutral => [] | _ => [f.low1]
    highLeft1 := match f.layout with | .evenRight | .evenLeft => [f.high1] | _ => []
    highRight1 := match f.layout with | .oddRight | .oddLeft => [f.high1] | _ => []
    prefix1 := f.prefix1
    suffix1 := f.suffix1
    targetLeft := match f.layout with | .evenLeft | .oddLeft => [f.target] | _ => []
    targetRight := match f.layout with | .evenRight | .oddRight => [f.target] | _ => [] }

def stripWindow (f : StripFrame) (X : List Nat) : List Nat :=
  let lo := exitCarry X f.lowIn
  let hi := exitCarry X.reverse f.highIn
  match f.layout with
  | .neutral => NeutralRunInverse.aligned X f.lowIn f.highIn
  | .evenRight | .evenLeft =>
      window X f.lowIn f.highIn [chooseNat f.low0 f.low1 lo]
        [chooseNat f.high0 f.high1 hi] []
  | .oddRight | .oddLeft =>
      window X f.lowIn f.highIn [chooseNat f.low0 f.low1 lo]
        [] [chooseNat f.high0 f.high1 lo]

def stripTarget (f : StripFrame) (Y : List Nat) : List Nat :=
  match f.layout with
  | .neutral => Y
  | .evenRight | .oddRight => Y++[f.target]
  | .evenLeft | .oddLeft => f.target::Y

def StripAccept (f : StripFrame) (X Y : List Nat) : Prop :=
  bounded X ∧ chooseBool f.prefix0 f.prefix1 (exitCarry X.reverse f.highIn)=true ∧
    stripWindow f X=stripTarget f Y ∧
    chooseBool f.suffix0 f.suffix1 (exitCarry X f.lowIn)=true

private theorem literal_iff_strip (f : StripFrame) (X Y : List Nat) :
    Accept (stripLiteral f) X Y ↔ StripAccept f X Y := by
  cases hk : f.layout <;>
    by_cases hl : exitCarry X f.lowIn=0 <;>
    by_cases hh : exitCarry X.reverse f.highIn=0 <;>
    simp [Accept,stripLiteral,StripAccept,stripWindow,stripTarget,
      chooseBool,chooseNat,frameWindow,hk,hl,hh,if_pos,if_neg,
      NeutralRunInverse.aligned,window,List.nil_append,List.append_nil,
      List.singleton_append]

def shiftedLow (f : StripFrame) (p : Nat) : Nat := (p+f.lowIn)/10
def shiftedHigh (f : StripFrame) (q : Nat) : Nat := (q+f.highIn)/10
def leftCell (f : StripFrame) (p c : Nat) : Nat :=
  (p+f.lowIn)%10+(p+c)%10
def rightCell (f : StripFrame) (q c : Nat) : Nat :=
  (q+c)%10+(q+f.highIn)%10
def oldLow (f : StripFrame) (q c : Nat) : Nat :=
  chooseNat f.low0 f.low1 ((q+c)/10)
def oldHighLeft (f : StripFrame) (p c : Nat) : Nat :=
  chooseNat f.high0 f.high1 ((p+c)/10)
def oldHighRight (f : StripFrame) (q c : Nat) : Nat :=
  chooseNat f.high0 f.high1 ((q+c)/10)

def PrefixCondition (f : StripFrame) (p u : Nat) (c : Nat) : Prop :=
  chooseBool f.prefix0 f.prefix1 ((p+c)/10)=true ∧
    match f.layout with
    | .neutral | .oddRight => leftCell f p c=u
    | .evenRight => (p+f.lowIn)%10+oldHighLeft f p c=u
    | .evenLeft => (p+f.lowIn)%10+oldHighLeft f p c=f.target
    | .oddLeft => leftCell f p c=f.target

def SuffixCondition (f : StripFrame) (q v : Nat) (c : Nat) : Prop :=
  chooseBool f.suffix0 f.suffix1 ((q+c)/10)=true ∧
    match f.layout with
    | .neutral => rightCell f q c=v
    | .evenRight => oldLow f q c+(q+f.highIn)%10=f.target
    | .evenLeft => oldLow f q c+(q+f.highIn)%10=v
    | .oddRight => rightCell f q c=v ∧
        oldLow f q c+oldHighRight f q c=f.target
    | .oddLeft => oldLow f q c+oldHighRight f q c=v

instance (f : StripFrame) (p u c : Nat) : Decidable (PrefixCondition f p u c) := by
  unfold PrefixCondition
  cases f.layout <;> infer_instance

instance (f : StripFrame) (q v c : Nat) : Decidable (SuffixCondition f q v c) := by
  unfold SuffixCondition
  cases f.layout <;> infer_instance

def peeledLayout : StripLayout → StripLayout
  | .oddRight => .neutral
  | k => k

def peelFrame (f : StripFrame) (p q u v : Nat) : StripFrame :=
  { layout := peeledLayout f.layout
    lowIn := shiftedLow f p
    highIn := shiftedHigh f q
    move := f.move
    low0 := q%10
    low1 := (q+1)%10
    high0 := match f.layout with
      | .evenRight | .evenLeft => p%10
      | _ => (q+f.highIn)%10
    high1 := match f.layout with
      | .evenRight | .evenLeft => (p+1)%10
      | _ => (q+f.highIn)%10
    prefix0 := decide (PrefixCondition f p u 0)
    prefix1 := decide (PrefixCondition f p u 1)
    suffix0 := decide (SuffixCondition f q v 0)
    suffix1 := decide (SuffixCondition f q v 1)
    target := match f.layout with | .evenRight => v | _ => u }

def residualWindow (f : StripFrame) (p q : Nat) (X : List Nat) : List Nat :=
  let lo := exitCarry X (shiftedLow f p)
  let hi := exitCarry X.reverse (shiftedHigh f q)
  match f.layout with
  | .neutral | .oddRight => NeutralRunInverse.aligned X (shiftedLow f p) (shiftedHigh f q)
  | .evenRight | .evenLeft =>
      window X (shiftedLow f p) (shiftedHigh f q) [(q+lo)%10] [(p+hi)%10] []
  | .oddLeft =>
      NeutralRunInverse.aligned X (shiftedLow f p) (shiftedHigh f q)++[rightCell f q lo]

def residualTarget (f : StripFrame) (u v : Nat) (Y : List Nat) : List Nat :=
  match f.layout with
  | .neutral | .oddRight => Y
  | .evenRight => Y++[v]
  | .evenLeft | .oddLeft => u::Y

def CoreStrip (f : StripFrame) (p q u v : Nat) (X Y : List Nat) : Prop :=
  bounded X ∧
    PrefixCondition f p u (exitCarry X.reverse (shiftedHigh f q)) ∧
    residualWindow f p q X=residualTarget f u v Y ∧
    SuffixCondition f q v (exitCarry X (shiftedLow f p))

private theorem bounded_two_ends (p q : Nat) (X : List Nat) :
    bounded (p::(X++[q])) ↔ p≤18 ∧ q≤18 ∧ bounded X := by
  constructor
  · intro h
    exact ⟨h p (by simp),h q (by simp),
      fun x hx => h x (by simp [hx])⟩
  · rintro ⟨hp,hq,hX⟩ x hx
    simp only [List.mem_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with hx|hx|hx
    · simpa only [hx] using hp
    · exact hX x hx
    · simpa only [hx] using hq

private theorem choose_binary {α : Sort _} (F : Nat → α) (c : Nat) (hc : c≤1) :
    (if c=0 then F 0 else F 1)=F c := by
  have he : c=0 ∨ c=1 := by omega
  rcases he with rfl|rfl
  · rfl
  · rfl

private theorem shifted_inlets (f : StripFrame) (p q : Nat)
    (hl : f.lowIn≤1) (hh : f.highIn≤1) (hp : p≤18) (hq : q≤18) :
    shiftedLow f p≤1 ∧ shiftedHigh f q≤1 := by
  unfold shiftedLow shiftedHigh
  constructor <;> omega

private theorem reverse_append_cell_strip (X : List Nat) (q h : Nat) :
    exitCarry (X++[q]).reverse h=exitCarry X.reverse ((q+h)/10) := by
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,exit_append,exitCarry]

private theorem exit_two_ends_strip (p q l : Nat) (X : List Nat) :
    exitCarry (p::(X++[q])) l=(q+exitCarry X ((p+l)/10))/10 := by
  simp only [exitCarry,exit_append]

private theorem reverse_exit_two_ends_strip (p q h : Nat) (X : List Nat) :
    exitCarry (p::(X++[q])).reverse h=
      (p+exitCarry X.reverse ((q+h)/10))/10 := by
  rw [high_cons,reverse_append_cell_strip]

private theorem window_append_last_residual_strip (P : List Nat) (a l h L H : Nat) :
    window (P++[a]) l h [L] [H] [] =
      window P l ((a+h)/10) [(a+exitCarry P l)%10] [H] [] ++
        [L+(a+h)%10] := by
  unfold window
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,digits,List.append_nil]
  rw [digits_append]
  simp only [digits,List.append_nil]
  change List.zipWith (·+·)
      ((digits P l++[(a+exitCarry P l)%10])++[L])
      (([H]++(digits P.reverse ((a+h)/10)).reverse)++[(a+h)%10])=_
  rw [List.zipWith_append (by simp [digits_length,Nat.add_comm])]
  rfl

private theorem even_two_ends_strip (p q l h L H : Nat) (X : List Nat) :
    window (p::(X++[q])) l h [L] [H] []=
      ((p+l)%10+H)::
        (window X ((p+l)/10) ((q+h)/10)
          [(q+exitCarry X ((p+l)/10))%10]
          [(p+exitCarry X.reverse ((q+h)/10))%10] []++
          [L+(q+h)%10]) := by
  rw [window_cons,reverse_append_cell_strip,window_append_last_residual_strip]

private theorem odd_two_ends_strip (p q l h L H : Nat) (X : List Nat) :
    window (p::(X++[q])) l h [L] [] [H]=
      ((p+l)%10+(p+exitCarry X.reverse ((q+h)/10))%10)::
        ((NeutralRunInverse.aligned X ((p+l)/10) ((q+h)/10)++
          [(q+exitCarry X ((p+l)/10))%10+(q+h)%10])++[L+H]) := by
  rw [odd_window,aligned_cons,reverse_append_cell_strip,aligned_append]
  simp only [NeutralRunInverse.aligned,digits,exitCarry,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
    List.zipWith_nil_left,List.append_nil,List.cons_append,List.append_assoc,
    List.singleton_append]

private theorem append_cell_iff_strip (X Y : List Nat) (a b : Nat) :
    X++[a]=Y++[b] ↔ X=Y ∧ a=b := by
  constructor
  · intro h
    have hr := congrArg List.reverse h
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append] at hr
    have hp := congrArg List.reverse (List.cons.inj hr).2
    exact ⟨by simpa only [List.reverse_reverse] using hp,(List.cons.inj hr).1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem even_right_columns_strip (p q l h L H u v t : Nat) (X Y : List Nat) :
    window (p::(X++[q])) l h [L] [H] []=(u::(Y++[v]))++[t] ↔
      (p+l)%10+H=u ∧ L+(q+h)%10=t ∧
      window X ((p+l)/10) ((q+h)/10)
        [(q+exitCarry X ((p+l)/10))%10]
        [(p+exitCarry X.reverse ((q+h)/10))%10] []=Y++[v] := by
  rw [even_two_ends_strip]
  constructor
  · intro he
    have hc := List.cons.inj he
    have ht := (append_cell_iff_strip _ _ _ _).mp hc.2
    exact ⟨hc.1,ht.2,ht.1⟩
  · rintro ⟨ha,hb,hm⟩
    simp only [ha,hb,hm,List.cons_append]

private theorem even_left_columns_strip (p q l h L H u v t : Nat) (X Y : List Nat) :
    window (p::(X++[q])) l h [L] [H] []=[t]++(u::(Y++[v])) ↔
      (p+l)%10+H=t ∧ L+(q+h)%10=v ∧
      window X ((p+l)/10) ((q+h)/10)
        [(q+exitCarry X ((p+l)/10))%10]
        [(p+exitCarry X.reverse ((q+h)/10))%10] []=u::Y := by
  rw [even_two_ends_strip]
  constructor
  · intro he
    simp only [List.singleton_append, List.nil_append] at he
    have hc := List.cons.inj he
    have ht := (append_cell_iff_strip _ (u::Y) _ v).mp hc.2
    exact ⟨hc.1,ht.2,ht.1⟩
  · rintro ⟨ha,hb,hm⟩
    simp only [ha,hb,hm,List.cons_append,List.singleton_append,List.nil_append]

private theorem odd_right_columns_strip (p q l h L H u v t : Nat) (X Y : List Nat) :
    window (p::(X++[q])) l h [L] [] [H]=(u::(Y++[v]))++[t] ↔
      (p+l)%10+(p+exitCarry X.reverse ((q+h)/10))%10=u ∧
      (q+exitCarry X ((p+l)/10))%10+(q+h)%10=v ∧ L+H=t ∧
      NeutralRunInverse.aligned X ((p+l)/10) ((q+h)/10)=Y := by
  rw [odd_two_ends_strip]
  constructor
  · intro he
    have hc := List.cons.inj he
    have hlast := (append_cell_iff_strip _ _ _ _).mp hc.2
    have hmid := (append_cell_iff_strip _ _ _ _).mp hlast.1
    exact ⟨hc.1,hmid.2,hlast.2,hmid.1⟩
  · rintro ⟨ha,hb,hc,hm⟩
    simp only [ha,hb,hc,hm,List.cons_append,List.append_assoc,List.singleton_append]

private theorem odd_left_columns_strip (p q l h L H u v t : Nat) (X Y : List Nat) :
    window (p::(X++[q])) l h [L] [] [H]=[t]++(u::(Y++[v])) ↔
      (p+l)%10+(p+exitCarry X.reverse ((q+h)/10))%10=t ∧ L+H=v ∧
      NeutralRunInverse.aligned X ((p+l)/10) ((q+h)/10)++
        [(q+exitCarry X ((p+l)/10))%10+(q+h)%10]=u::Y := by
  rw [odd_two_ends_strip]
  constructor
  · intro he
    simp only [List.singleton_append, List.nil_append] at he
    have hc := List.cons.inj he
    have ht := (append_cell_iff_strip _ (u::Y) _ v).mp hc.2
    exact ⟨hc.1,ht.2,ht.1⟩
  · rintro ⟨ha,hb,hm⟩
    have hh := congrArg (fun Z : List Nat => Z++[v]) hm
    simpa only [List.cons_append,List.append_assoc,List.singleton_append,List.nil_append,ha,hb] using
      congrArg (List.cons t) hh

private theorem aligned_two_ends_strip (p q l h : Nat) (X : List Nat) :
    NeutralRunInverse.aligned (p::(X++[q])) l h=
      ((p+l)%10+(p+exitCarry X.reverse ((q+h)/10))%10)::
        (NeutralRunInverse.aligned X ((p+l)/10) ((q+h)/10)++
          [(q+exitCarry X ((p+l)/10))%10+(q+h)%10]) := by
  rw [aligned_cons,reverse_append_cell_strip,aligned_append]
  simp only [NeutralRunInverse.aligned,digits,exitCarry,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
    List.zipWith_nil_left,List.append_nil,List.cons_append,List.append_assoc,
    List.singleton_append]

private theorem neutral_columns_strip (p q l h u v : Nat) (X Y : List Nat) :
    NeutralRunInverse.aligned (p::(X++[q])) l h=u::(Y++[v]) ↔
      (p+l)%10+(p+exitCarry X.reverse ((q+h)/10))%10=u ∧
      (q+exitCarry X ((p+l)/10))%10+(q+h)%10=v ∧
      NeutralRunInverse.aligned X ((p+l)/10) ((q+h)/10)=Y := by
  rw [aligned_two_ends_strip]
  constructor
  · intro he
    have hc := List.cons.inj he
    have hm := (append_cell_iff_strip _ _ _ _).mp hc.2
    exact ⟨hc.1,hm.2,hm.1⟩
  · rintro ⟨ha,hb,hm⟩
    simp only [ha,hb,hm]

private theorem strip_accept_core (f : StripFrame) (p q u v : Nat) (X Y : List Nat) :
    StripAccept f (p::(X++[q])) (u::(Y++[v])) ↔
      p≤18 ∧ q≤18 ∧ CoreStrip f p q u v X Y := by
  have evenLeft (l h L H t : Nat) :
      window (p::(X++[q])) l h [L] [H] []=t::u::(Y++[v]) ↔
        (p+l)%10+H=t ∧ L+(q+h)%10=v ∧
        window X ((p+l)/10) ((q+h)/10)
          [(q+exitCarry X ((p+l)/10))%10]
          [(p+exitCarry X.reverse ((q+h)/10))%10] []=u::Y :=
    even_left_columns_strip p q l h L H u v t X Y
  have oddLeft (l h L H t : Nat) :
      window (p::(X++[q])) l h [L] [] [H]=t::u::(Y++[v]) ↔
        (p+l)%10+(p+exitCarry X.reverse ((q+h)/10))%10=t ∧ L+H=v ∧
        NeutralRunInverse.aligned X ((p+l)/10) ((q+h)/10)++
          [(q+exitCarry X ((p+l)/10))%10+(q+h)%10]=u::Y :=
    odd_left_columns_strip p q l h L H u v t X Y
  cases hk : f.layout <;>
    simp only [StripAccept,CoreStrip,bounded_two_ends,stripWindow,stripTarget,hk,
      shiftedLow,shiftedHigh,PrefixCondition,SuffixCondition,
      residualWindow,residualTarget,oldLow,oldHighLeft,oldHighRight,
      leftCell,rightCell,exit_two_ends_strip,reverse_exit_two_ends_strip,
      neutral_columns_strip,even_right_columns_strip,evenLeft,
      odd_right_columns_strip,oddLeft] <;>
    simp only [and_assoc,and_left_comm,and_comm]

private theorem gate_binary (P : Nat → Prop) [DecidablePred P]
    (c : Nat) (hc : c≤1) :
    chooseBool (decide (P 0)) (decide (P 1)) c=true ↔ P c := by
  unfold chooseBool
  rw [choose_binary (fun k => decide (P k)) c hc]
  change (decide (P c)=true ↔ P c)
  simp only [decide_eq_true_eq]


private theorem peeled_window (f : StripFrame) (p q u v : Nat) (X : List Nat)
    (hl : exitCarry X (shiftedLow f p)≤1)
    (hh : exitCarry X.reverse (shiftedHigh f q)≤1) :
    stripWindow (peelFrame f p q u v) X=residualWindow f p q X := by
  have hlo : exitCarry X (shiftedLow f p)=0 ∨
      exitCarry X (shiftedLow f p)=1 := by omega
  have hhi : exitCarry X.reverse (shiftedHigh f q)=0 ∨
      exitCarry X.reverse (shiftedHigh f q)=1 := by omega
  cases hk : f.layout <;> rcases hlo with hlo|hlo <;> rcases hhi with hhi|hhi <;>
    simp [stripWindow,peelFrame,peeledLayout,residualWindow,hk,chooseNat,
      hlo,hhi,Nat.add_zero,if_pos,if_neg,odd_window,rightCell]

private theorem peeled_target (f : StripFrame) (p q u v : Nat) (Y : List Nat) :
    stripTarget (peelFrame f p q u v) Y=residualTarget f u v Y := by
  cases hk : f.layout <;>
    simp only [stripTarget,peelFrame,peeledLayout,residualTarget,hk]

private theorem peeled_accept_core (f : StripFrame) (p q u v : Nat) (X Y : List Nat)
    (bX : bounded X) (hl : shiftedLow f p≤1) (hh : shiftedHigh f q≤1) :
    Accept (stripLiteral (peelFrame f p q u v)) X Y ↔ CoreStrip f p q u v X Y := by
  have hlo := exit_bound X (shiftedLow f p) hl bX
  have hhi := exit_bound X.reverse (shiftedHigh f q) hh
    (fun x hx => bX x (List.mem_reverse.mp hx))
  have hp := gate_binary (PrefixCondition f p u)
    (exitCarry X.reverse (shiftedHigh f q)) hhi
  have hs := gate_binary (SuffixCondition f q v)
    (exitCarry X (shiftedLow f p)) hlo
  have hw := peeled_window f p q u v X hlo hhi
  have ht := peeled_target f p q u v Y
  rw [literal_iff_strip]
  change
    (bounded X ∧
      chooseBool (decide (PrefixCondition f p u 0))
        (decide (PrefixCondition f p u 1)) (exitCarry X.reverse (shiftedHigh f q))=true ∧
      stripWindow (peelFrame f p q u v) X=stripTarget (peelFrame f p q u v) Y ∧
      chooseBool (decide (SuffixCondition f q v 0))
        (decide (SuffixCondition f q v 1)) (exitCarry X (shiftedLow f p))=true) ↔
      CoreStrip f p q u v X Y
  simp only [hp,hs,hw,ht,CoreStrip]

/-- Both removed coefficients and both actual carry ports are retained.
The new frame is determined independently of the middle words X and Y. -/
theorem strip_edge_peeling (f : StripFrame) (p q u v : Nat) (X Y : List Nat)
    (hl : f.lowIn≤1) (hh : f.highIn≤1) :
    Accept (stripLiteral f) (p::(X++[q])) (u::(Y++[v])) ↔
      p≤18 ∧ q≤18 ∧ Accept (stripLiteral (peelFrame f p q u v)) X Y := by
  have he := (literal_iff_strip f (p::(X++[q])) (u::(Y++[v]))).trans
    (strip_accept_core f p q u v X Y)
  constructor
  · intro h
    rcases he.mp h with ⟨hp,hq,hcore⟩
    have hi := shifted_inlets f p q hl hh hp hq
    exact ⟨hp,hq,(peeled_accept_core f p q u v X Y hcore.1 hi.1 hi.2).mpr hcore⟩
  · rintro ⟨hp,hq,hn⟩
    have hi := shifted_inlets f p q hl hh hp hq
    exact he.mpr ⟨hp,hq,(peeled_accept_core f p q u v X Y hn.1 hi.1 hi.2).mp hn⟩

/-- Small inlets are preserved by peeling any bounded physical outer pair. -/
theorem peel_frame_inlets (f : StripFrame) (p q u v : Nat)
    (hl : f.lowIn≤1) (hh : f.highIn≤1) (hp : p≤18) (hq : q≤18) :
    (peelFrame f p q u v).lowIn≤1 ∧ (peelFrame f p q u v).highIn≤1 :=
  shifted_inlets f p q hl hh hp hq

/-- The residual frame remains in the same finite shape class. Only the
odd/right shape becomes neutral; its removed border equation stays in a gate. -/
theorem peel_frame_layout (f : StripFrame) (p q u v : Nat) :
    (peelFrame f p q u v).layout=peeledLayout f.layout := rfl

private theorem singleton_of_length_strip (X : List Nat) (h : X.length=1) :
    ∃ x : Nat, X=[x] := by
  cases X with
  | nil => cases h
  | cons x X =>
    have hx : X.length=0 := by
      simp only [List.length_cons] at h
      omega
    have he : X=[] := List.length_eq_zero.mp hx
    exact ⟨x,by rw [he]⟩

private theorem one_border_pair_strip (X Y : List Nat) (h : X.length+Y.length=1) :
    (∃ x : Nat, X=[x] ∧ Y=[]) ∨ (∃ y : Nat, X=[] ∧ Y=[y]) := by
  have hx : X.length=0 ∨ X.length=1 := by omega
  rcases hx with hx|hx
  · have hX : X=[] := List.length_eq_zero.mp hx
    have hy : Y.length=1 := by omega
    rcases singleton_of_length_strip Y hy with ⟨y,hY⟩
    exact Or.inr ⟨y,hX,hY⟩
  · have hY : Y=[] := List.length_eq_zero.mp (by omega)
    rcases singleton_of_length_strip X hx with ⟨x,hX⟩
    exact Or.inl ⟨x,hX,hY⟩

def geometryStrip (f : LiteralFrame) : StripFrame :=
  { layout := if f.highLeft0=[] then
        (if f.targetLeft=[] then .oddRight else .oddLeft)
      else (if f.targetLeft=[] then .evenRight else .evenLeft)
    lowIn := f.lowIn
    highIn := f.highIn
    move := f.move
    low0 := f.lowHead0.headD 0
    low1 := f.lowHead1.headD 0
    high0 := (f.highLeft0++f.highRight0).headD 0
    high1 := (f.highLeft1++f.highRight1).headD 0
    prefix0 := f.prefix0
    prefix1 := f.prefix1
    suffix0 := f.suffix0
    suffix1 := f.suffix1
    target := (f.targetLeft++f.targetRight).headD 0 }

/-- The original one-border geometry embeds into the closed frame class.
No neutral frame is claimed to satisfy the one-border Geometry predicate. -/
theorem geometry_strip_exact (f : LiteralFrame) (g : RenewalPrefixBarrier.Geometry f) :
    stripLiteral (geometryStrip f)=f := by
  rcases g with ⟨gl0,gl1,gh00,gh01,gh10,gh11,gt⟩
  rcases singleton_of_length_strip _ gl0 with ⟨L0,hL0⟩
  rcases singleton_of_length_strip _ gl1 with ⟨L1,hL1⟩
  have hc : f.highLeft0.length=0 ∨ f.highLeft0.length=1 := by omega
  rcases hc with hc|hc
  · have hHL0 : f.highLeft0=[] := List.length_eq_zero.mp hc
    have hHL1 : f.highLeft1=[] := List.length_eq_zero.mp (by omega)
    rcases singleton_of_length_strip f.highRight0 (by omega) with ⟨H0,hH0⟩
    rcases singleton_of_length_strip f.highRight1 (by omega) with ⟨H1,hH1⟩
    rcases one_border_pair_strip _ _ gt with ⟨t,hTL,hTR⟩|⟨t,hTL,hTR⟩
    all_goals cases f <;> simp_all [geometryStrip,stripLiteral]
  · have hHR0 : f.highRight0=[] := List.length_eq_zero.mp (by omega)
    have hHR1 : f.highRight1=[] := List.length_eq_zero.mp (by omega)
    rcases singleton_of_length_strip f.highLeft0 hc with ⟨H0,hH0⟩
    rcases singleton_of_length_strip f.highLeft1 (by omega) with ⟨H1,hH1⟩
    rcases one_border_pair_strip _ _ gt with ⟨t,hTL,hTR⟩|⟨t,hTL,hTR⟩
    all_goals cases f <;> simp_all [geometryStrip,stripLiteral]

theorem table_strip_inlets (i : Nat) (hi : i<76) :
    (geometryStrip (tableFrame i)).lowIn≤1 ∧
      (geometryStrip (tableFrame i)).highIn≤1 := by
  change (tableFrame i).lowIn≤1 ∧ (tableFrame i).highIn≤1
  unfold tableFrame
  rw [← N76Construction.WidthFour.frames_checked ⟨i,hi⟩]
  change N76CycleLift.lowInlet i≤1 ∧ N76CycleLift.highInlet i 0≤1
  exact ⟨N76CycleLift.lowInlet_le i,N76CycleLift.highInlet_le i 0 (by decide)⟩

/-- Both zero-border and one-border shapes preserve the physical word length. -/
theorem strip_accept_length (f : StripFrame) (X Y : List Nat)
    (h : Accept (stripLiteral f) X Y) : Y.length=X.length := by
  by_cases hn : f.layout=.neutral
  · have hw := ((literal_iff_strip f X Y).mp h).2.2.1
    have hl := congrArg List.length hw
    simp only [stripWindow,stripTarget,hn,NeutralRunInverse.aligned,
      List.length_zipWith,List.length_reverse,digits_length,Nat.min_self] at hl
    exact hl.symm
  · apply RenewalPrefixBarrier.accepted_length (stripLiteral f) X Y _ h
    cases hk : f.layout
    · exact False.elim (hn hk)
    all_goals simp [RenewalPrefixBarrier.Geometry,stripLiteral,hk]


/-- A frame family may vary across all228 edges. No two laps are identified. -/
def ClosedStrip (F : Nat → StripFrame) (Q : Nat → List Nat) : Prop :=
  ∀ t, t<228 →
    Accept (stripLiteral (F t)) (Q (t%228)) (Q ((t+1)%228))

def restore (p q : Nat → Nat) (B : Nat → List Nat) (i : Nat) : List Nat :=
  p i::(B i++[q i])

def peeledFrames (F : Nat → StripFrame) (p q : Nat → Nat) (t : Nat) : StripFrame :=
  peelFrame (F t) (p (t%228)) (q (t%228)) (p ((t+1)%228)) (q ((t+1)%228))

def SmallInlets (F : Nat → StripFrame) : Prop :=
  ∀ t, t<228 → (F t).lowIn≤1 ∧ (F t).highIn≤1

def BoundedBoundary (p q : Nat → Nat) : Prop :=
  ∀ t, t<228 → p t≤18 ∧ q t≤18

/-- An exact228-edge equivalence in a class closed under peeling.
The boundary traces are kept and every removed-column equation remains
inside the new prefix or suffix Boolean gate. -/
theorem strip_cycle_peeling_iff
    (F : Nat → StripFrame) (p q : Nat → Nat) (B : Nat → List Nat)
    (hsmall : SmallInlets F) :
    ClosedStrip F (restore p q B) ↔
      BoundedBoundary p q ∧ ClosedStrip (peeledFrames F p q) B := by
  constructor
  · intro h
    have he : ∀ t, t<228 →
        p (t%228)≤18 ∧ q (t%228)≤18 ∧
        Accept (stripLiteral (peeledFrames F p q t)) (B (t%228)) (B ((t+1)%228)) := by
      intro t ht
      have htiny := hsmall t ht
      exact (strip_edge_peeling (F t) (p (t%228)) (q (t%228))
        (p ((t+1)%228)) (q ((t+1)%228))
        (B (t%228)) (B ((t+1)%228)) htiny.1 htiny.2).mp (h t ht)
    constructor
    · intro t ht
      have hb : p (t%228)≤18 ∧ q (t%228)≤18 := ⟨(he t ht).1,(he t ht).2.1⟩
      simpa only [Nat.mod_eq_of_lt ht] using hb
    · intro t ht
      exact (he t ht).2.2
  · rintro ⟨hb,h⟩ t ht
    have htiny := hsmall t ht
    have hbound := hb (t%228) (Nat.mod_lt _ (by decide))
    exact (strip_edge_peeling (F t) (p (t%228)) (q (t%228))
      (p ((t+1)%228)) (q ((t+1)%228))
      (B (t%228)) (B ((t+1)%228)) htiny.1 htiny.2).mpr
        ⟨hbound.1,hbound.2,h t ht⟩

theorem peeled_cycle_inlets (F : Nat → StripFrame) (p q : Nat → Nat)
    (hsmall : SmallInlets F) (hb : BoundedBoundary p q) :
    SmallInlets (peeledFrames F p q) := by
  intro t ht
  have hs := hsmall t ht
  have hbound := hb (t%228) (Nat.mod_lt _ (by decide))
  exact peel_frame_inlets (F t) (p (t%228)) (q (t%228))
    (p ((t+1)%228)) (q ((t+1)%228)) hs.1 hs.2 hbound.1 hbound.2

/-- Transport uses the SAME physical middle at each index. Its length
drops by exactly two, while the complete previous cycle remains recoverable. -/
theorem closed_strip_transport
    (F : Nat → StripFrame) (Q B : Nat → List Nat) (p q : Nat → Nat)
    (h : ClosedStrip F Q) (hsmall : SmallInlets F)
    (hword : ∀ i, i<228 → Q i=p i::(B i++[q i])) :
    ClosedStrip F Q ∧
    BoundedBoundary p q ∧
    ClosedStrip (peeledFrames F p q) B ∧
    SmallInlets (peeledFrames F p q) ∧
    ∀ i, i<228 → (B i).length+2=(Q i).length := by
  have hr : ClosedStrip F (restore p q B) := by
    intro t ht
    have he := h t ht
    rw [hword (t%228) (Nat.mod_lt _ (by decide)),
      hword ((t+1)%228) (Nat.mod_lt _ (by decide))] at he
    exact he
  have hn := (strip_cycle_peeling_iff F p q B hsmall).mp hr
  refine ⟨h,hn.1,hn.2,peeled_cycle_inlets F p q hsmall hn.1,?_⟩
  intro i hi
  rw [hword i hi]
  simp only [List.length_cons,List.length_append,List.length_singleton,
    List.length_nil,Nat.reduceAdd,Nat.add_assoc]

#print axioms strip_edge_peeling
#print axioms peel_frame_inlets
#print axioms peel_frame_layout
#print axioms geometry_strip_exact
#print axioms table_strip_inlets
#print axioms strip_accept_length
#print axioms strip_cycle_peeling_iff
#print axioms peeled_cycle_inlets
#print axioms closed_strip_transport
#check "D64B_PHASE75_RESIDUAL_FRAME_PEELING01_COMPLETE"
end N228ClosingPrefix85.Phase75ResidualFramePeeling
