import P196.PeriodicCapReturn.Width
import P196.N152CarrySeparation.RenewalPrefixBarrier
import P196.N228SpatialThreeBulk.Caps

/-! Necessary retained-prefix cycles for complete physical LEFT caps.
The original selected high-exit prefix guard is retained on every edge.
The omitted suffix includes the prescribed resetting bulk word: its actual
reverse carry, not a chosen inlet or a shorter cap period, is the witness. -/
namespace PeriodicCapReturn.LeftRetainedPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open PeriodicCapGluing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def prefixGuard (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (A : List Nat) (e : Nat) : Bool :=
  if exitCarry A.reverse e=0 then f.prefix0 else f.prefix1

def targetPrefix (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (B : List Nat) : List Nat :=
  f.targetLeft++B

/-- The high-exit guard is part of the necessary finite edge relation.
The extra coefficient and reverse carry are witnesses of the same source. -/
def Edge (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (A B : List Nat) : Prop :=
  ∃ d : Fin 19, ∃ e : Fin 2,
    prefixGuard f (A++[d.val]) e.val=true ∧
    (prefixFrame f (A++[d.val]) e.val).take (targetPrefix f B).length =
      targetPrefix f B

/-- Splitting an actual word preserves the original selected prefix guard. -/
theorem prefix_guard_of_accept (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (A T Z : List Nat)
    (h : Accept f (A++T) Z) :
    prefixGuard f A (exitCarry T.reverse f.highIn)=true := by
  have hg := h.2.1
  simpa only [prefixGuard,List.reverse_append,exit_append] using hg

/-- No omitted suffix is enumerated. Both finite witnesses are extracted
from the same complete accepted physical source word. -/
theorem edge_of_accept (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (hf : N76UniformCapGluing.Shape f)
    (A B : List Nat) (d : Nat) (T U : List Nat)
    (hlen : A.length=B.length)
    (h : Accept f (A++(d::T)) (B++U)) : Edge f A B := by
  have hd : d≤18 := h.1 d (List.mem_append_right _ (by simp))
  let e := exitCarry T.reverse f.highIn
  have he : e≤1 := by
    apply exit_bound _ _ hf.highIn
    intro v hv
    exact h.1 v (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_reverse.mp hv)))
  have hs : (A++[d])++T=A++(d::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hg := prefix_guard_of_accept f (A++[d]) T (B++U) (by
    simpa only [hs] using h)
  have hcrop : f.targetLeft.length≤1 := by
    have hh := hf.targetSum
    omega
  have hlen' : (targetPrefix f B).length≤(A++[d]).length := by
    simp only [targetPrefix,List.length_append,List.length_cons,List.length_nil]
    omega
  have hp := take_window_prefix f (A++[d]) T
  rw [hs,h.2.2.1] at hp
  have htarget :
      f.targetLeft++(B++U)++f.targetRight =
      targetPrefix f B++(U++f.targetRight) := by
    simp only [targetPrefix,List.append_assoc]
  rw [htarget] at hp
  have hp' := congrArg (List.take (targetPrefix f B).length) hp
  rw [List.take_take,Nat.min_eq_left hlen',List.take_left] at hp'
  exact ⟨⟨d,by omega⟩,⟨e,by omega⟩,hg,hp'.symm⟩

/-- Vertices are shared by adjacent original edges. The final-to-first
edge uses the full requested period, with no equality between shorter laps. -/
def Cycle (period n : Nat) (F : Nat → N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (p : Nat → List Nat) : Prop :=
  (∀ t, t<period → (p t).length=n ∧ bounded (p t)) ∧
    ∀ t, t<period → Edge (F t) (p t) (p ((t+1)%period))

def capPrefixes (n : Nat) (P : Nat → List Nat) (t : Nat) : List Nat :=
  (P t).take n

private theorem split_after_prefix (n : Nat) (Q : List Nat)
    (h : n+1≤Q.length) : ∃ d T, Q=Q.take n++(d::T) := by
  cases hd : Q.drop n with
  | nil =>
    have hz := congrArg List.length hd
    simp only [List.length_drop,List.length_nil] at hz
    omega
  | cons d T =>
    refine ⟨d,T,?_⟩
    have he := (List.take_append_drop n Q).symm
    rw [hd] at he
    exact he

/-- Constant free width is derived from the original physical cap predicate.
Each omitted suffix is the remaining free suffix followed by the actual bulk
word at that row. The original high inlet and selected prefix guard survive. -/
theorem cycle_of_left_caps (period n : Nat) (W : Nat → ResetTile)
    (hW : ∀ t, (W t).word.length=(W (t+1)).word.length)
    (P : Nat → List Nat) (hw : n+1≤(P 0).length)
    (h : LeftCaps period W P) :
    Cycle period n (ResetTiles.leftFrameAt W) (capPrefixes n P) := by
  have hwidth : ∀ t, t<period → n+1≤(P t).length := by
    intro t ht
    have he := Dynamics.left_caps_constant_width period W hW P h t ht
    omega
  have hlength : ∀ t, t<period → ((P t).take n).length=n := by
    intro t ht
    rw [List.length_take,Nat.min_eq_left (by
      have hh := hwidth t ht
      omega)]
  constructor
  · intro t ht
    refine ⟨hlength t ht,?_⟩
    intro v hv
    change v∈(P t).take n at hv
    have hm : v∈(P t).take n++(P t).drop n := List.mem_append_left _ hv
    rw [List.take_append_drop] at hm
    exact (h t ht).1 v (List.mem_append_left _ hm)
  · intro t ht
    have ht' : (t+1)%period<period := Nat.mod_lt _ (by omega)
    obtain ⟨d,T,hQ⟩ := split_after_prefix n (P t) (hwidth t ht)
    have hZ : P ((t+1)%period)=
        (P ((t+1)%period)).take n++(P ((t+1)%period)).drop n :=
      (List.take_append_drop n (P ((t+1)%period))).symm
    have ha := h t ht
    rw [hQ,hZ] at ha
    have ha' : Accept (ResetTiles.leftFrameAt W t)
        ((P t).take n++(d::(T++(W t).word)))
        ((P ((t+1)%period)).take n++
          ((P ((t+1)%period)).drop n++(W (t+1)).word)) := by
      simpa only [List.append_assoc,List.cons_append] using ha
    change Edge (ResetTiles.leftFrameAt W t)
      ((P t).take n) ((P ((t+1)%period)).take n)
    exact edge_of_accept _ (Dynamics.left_shape W t) _ _ d
      (T++(W t).word) ((P ((t+1)%period)).drop n++(W (t+1)).word)
      (by rw [hlength t ht,hlength _ ht']) ha'

/-- The original spatial-three predicate retains 684 independent rows
and its actual 683-to-0 edge for every inspected prefix length n. -/
theorem spatial_cycle684 (n s : Nat) (P : Nat → List Nat)
    (hw : n+1≤(P 0).length)
    (h : LeftCaps 684 (fun t=>N228SpatialThreeBulk.tile t s) P) :
    Cycle 684 n
      (ResetTiles.leftFrameAt (fun t=>N228SpatialThreeBulk.tile t s))
      (capPrefixes n P) :=
  cycle_of_left_caps 684 n (fun t=>N228SpatialThreeBulk.tile t s)
    (fun _=>rfl) P hw h

#print axioms prefix_guard_of_accept
#print axioms edge_of_accept
#print axioms cycle_of_left_caps
#print axioms spatial_cycle684
end PeriodicCapReturn.LeftRetainedPrefix
