import P196.PeriodicCapGluing.Core
import P196.NeutralNineCap.EightBulkRootCharge

/-! Full-period interior splicing with the complete physical frames.
The two cuts must expose the same actual interface at EVERY edge,
including the closing edge. The fixed bulk is retained in the left
piece, and the original outer suffix is retained in the right piece.
No such coherent pair of cuts is inferred from a root suffix alone. -/
namespace NeutralNineCap.EightBulkCoherentMiddleSplice
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation
open Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The complete interface used by the existing exact cut factorization. -/
structure Ports where
  lo : Nat
  hi : Nat
  lowFirst : Nat
  highFirst : Nat
  highLast : Nat
  targetFirst : Nat
  targetLast : Nat

/-- Every carry and boundary digit belongs to the displayed actual
source pieces. The target cut has the same position as the source cut. -/
structure CutWitness (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (A B ZA ZB : List Nat) (p : Ports) : Prop where
  sourceLow : exitCarry A f.lowIn=p.lo
  sourceHigh : exitCarry B.reverse f.highIn=p.hi
  lowFirst : ∃ D, digits B p.lo=p.lowFirst::D
  highFirst : ∃ D, (digits B.reverse f.highIn).reverse=p.highFirst::D
  highLast : ∃ D, (digits A.reverse p.hi).reverse=D++[p.highLast]
  targetFirst : ∃ D, ZB=p.targetFirst::D
  width : A.length=ZA.length
  boundary : p.lowFirst+(if f.highLeft0.length=0 then p.highFirst else p.highLast)=
    (if f.targetLeft.length=0 then p.targetFirst else p.targetLast)

/-- Equal complete cut interfaces allow the middle block to be removed.
Both synthetic acceptances are obtained from the SAME full original edge,
then joined with its original exterior conditions. -/
theorem accept_delete_between_equal_ports
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (hf : Shape f)
    (A M B ZA ZM ZB : List Nat) (p : Ports)
    (hnear : CutWitness f A (M++B) ZA (ZM++ZB) p)
    (hfar : CutWitness f (A++M) B (ZA++ZM) ZB p)
    (h : Accept f (A++(M++B)) (ZA++(ZM++ZB))) :
    Accept f (A++B) (ZA++ZB) := by
  have hn := PeriodicCapGluing.accept_split f A (M++B) ZA (ZM++ZB)
    p.lo p.hi p.lowFirst p.highFirst p.highLast p.targetFirst p.targetLast
    hf.highLeft hf.highRight hf.highSum hf.targetSum
    hnear.sourceLow hnear.sourceHigh hnear.lowFirst hnear.highFirst
    hnear.highLast hnear.targetFirst hnear.width hnear.boundary h
  have hfull : Accept f ((A++M)++B) ((ZA++ZM)++ZB) := by
    simpa only [List.append_assoc] using h
  have hfars := PeriodicCapGluing.accept_split f (A++M) B (ZA++ZM) ZB
    p.lo p.hi p.lowFirst p.highFirst p.highLast p.targetFirst p.targetLast
    hf.highLeft hf.highRight hf.highSum hf.targetSum
    hfar.sourceLow hfar.sourceHigh hfar.lowFirst hfar.highFirst
    hfar.highLast hfar.targetFirst hfar.width hfar.boundary hfull
  exact PeriodicCapGluing.accept_join f A B ZA ZB
    p.lo p.hi p.lowFirst p.highFirst p.highLast p.targetFirst p.targetLast
    hf.highLeft hf.highRight hf.highSum hf.targetSum
    hnear.sourceLow hfar.sourceHigh hfar.lowFirst hfar.highFirst
    hnear.highLast hfar.targetFirst hn.1 hfars.2

private theorem actual_shape (t : Nat) : Shape (rightFrameAt t) := by
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  refine ⟨low_in_le t,hf.highIn,hf.lowHead0,hf.lowHead1,?_,hf.highRight,?_,?_⟩
  · rfl
  · simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using hf.highSum
  · simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using hf.targetSum

/-- The two interfaces agree along the whole actual return, not merely
at its root. Target rows use the true modular successor in the same clock. -/
def CoherentMiddle (period : Nat) (P M T : Nat → List Nat) : Prop :=
  ∀ t, t<period →
    let n := (t+1)%period
    ∃ p : Ports,
      CutWitness (rightFrameAt t) (word t++P t) (M t++T t)
        (word (next t)++P n) (M n++T n) p ∧
      CutWitness (rightFrameAt t) ((word t++P t)++M t) (T t)
        ((word (next t)++P n)++M n) (T n) p

/-- A coherent middle can be erased at every row. Each actual pad, guard,
crop, inlet and closing edge is inherited from the original return. -/
theorem returning_caps_erase_coherent_middle
    (period : Nat) (R P M T : Nat → List Nat) (hp : 0<period)
    (h : EightBulkMass.ReturningRightCaps period R)
    (hrows : ∀ t, t<period → R t=P t++(M t++T t))
    (hcuts : CoherentMiddle period P M T) :
    EightBulkMass.ReturningRightCaps period (fun t => P t++T t) := by
  intro t ht
  let n := (t+1)%period
  have hn : n<period := Nat.mod_lt _ hp
  obtain ⟨p,hnear,hfar⟩ := hcuts t ht
  have hfull : Accept (rightFrameAt t)
      ((word t++P t)++(M t++T t))
      ((word (next t)++P n)++(M n++T n)) := by
    have hh := h t ht
    change Accept (rightFrameAt t) (word t++R t) (word (next t)++R n) at hh
    simpa only [hrows t ht,hrows n hn,List.append_assoc] using hh
  have hs := accept_delete_between_equal_ports (rightFrameAt t) (actual_shape t)
    (word t++P t) (M t) (T t) (word (next t)++P n) (M n) (T n)
    p hnear hfar hfull
  simpa only [List.append_assoc] using hs

/-- Nonempty removal at the root makes a genuinely smaller returned cap.
The bulk is outside the removed block even when the retained cap prefix
is empty. The original right-hand tail is kept in every row. -/
theorem shorter_return_of_coherent_middle
    (period : Nat) (R P M T : Nat → List Nat) (hp : 0<period)
    (h : EightBulkMass.ReturningRightCaps period R)
    (hrows : ∀ t, t<period → R t=P t++(M t++T t))
    (hcuts : CoherentMiddle period P M T) (hm : M 0≠[]) :
    EightBulkMass.ReturningRightCaps period (fun t => P t++T t) ∧
      (P 0++T 0).length<(R 0).length := by
  have hs := returning_caps_erase_coherent_middle period R P M T hp h hrows hcuts
  have hmpos : (M 0).length≠0 := by
    intro hz
    exact hm (List.length_eq_zero_iff.mp hz)
  have hr := hrows 0 hp
  refine ⟨hs,?_⟩
  simp only [hr,List.length_append]
  omega

/-- The corrected family has the required root charge because it is a
complete return in the original frames, not because charge was imposed
as an independent substitute for the physical transitions. -/
theorem coherent_middle_corrected_root_charge
    (k : Nat) (R P M T : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hrows : ∀ t, t<304*k → R t=P t++(M t++T t))
    (hcuts : CoherentMiddle (304*k) P M T) :
    alternatingSum (P 0++T 0)%11=
      (-1-2*paritySign (P 0++T 0).length)%11 := by
  have hs := returning_caps_erase_coherent_middle
    (304*k) R P M T (by omega) h hrows hcuts
  exact EightBulkRootCharge.returning_right_cap_root_charge
    k (fun t => P t++T t) hk hs

/-- Therefore a return of minimum root width cannot contain such a
nonempty all-time coherent middle. Existence of equal interfaces has
not been assumed to follow from any local suffix corridor. -/
theorem minimal_return_has_no_coherent_nonempty_middle
    (period : Nat) (R P M T : Nat → List Nat) (hp : 0<period)
    (h : EightBulkMass.ReturningRightCaps period R)
    (hmin : ∀ S, EightBulkMass.ReturningRightCaps period S →
      (R 0).length≤(S 0).length)
    (hrows : ∀ t, t<period → R t=P t++(M t++T t))
    (hcuts : CoherentMiddle period P M T) (hm : M 0≠[]) : False := by
  obtain ⟨hs,hlen⟩ :=
    shorter_return_of_coherent_middle period R P M T hp h hrows hcuts hm
  have hle := hmin (fun t => P t++T t) hs
  change (R 0).length≤(P 0++T 0).length at hle
  omega

#print axioms accept_delete_between_equal_ports
#print axioms returning_caps_erase_coherent_middle
#print axioms shorter_return_of_coherent_middle
#print axioms coherent_middle_corrected_root_charge
#print axioms minimal_return_has_no_coherent_nonempty_middle
end NeutralNineCap.EightBulkCoherentMiddleSplice
