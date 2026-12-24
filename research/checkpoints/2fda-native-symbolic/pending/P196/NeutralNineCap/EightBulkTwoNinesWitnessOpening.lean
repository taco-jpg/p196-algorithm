import P196.NeutralNineCap.EightBulkOpeningHead
import Lean.PrivateName

/-! The exact cap proposed by the local closing-pair witness is already
incompatible with the first actual edge. Reuse the accepted opening-prefix
projection and its existing finite head table; no new finite evaluation,
forward trace, or normalization certificate is introduced here. -/
namespace NeutralNineCap.EightBulkTwoNinesWitnessOpening
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkMass

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingWitnessOpeningBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkOpeningHead
    `NeutralNineCap.EightBulkOpeningHead.source_bounds))
macro "existingWitnessOpeningPrefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkOpeningHead
    `NeutralNineCap.EightBulkOpeningHead.nonmoving_prefix))
macro "existingWitnessOpeningEvenTable" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkOpeningHead
    `NeutralNineCap.EightBulkOpeningHead.even_prefix_table))

def candidate : List Nat := [13,0,7,9,9,5,5,1,4]

/-- No target cap can complete even the first physical edge of this exact
candidate. The failed coefficient lies in the prescribed bulk itself. -/
theorem candidate_first_edge_impossible (Z : List Nat) :
    ¬ Accept (rightFrameAt 0) (word 0++candidate) (word 1++Z) := by
  intro ha
  have hlen := EightBulkSmallCaps.accepted_cap_length_all 0 candidate Z ha
  cases Z with
  | nil =>
      have hz : 0=9 := by simpa only [candidate,List.length_nil,
        List.length_cons] using hlen
      omega
  | cons y U =>
      let T : List Nat := [0,7,9,9,5,5,1,4]
      have he : Accept (rightFrameAt 0) (word 0++(13::T))
          (word 1++(y::U)) := ha
      have hb := existingWitnessOpeningBounds (0 : Fin 8) 13 T _ he
      have hp := existingWitnessOpeningPrefix (0 : Fin 7) 13 y T U he
      change prefixFrame (rightFrameAt 0) (word 0++[13])
        (exitCarry T.reverse (rightFrameAt 0).highIn)=word 1++[y] at hp
      have h7 : (prefixFrame (rightFrameAt 0) (word 0++[13])
          (exitCarry T.reverse (rightFrameAt 0).highIn)).getD 7 0=4 := by
        rw [hp]
        rfl
      have ht := existingWitnessOpeningEvenTable (13 : Fin 19)
        ⟨exitCarry T.reverse (rightFrameAt 0).highIn,hb.2⟩
      dsimp only at ht
      have hc := hb.2
      omega

/-- The existing exact deterministic step rejects this candidate at0.
This follows from the reused physical projection, without evaluating it. -/
theorem candidate_step_zero_none :
    EightBulkSmallCaps.step 0 candidate=none := by
  let Z := EightBulkSmallCaps.selected 0 candidate
  have hn : N76UniformCapGluing.acceptB (rightFrameAt 0)
      (word 0++candidate) (word 1++Z)=false := by
    cases hb : N76UniformCapGluing.acceptB (rightFrameAt 0)
        (word 0++candidate) (word 1++Z) with
    | false => rfl
    | true =>
        exact False.elim (candidate_first_edge_impossible Z
          ((N76UniformCapGluing.acceptB_iff _ _ _).mp hb))
  simpa only [EightBulkSmallCaps.step,Z,hn] using
    (show (if false then some Z else none)=none from rfl)

/-- The complete original positive-period return is consequently excluded.
No local closing-pair witness is being promoted to a returned family. -/
theorem no_returning_candidate (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (hroot : R 0=candidate) :
    ¬ ReturningRightCaps (304*k) R := by
  intro h
  have he := h 0 (by omega)
  have hm : 1%(304*k)=1 := Nat.mod_eq_of_lt (by omega)
  apply candidate_first_edge_impossible (R 1)
  simpa only [Nat.zero_add,hm,hroot] using he

#print axioms candidate_first_edge_impossible
#print axioms candidate_step_zero_none
#print axioms no_returning_candidate
end NeutralNineCap.EightBulkTwoNinesWitnessOpening
