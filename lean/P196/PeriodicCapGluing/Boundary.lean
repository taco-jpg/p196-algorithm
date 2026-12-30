import P196.ThreeLapSeamCycles.SpatialCollars.FourCellBulk.Core

/-! The artificial cap overlap is a coefficient of the already checked
complete spatial-four bulk window. No new finite phase table is used. -/
namespace PeriodicCapGluing.SpatialFour
open N228SpatialFourBulk N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The target border length is the physical crop displacement, by the
original frame definition and the existing exact table identification. -/
theorem target_move_length (t : Nat) :
    (tableFrame (t%76)).targetLeft.length=(tableFrame (t%76)).move := by
  unfold tableFrame
  rw [← N76Construction.WidthFour.frames_checked
    ⟨t%76,Nat.mod_lt _ (by decide)⟩]
  simp only [ofPublic,N76Construction.WidthFour.actualFrame,
    N76CycleLift.targetLeft,List.length_drop,N76CycleLift.seamMove]

/-- The first coefficient of the complete verified bulk window, with the
actual high alignment and target crop retained. -/
theorem boundary_coefficient (t s : Nat) :
    lowDigit t s +
      (if (tableFrame (t%76)).highLeft0.length=0 then highDigit t s
        else highDigit t (s+3)) =
      (if (tableFrame (t%76)).targetLeft.length=0 then cell (t+1) s
        else cell (t+1) (s+3)) := by
  have hl := (actual_bulk_facts t s).2.2.2.2.2.2.1
  have hh := (actual_bulk_facts t s).2.2.2.2.2.2.2.1
  have he := congrArg (fun W : List Nat => W.headD 0) (actual_clock_window t s)
  rw [target_move_length]
  unfold bulkWindow targetWindow window at he
  rw [hl,hh] at he
  by_cases hH : (tableFrame (t%76)).highLeft0.length=0 <;>
    by_cases hm : (tableFrame (t%76)).move=0 <;>
    simpa only [hH,hm,if_pos,if_neg,word,List.nil_append,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.append_assoc] using he

#print axioms target_move_length
#print axioms boundary_coefficient
end PeriodicCapGluing.SpatialFour
