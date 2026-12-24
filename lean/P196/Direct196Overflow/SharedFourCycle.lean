import P196.Agent117RemainingCycles.PrefixCycle
import P196.Agent104P620Witness.LongRowsBase

/-! Three remaining binary-eleven roots reach the same existing thirteen-edge
cycle of the four-column inverse abstraction. This is a proof-method
obstruction, not an actual decimal orbit or a result against the196 conjecture.
The two long entry paths are read from the saved root probe; the third joins
their existing suffix after eleven new fixed edges. No new census is used. -/
namespace Direct196Overflow.SharedFourCycle
open SevenColumn SevenColumn.Certificate Agent117
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def target (i : Fin 3) : List Nat :=
  if i.val=0 then [11,0,11,0]
  else if i.val=1 then [11,0,11,11]
  else [11,11,0,0]

def cycleRoot : List Nat := [1,7,5,15]

/-- Existing Agent117.unpack encoding: base19 little-endian word, then inlet bit.
Shared path segments are kept once. Each destination row stores its actual
forward-prefix inlet for the preceding row of the backward walk. -/
def lead0Data : List Nat := [4000, 560, 280, 130335, 130129, 195025, 97512, 49098]
def lead1Data : List Nat := [72591, 69150, 27717, 157770, 212437, 236179, 111231, 49099]
def stemData : List Nat := [28520, 8302, 134643, 204482, 239060, 128575, 58918, 15996, 137959, 62481, 3142, 138408, 199507, 231520, 115760, 5806, 139740, 123951, 55117, 27558, 7263, 364, 130503, 62020, 161313, 183674, 48316, 24518, 5401, 133003, 130095, 130009, 65364]
def tailData : List Nat := [32682, 132298, 33040, 16538, 145430, 202410, 238042, 256200, 128100, 130588, 126665, 110608, 185607, 229982, 128806, 201564, 231085, 245863, 129942, 58113, 159377, 209649]
def lead2Data : List Nat := [130541, 65630, 26299, 157682, 124849, 62784, 31392, 145999, 20350, 143727, 65365]
def cycleData : List Nat := [75678, 171391, 73748, 166835, 76919, 140358, 63663, 25315, 149836, 33916, 16958, 145658, 209648]

def entryData (i : Fin 3) : List Nat :=
  if i.val=0 then lead0Data ++ stemData ++ tailData
  else if i.val=1 then lead1Data ++ stemData ++ tailData
  else lead2Data ++ tailData

def entry (i : Fin 3) : List (List Nat × Nat) :=
  (entryData i).map (unpack 4)

def cycle : List (List Nat × Nat) := cycleData.map (unpack 4)

/-- Every saved entry edge is checked by the existing complete forward
semantics. The projected width is retained explicitly. -/
theorem entries_checked :
    ∀ i : Fin 3,
      walkOK ((target i,0)::entry i)=true ∧
      ((entry i).getLastD (target i,0)).1=cycleRoot ∧
      (target i).length=4 ∧
      (entry i).length=(if i.val=2 then 33 else 63) := by
  decide +kernel

/-- The common cycle has thirteen edges and returns to its exact first word. -/
theorem cycle_checked :
    walkOK ((cycleRoot,0)::cycle)=true ∧
    (cycle.getLastD (cycleRoot,0)).1=cycleRoot ∧
    cycle.length=13 := by
  decide +kernel

/-- The existing inverse relation preserves prefix width. This small conversion
keeps the theorem about longPred4 rather than silently requiring closure under
the unrestricted inverse on words of unrelated widths. -/
private theorem as_long {n : Nat} {p z : List Nat}
    (h : BackPath Agent117.Back n p z) :
    p.length=4 → BackPath (LongEdge 4) n p z := by
  induction h with
  | refl p =>
      intro hp
      exact BackPath.refl p
  | @step p q z n edge tail ih =>
      intro hp
      have hc : LongCompatible p q := mem_prefixPredecessors_iff.mp edge
      exact BackPath.step ⟨hp,hc⟩ (ih (hc.length_eq.trans hp))

/-- None of the three roots can occur in a rank tree whose complete width-four
inverse rows strictly decrease. This excludes that certificate method only;
the finite-prefix cycle need not lift to any coherent actual orbit. -/
theorem no_checked_long_tree (tree : RankTree)
    (checked : CheckedRows tree (longPred 4)) :
    ∀ i : Fin 3, lookup tree (target i)=none := by
  intro i
  have he := entries_checked i
  have hentry := as_long
    (walkOK_sound (entry i) (target i) 0 he.1) he.2.2.1
  rw [he.2.1] at hentry
  have hcycle := as_long
    (walkOK_sound cycle cycleRoot 0 cycle_checked.1) (by decide)
  rw [cycle_checked.2.1] at hcycle
  have hpos : 0<cycle.length := by rw [cycle_checked.2.2]; decide
  cases hl : lookup tree (target i) with
  | none => rfl
  | some r =>
      have path := backPath_trans hentry (backPath_cycle_pow hcycle (r+1))
      obtain ⟨s,hs,hbound⟩ := backPath_rank checked
        (fun _ _ h => longPred_complete h) path hl
      have hmul : r+1 ≤ (r+1)*cycle.length := Nat.le_mul_of_pos_right _ hpos
      omega

#print axioms entries_checked
#print axioms cycle_checked
#print axioms no_checked_long_tree
end Direct196Overflow.SharedFourCycle
