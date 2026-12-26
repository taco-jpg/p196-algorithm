import Std

/-!
SOURCE_ONLY_NATIVE_PENDING.

A repeated local collar in the already retained third-growth model.
The eight SAME row labels are u,t,s,r,q,a,b,p, with clocks
G,NG,NG,NG,G,NG,NG,NG. There are seven joins between those rows.

The 18-component state is previous_u, previous_q, then the low/high
carry pairs of all eight rows. The two growing emissions use the
previous coefficient and the CURRENT reflected carry. Every edge
below is checked against those scalar laws.

The fixed inlet and terminal path come from the saved j=17 control.
A two-cell cycle at cut four returns to that exact inlet. Repetition
gives j=17+2*n, including j=19, with the SAME proper centre suffix.
The centre condition includes the otherwise omitted delayed u carry.

This theorem concerns the stated local transition model. It does not
reconstruct canonical numeral histories at the pumped widths and does
not assert occurrence in the orbit of 196.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveThirdGrowthNineCycle

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Encoding used by the retained graph: two base-19 coefficients
followed by sixteen carry bits. -/
def previousU (s : Nat) : Nat := s / 65536 / 19
def previousQ (s : Nat) : Nat := (s / 65536) % 19
def lowCut (s r : Nat) : Nat := ((s % 65536) / 2^(2*r)) % 2
def highCut (s r : Nat) : Nat := ((s % 65536) / 2^(2*r+1)) % 2

structure Cell where
  source : Nat
  target : Nat
  output : Nat
  coefficients : List Nat
  deriving DecidableEq

def coefficient (c : Cell) (r : Nat) : Nat :=
  c.coefficients.getD r 0

def emitted (c : Cell) (r : Nat) : Nat :=
  (coefficient c r + lowCut c.source r) % 10 +
    (if r = 0 then (previousU c.source + highCut c.source r) % 10
     else if r = 4 then (previousQ c.source + highCut c.source r) % 10
     else (coefficient c r + highCut c.target r) % 10)

/-- One row's actual coefficient bound, low transition, reflected
transition, and emission to the next row (or final output). -/
def RowLaw (c : Cell) (r : Nat) : Prop :=
  coefficient c r ≤ 18 ∧
  lowCut c.target r = (coefficient c r + lowCut c.source r) / 10 ∧
  highCut c.source r = (coefficient c r + highCut c.target r) / 10 ∧
  emitted c r = (if r < 7 then coefficient c (r+1) else c.output)

instance (c : Cell) (r : Nat) : Decidable (RowLaw c r) := by
  unfold RowLaw
  infer_instance

/-- All eight coupled row laws, with both delayed coefficients retained. -/
def ValidCell (c : Cell) : Prop :=
  c.source < 361*65536 ∧ c.target < 361*65536 ∧
  c.coefficients.length = 8 ∧
  previousU c.target = coefficient c 0 ∧
  previousQ c.target = coefficient c 4 ∧
  (List.range 8).all (fun r => decide (RowLaw c r)) = true

def ValidPath (start finish : Nat) : List Cell → Prop
  | [] => start = finish
  | c :: cs =>
      c.source = start ∧ ValidCell c ∧ ValidPath c.target finish cs

def boundary : Nat := 514
def inlet : Nat := 11818648
def terminal : Nat := 3072

/-- Fixed columns zero through three, extracted from the saved full
control. Their outputs are 9,9,10,9 and their p coefficients include
p(1)=9 and p(3)=9. -/
def fixedPrefix : List Cell :=
  [
    ⟨514, 13140769, 9, [10, 1, 2, 5, 10, 1, 2, 4]⟩,
    ⟨13140769, 6922544, 9, [5, 6, 12, 5, 10, 2, 4, 9]⟩,
    ⟨6922544, 490136, 10, [0, 5, 11, 3, 7, 8, 17, 15]⟩,
    ⟨490136, 11818648, 9, [9, 9, 9, 9, 9, 17, 14, 9]⟩]

def firstCycleCell : Cell := ⟨11818648, 611992, 9, [0, 9, 9, 9, 9, 9, 9, 9]⟩
def secondCycleCell : Cell := ⟨611992, 11818648, 9, [9, 9, 9, 9, 9, 9, 9, 9]⟩

/-- The first eighteen cells of the unchanged saved path after cut four. -/
def baseFront : List Cell :=
  [
    ⟨11818648, 6837916, 9, [5, 14, 9, 9, 9, 9, 9, 9]⟩,
    ⟨6837916, 8083084, 9, [6, 11, 4, 9, 9, 9, 9, 9]⟩,
    ⟨8083084, 9654636, 9, [7, 13, 8, 17, 14, 4, 9, 9]⟩,
    ⟨9654636, 9328996, 9, [7, 14, 9, 9, 9, 4, 9, 9]⟩,
    ⟨9328996, 3103076, 9, [2, 9, 9, 9, 9, 9, 9, 9]⟩,
    ⟨3103076, 4348186, 9, [3, 5, 12, 4, 9, 9, 9, 9]⟩,
    ⟨4348186, 20209189, 9, [16, 10, 0, 2, 4, 14, 9, 9]⟩,
    ⟨20209189, 12274969, 9, [9, 6, 14, 8, 16, 11, 4, 9]⟩,
    ⟨12274969, 290340, 9, [0, 10, 0, 2, 4, 11, 4, 9]⟩,
    ⟨290340, 6842008, 9, [5, 5, 12, 4, 9, 14, 9, 9]⟩,
    ⟨6842008, 5596826, 9, [4, 9, 9, 9, 9, 9, 9, 9]⟩,
    ⟨5596826, 23029477, 9, [18, 13, 6, 14, 9, 9, 9, 9]⟩,
    ⟨23029477, 12149209, 9, [9, 8, 18, 16, 14, 4, 9, 9]⟩,
    ⟨12149209, 11252441, 4, [9, 9, 9, 9, 0, 5, 10, 1]⟩,
    ⟨11252441, 6222308, 17, [4, 14, 8, 18, 18, 9, 18, 18]⟩,
    ⟨6222308, 6279396, 16, [5, 9, 9, 9, 0, 9, 18, 17]⟩,
    ⟨6279396, 2648272, 5, [2, 7, 15, 10, 2, 2, 5, 12]⟩,
    ⟨2648272, 1730624, 9, [1, 3, 6, 13, 7, 9, 9, 9]⟩]

def beforeCentre : Cell := ⟨1730624, 596992, 13, [0, 1, 2, 4, 9, 16, 13, 6]⟩
def centre : Cell := ⟨596992, 3072, 2, [0, 0, 0, 0, 0, 9, 0, 1]⟩

def basePath : List Cell := baseFront ++ [beforeCentre, centre]

/-- Only the explicit two-cell cycle is repeated. The saved suffix is
literally unchanged at every n. -/
def pumped : Nat → List Cell
  | 0 => basePath
  | n+1 => firstCycleCell :: secondCycleCell :: pumped n

def nines : Nat → List Nat
  | 0 => []
  | n+1 => 9 :: nines n

def tail : List Nat := [4, 17, 16, 5, 9, 13, 2]

def outerClocks : List Nat :=
  (List.range 8).map (fun r => highCut boundary r)

def rowWidths (j : Nat) : List Nat :=
  [2*j+12, 2*j+13, 2*j+13, 2*j+13,
   2*j+13, 2*j+14, 2*j+14, 2*j+14]

/-- At final column j+6, u is at the reflected half of its even centre;
t,s,r,q are at their odd centres; a,b,p reach their even meeting cuts. -/
def CentreGeometry (j : Nat) : Prop :=
  rowWidths j =
    [2*(j+6), 2*(j+6)+1, 2*(j+6)+1, 2*(j+6)+1,
     2*(j+6)+1, 2*(j+6)+2, 2*(j+6)+2, 2*(j+6)+2]

def OddCentreLaw (c : Cell) (r : Nat) : Prop :=
  coefficient c r % 2 = 0 ∧
  lowCut c.target r = highCut c.source r ∧
  highCut c.target r = lowCut c.source r

instance (c : Cell) (r : Nat) : Decidable (OddCentreLaw c r) := by
  unfold OddCentreLaw
  infer_instance

/-- In addition to the original graph filter, require the growing u
outgoing reflected carry to equal its actual preceding low carry. -/
def ProperCentre (previous current : Cell) : Prop :=
  previous.target = current.source ∧
  lowCut current.source 0 = highCut current.source 0 ∧
  coefficient current 0 = previousU current.source ∧
  highCut current.target 0 = lowCut previous.source 0 ∧
  [1, 2, 3, 4].all (fun r => decide (OddCentreLaw current r)) = true ∧
  [5, 6, 7].all
    (fun r => decide (lowCut current.target r = highCut current.target r)) = true

/-- A complete path in this local model: fixed inlet, exact row clocks,
p(1)=p(3)=9, repeated-nine output, correlated residual tail, and proper
centre. Canonical numeral existence is deliberately not part of this
definition. -/
def LocalCollarWitness (j : Nat) : Prop :=
  14 ≤ j ∧
  outerClocks = [1, 0, 0, 0, 1, 0, 0, 0] ∧
  ValidPath boundary inlet fixedPrefix ∧
  fixedPrefix.map Cell.output = [9, 9, 10, 9] ∧
  coefficient (fixedPrefix.getD 1 ⟨0, 0, 0, []⟩) 7 = 9 ∧
  coefficient (fixedPrefix.getD 3 ⟨0, 0, 0, []⟩) 7 = 9 ∧
  CentreGeometry j ∧
  ∃ cells : List Cell,
    ValidPath inlet terminal cells ∧
    cells.map Cell.output = nines (j-4) ++ tail ∧
    cells.length = j-4+7 ∧
    4+cells.length = j+7 ∧
    (∃ front : List Cell, cells = front ++ [beforeCentre, centre]) ∧
    ProperCentre beforeCentre centre

private theorem fixed_prefix_valid : ValidPath boundary inlet fixedPrefix := by
  decide

private theorem first_cycle_valid : ValidCell firstCycleCell := by
  decide

private theorem second_cycle_valid : ValidCell secondCycleCell := by
  decide

private theorem base_path_valid : ValidPath inlet terminal basePath := by
  decide

private theorem proper_centre : ProperCentre beforeCentre centre := by
  decide

private theorem centre_geometry (j : Nat) : CentreGeometry j := by
  have h0 : 2*j+12 = 2*(j+6) := by omega
  have h1 : 2*j+13 = 2*(j+6)+1 := by omega
  have h2 : 2*j+14 = 2*(j+6)+2 := by omega
  simp only [CentreGeometry, rowWidths, h0, h1, h2]

private theorem pumped_valid (n : Nat) :
    ValidPath inlet terminal (pumped n) := by
  induction n with
  | zero => exact base_path_valid
  | succ n ih =>
    change firstCycleCell.source = inlet ∧ ValidCell firstCycleCell ∧
      secondCycleCell.source = firstCycleCell.target ∧ ValidCell secondCycleCell ∧
      ValidPath secondCycleCell.target terminal (pumped n)
    exact ⟨rfl, first_cycle_valid, rfl, second_cycle_valid, ih⟩

private theorem pumped_outputs (n : Nat) :
    (pumped n).map Cell.output = nines (13+2*n) ++ tail := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hcount : 13+2*(n+1) = (13+2*n)+1+1 := by omega
    rw [hcount]
    change 9 :: 9 :: (pumped n).map Cell.output =
      9 :: 9 :: (nines (13+2*n) ++ tail)
    rw [ih]

private theorem pumped_length (n : Nat) :
    (pumped n).length = 20+2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (pumped n).length+1+1 = 20+2*(n+1)
    omega

private theorem pumped_suffix (n : Nat) :
    ∃ front : List Cell, pumped n = front ++ [beforeCentre, centre] := by
  induction n with
  | zero => exact ⟨baseFront, rfl⟩
  | succ n ih =>
    obtain ⟨front, hfront⟩ := ih
    refine ⟨firstCycleCell :: secondCycleCell :: front, ?_⟩
    change firstCycleCell :: secondCycleCell :: pumped n =
      firstCycleCell :: secondCycleCell :: (front ++ [beforeCentre, centre])
    rw [hfront]

private theorem collar_at (n : Nat) : LocalCollarWitness (17+2*n) := by
  have hdiff : 17+2*n-4 = 13+2*n := by omega
  have hlength := pumped_length n
  refine ⟨by omega, by decide, fixed_prefix_valid, by decide,
    by decide, by decide, centre_geometry _, pumped n, pumped_valid n,
    ?_, ?_, ?_, pumped_suffix n, proper_centre⟩
  · simpa only [hdiff] using pumped_outputs n
  · omega
  · omega

/-- The retained local model admits marker 19 and every marker 17+2*n.
Consequently no finite upper bound, including 17, follows from this
local collar alone. This is not an actual196 occurrence theorem. -/
theorem third_growth_local_nine_strip_unbounded :
    LocalCollarWitness 19 ∧
    (∀ n : Nat, LocalCollarWitness (17+2*n)) ∧
    (∀ bound : Nat, ∃ j : Nat,
      bound ≤ j ∧ 18 ≤ j ∧ LocalCollarWitness j) := by
  refine ⟨collar_at 1, collar_at, ?_⟩
  intro bound
  exact ⟨17+2*(bound+1), by omega, by omega, collar_at (bound+1)⟩

#print axioms third_growth_local_nine_strip_unbounded

end P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveThirdGrowthNineCycle
