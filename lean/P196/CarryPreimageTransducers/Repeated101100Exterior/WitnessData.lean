import P196.CarryPreimageTransducers.Repeated101100Exterior.Graph

/-! A finite actual root-to-loop certificate in base four. The ten columns
are nine edges reaching the source's constant-three loop, followed by its
self-loop. Minimality of the reaching length is not asserted. -/
namespace P196.PaperRepeated101100Exterior

open PaperRepeated101100

def witnessPorts : List (List Port) :=
  [[⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩],
   [⟨1,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩],
   [⟨0,1,3⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,3⟩,⟨0,1,0⟩,⟨0,0,0⟩],
   [⟨1,1,3⟩,⟨1,1,0⟩,⟨0,1,0⟩,⟨1,0,3⟩,⟨0,1,0⟩,⟨0,0,0⟩],
   [⟨1,0,2⟩,⟨1,0,0⟩,⟨1,1,2⟩,⟨0,0,1⟩,⟨1,1,0⟩,⟨0,0,0⟩],
   [⟨0,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,2⟩,⟨1,1,0⟩,⟨0,0,0⟩],
   [⟨0,1,2⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨0,1,2⟩,⟨1,1,0⟩,⟨0,1,0⟩],
   [⟨0,1,0⟩,⟨1,0,0⟩,⟨0,1,3⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨0,1,0⟩],
   [⟨0,1,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨1,0,2⟩,⟨0,0,0⟩,⟨1,1,0⟩],
   [⟨0,1,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨1,0,3⟩,⟨0,1,0⟩,⟨1,0,0⟩],
   [⟨0,1,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨1,0,3⟩,⟨0,1,0⟩,⟨1,0,0⟩]]

def witnessCoefficients : List (List Nat) :=
  [[4,1,3,4,1,2],
   [2,3,3,3,0,1],
   [6,5,3,3,3,3],
   [6,6,5,1,5,3],
   [0,3,3,2,3,0],
   [1,1,4,1,3,0],
   [3,5,2,3,5,3],
   [3,3,3,6,2,5],
   [3,3,3,3,2,5],
   [3,3,3,3,3,3]]

def witnessCarries : List (List Bool) :=
  [[false,true,true,false,false,false],
   [true,true,true,false,true,false],
   [true,true,true,false,true,false],
   [false,false,true,false,true,false],
   [false,false,true,false,true,false],
   [true,true,false,true,true,true],
   [true,false,true,true,false,true],
   [true,false,true,false,false,true],
   [true,false,true,false,true,false],
   [true,false,true,false,true,false]]

def witnessPort (i r : Nat) : Port := (witnessPorts.getD i []).getD r ⟨0,0,0⟩
def witnessCoefficient (i r : Nat) : Nat := (witnessCoefficients.getD i []).getD r 0
def witnessCarry (i r : Nat) : Bool := (witnessCarries.getD i []).getD r false

theorem witness_step_certificate : ∀ i : Fin 10, ∀ r : Fin 6,
    SourceStep 4 (G.getD r.val false) (witnessPort i.val r.val)
      (witnessCoefficient i.val r.val) (witnessCarry i.val r.val)
      (witnessCoefficient i.val ((r.val+1)%6)) (witnessPort (i.val+1) r.val) := by
  decide +kernel

theorem witness_bound_certificate : ∀ i : Fin 10, ∀ r : Fin 6,
    witnessCoefficient i.val r.val ≤ 6 := by decide +kernel

theorem witness_valid_certificate : ∀ i : Fin 11, ∀ r : Fin 6,
    validPort 4 (G.getD r.val false) (witnessPort i.val r.val) := by decide +kernel

theorem witness_root_certificate : ∀ r : Fin 6,
    witnessPort 0 r.val=canonicalPort (G.getD r.val false) := by decide +kernel

theorem witness_positive_certificate : ∀ r : Fin 6,
    0 < witnessCoefficient 0 r.val := by decide +kernel

def witnessNonrootIndex (i : Nat) : Nat := [0,0,3,0,0,1,2,1,1,1].getD i 0

theorem witness_nonroot_check : ∀ i : Fin 10, 0 < i.val →
    witnessNonrootIndex i.val < 6 ∧ (witnessPort i.val (witnessNonrootIndex i.val)).low=1 := by
  decide +kernel

theorem witness_nonroot_certificate (i : Fin 10) (hi : 0 < i.val) :
    ∃ r : Fin 6, (witnessPort i.val r.val).low=1 := by
  have h := witness_nonroot_check i hi
  exact ⟨⟨witnessNonrootIndex i.val,h.1⟩,h.2⟩

theorem witness_loop_certificate : ∀ r : Fin 6,
    witnessPort 10 r.val=witnessPort 9 r.val := by decide +kernel

end P196.PaperRepeated101100Exterior
