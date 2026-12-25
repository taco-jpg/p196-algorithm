from pathlib import Path
import hashlib,json,shutil
p=Path(__file__).resolve().parent
origin=Path('/workspace/scratch/4b38b451f007/p196_backward_potential_v1')
for name in ['analyze_saved_potential.py','data_receipt.json','witnesses.json']:
    shutil.copyfile(origin/name,p/name)
w=json.loads((p/'witnesses.json').read_text())
def states(rows):
    return '['+','.join('⟨'+','.join(str(x).lower() for x in row)+'⟩' for row in rows)+']'
header='''import P196Research13.BThirteenthBackwardZeroSpec

namespace P196Research13.BThirteenthWeightedPotential
open Agent107.FoldedTransducer
open Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthBackwardBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def clock13 : List Nat := [0,1,0,0,1,0,0,0,1,1,0,0,0]
def ClockedZeroStep (ss ts : List State) (a : Nat) : Prop :=
  ss.map State.overflow = clock13 ∧ ts.map State.overflow = clock13 ∧
  PhysicalStep ss a ts 0

def rightPotential : List State → Int
  | [] => 0
  | s :: ss => ((2 ^ ss.length : Nat) : Int) *
      (10 * (s.low : Int) - (s.high : Int) +
        (s.overflow : Int) * (s.delay.toNat : Int)) + rightPotential ss

def rowBalanceCheck : Bool :=
  (portStates 0 ++ portStates 1).all fun s =>
    (List.range 19).all fun a =>
      (nexts s a).all fun z => decide
        (2*a + s.low + z.2.high + s.overflow*s.delay.toNat =
          z.1 + 10*z.2.low + 10*s.high + s.overflow*z.2.delay.toNat)

theorem exact_row_balance_check : rowBalanceCheck = true := by decide

'''
for sign in ['negative','positive']:
    row=w[sign]
    header+=f'def {sign}Source : List State :=\n  {states(row["previous_states"])}\n\n'
    header+=f'def {sign}Target : List State :=\n  {states(row["current_states"])}\n\n'
    order=f'rightPotential {sign}Target < rightPotential {sign}Source' if sign=='negative' else f'rightPotential {sign}Source < rightPotential {sign}Target'
    header+=f'theorem {sign}_physical_change :\n    ClockedZeroStep {sign}Source {sign}Target {row["input"]} ∧\n    {order} := by decide\n\n'
header+='''theorem no_uniform_strict_potential_orientation :
    (¬ ∀ (ss ts : List State) (a : Nat),
      ClockedZeroStep ss ts a → rightPotential ss < rightPotential ts) ∧
    (¬ ∀ (ss ts : List State) (a : Nat),
      ClockedZeroStep ss ts a → rightPotential ts < rightPotential ss) := by
  constructor
  · intro h
    have hforward := h negativeSource negativeTarget 0 negative_physical_change.1
    have hreverse := negative_physical_change.2
    omega
  · intro h
    have hreverse := h positiveSource positiveTarget 5 positive_physical_change.1
    have hforward := positive_physical_change.2
    omega

#print axioms exact_row_balance_check
#print axioms negative_physical_change
#print axioms positive_physical_change
#print axioms no_uniform_strict_potential_orientation
end P196Research13.BThirteenthWeightedPotential
'''
audit='''import P196Research13.BThirteenthWeightedPotential
open Agent107.FoldedTransducer
open Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthBackwardBoundary
open P196Research13.BThirteenthWeightedPotential
set_option autoImplicit false
set_option Elab.async false

example :
    ((portStates 0 ++ portStates 1).all fun s =>
      (List.range 19).all fun a =>
        (nexts s a).all fun z => decide
          (2*a + s.low + z.2.high + s.overflow*s.delay.toNat =
            z.1 + 10*z.2.low + 10*s.high + s.overflow*z.2.delay.toNat)) = true :=
  exact_row_balance_check

example : ClockedZeroStep negativeSource negativeTarget 0 ∧
    rightPotential negativeTarget < rightPotential negativeSource :=
  negative_physical_change

example : ClockedZeroStep positiveSource positiveTarget 5 ∧
    rightPotential positiveSource < rightPotential positiveTarget :=
  positive_physical_change

example :
    (¬ ∀ (ss ts : List State) (a : Nat),
      ClockedZeroStep ss ts a → rightPotential ss < rightPotential ts) ∧
    (¬ ∀ (ss ts : List State) (a : Nat),
      ClockedZeroStep ss ts a → rightPotential ts < rightPotential ss) :=
  no_uniform_strict_potential_orientation

#print axioms P196Research13.BThirteenthWeightedPotential.exact_row_balance_check
#print axioms P196Research13.BThirteenthWeightedPotential.negative_physical_change
#print axioms P196Research13.BThirteenthWeightedPotential.positive_physical_change
#print axioms P196Research13.BThirteenthWeightedPotential.no_uniform_strict_potential_orientation
'''
(p/'BThirteenthWeightedPotential.lean.txt').write_text(header)
(p/'BThirteenthWeightedPotential.ImportedAudit.lean.txt').write_text(audit)
manifest={'status':'FINITE_POTENTIAL_OBSTRUCTION_SOURCE_NATIVE_PENDING','module':'P196Research13.BThirteenthWeightedPotential','public_endpoints':4,'source_sha256':hashlib.sha256(header.encode()).hexdigest(),'audit_sha256':hashlib.sha256(audit.encode()).hexdigest(),'input_database_sha256':'7f509b6416324f027a56d7efdee3473e511515ab4924d46ca7f1ab8728e42a73','actual_data_command':['python','p196_backward_potential_v1/analyze_saved_potential.py'],'actual_data_exit':0,'new_physical_queries':0,'native_processes':0,'P196_verdict':'UNRESOLVED'}
(p/'source_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps(manifest))
