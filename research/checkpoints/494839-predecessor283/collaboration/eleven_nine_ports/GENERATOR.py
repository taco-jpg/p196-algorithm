from pathlib import Path
import hashlib, json
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_eleven_nine_ports'
S=D/'source/P196/W20ScalarT240';S.mkdir(parents=True,exist_ok=True)
def pin(s):
 b=s.encode();return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
old=(R/'frontier_pending/phase5_six_four_dual/source/P196/W20ScalarT240/ShiftedColumnDualTrap.lean').read_text()
helpers=old[old.index('private theorem take_getD'):old.index('theorem trace_no_dual_trap')]
body=old[old.index('  rcases edge_ports',old.index('theorem shifted_no_dual_trap')):]
body=body[:body.index('  have sharedExit')]
header='''import P196.W20ScalarT240.ShiftedColumnDualTrap
import P196.W20ScalarT240.MovingColumnDeadEnds

/-! The accepted immediate column dead end on nonadvancing shifted edges.
The actual destination uses index i, and the SAME A scalar exit is retained. -/
namespace W20ScalarT240.ShiftedColumnDeadEnds
open ColumnNormalization Terminal73WholeIncoming ShiftedColumnTrap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

'''
columns='''theorem shifted_columns (width t : Nat) (A B C : List Nat)
    (edgeA : edgeB width (t-1) A B=true)
    (edgeB' : edgeB width t B C=true)
    (clockA : clock (t-1)=0) (advanceA : advance (t-1)≠1)
    (clockB : clock t=1) (advanceB : advance t≠1) :
    ∀ j,0<j → j<width →
      ∃ x y z,Column (actualState t A B C j) (actualState t A B C (j+1)) x y z := by
'''+body+'''  exact columns

theorem shifted_no_low_dead_end (width t : Nat) (A B C : List Nat)
    (edgeA : edgeB width (t-1) A B=true)
    (edgeB' : edgeB width t B C=true)
    (clockA : clock (t-1)=0) (advanceA : advance (t-1)≠1)
    (clockB : clock t=1) (advanceB : advance t≠1)
    (i : Nat) (hi : 0<i) (hiw : i≤width)
    (la : lowCarryAt A (leftLow (t-1) (cut (t-1))) i=1)
    (ha : highCarryAt A (scalarCarry (t-1)) i=0)
    (lb : lowCarryAt B (leftLow t (cut t)) i=0)
    (hb : highCarryAt B (scalarCarry t) i=0)
    (hc : highCarryAt C (scalarCarry ((t+1)%240)) i=0)
    (prev : highDigitAt B (scalarCarry t) (i-1)=9) : False := by
  have columns := shifted_columns width t A B C edgeA edgeB' clockA advanceA clockB advanceB
  rcases edge_ports width (t-1) A B edgeA with
    ⟨_lenA,_lenB,_boundA,_lowA,_highA,_zeroA,endA,_startA,exitA⟩
  have sharedExit : (actualState t A B C width).loA=(actualState t A B C width).hiA :=
    endA.trans exitA.symm
  have entry : MovingColumnDeadEnds.LowDeadEnd (actualState t A B C i) := by
    refine ⟨la,ha,lb,hb,hc,?_⟩
    simpa only [actualState,show i≠0 by omega,↓reduceIte] using prev
  exact MovingColumnDeadEnds.trace_no_dead_end width i (actualState t A B C)
    hi hiw columns sharedExit (Or.inr entry)

#print axioms shifted_columns
#print axioms shifted_no_low_dead_end
end W20ScalarT240.ShiftedColumnDeadEnds
'''
text=header+helpers+columns
(S/'ShiftedColumnDeadEnds.lean').write_text(text)
pure='''import P196.W20ScalarT240.Terminal17HighSixthAlgebra

namespace W20ScalarT240.Terminal17ElevenNinePorts
open Terminal76Boundary Terminal17HighSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row23 (b c d e f : Fin 2) : List Nat :=
  (step 22 (Terminal17HighSixth.row22 1 9 0 b c d e) f.val).take 5

theorem nine_gate : ∀ b c d e f g : Fin 2,
    (((row21 1 9 0 b c d).getD 4 0+e.val)/10=1) →
    (((row23 b c d e f).getD 4 0+g.val)/10=0) →
    b.val=0 ∧ ((c.val=0 ∧ e.val=1) ∨ (c.val=1 ∧ e.val=0)) := by
  decide +kernel

theorem nine_rows : ∀ d f : Fin 2,
    row18 1 9 0=[1,15,17,3,3,9] ∧
    row19 1 9 0 0=[6,7,14,11,6,12] ∧
    row20 1 9 0 0 1=[12,15,9,3,14,5] ∧
    row21 1 9 0 0 1 d=[9,5,13,8,10] ∧
    Terminal17HighSixth.row22 1 9 0 0 1 d 0=[18,11,6,18,0] ∧
    row23 0 1 d 0 f=[16,11,8,15,9] := by
  decide +kernel

theorem row19_inner_one : ∀ b c : Fin 2,
    ((row19 1 9 0 b).getD 5 0+c.val)/10=1 := by
  decide +kernel

#print axioms nine_gate
#print axioms nine_rows
#print axioms row19_inner_one
end W20ScalarT240.Terminal17ElevenNinePorts
'''
(S/'Terminal17ElevenNinePortsAlgebra.lean').write_text(pure)
report={'mode':'deterministic source construction only; no numerical diagnostic or compiler invocation',
 'accepted_shifted_source':pin(old),'retained_private_helpers':pin(helpers),'retained_columns_body':pin(body),
 'new_sources':{p.name:pin(p.read_text()) for p in sorted(S.glob('*.lean'))}}
(D/'GENERATOR_BINDING.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps(report,ensure_ascii=False))
