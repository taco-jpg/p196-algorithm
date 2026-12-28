from pathlib import Path
import hashlib, json, re

R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/moving_column_dual_trap'
old_path=R/'semantic_pending/return_seven_tail_trap/source/P196/W20ScalarT240/MovingColumnTrap.lean'
dual_path=R/'frontier_pending/dual_entry_repair/source03/Terminal73IncomingDualTrap.lean'

def pin(b):
 if isinstance(b,str):b=b.encode()
 return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())

old=old_path.read_text();dual=dual_path.read_text()
assert pin(old)['git_blob']=='082efd58680a06e5cf43e670dde75d8b01879c20'
assert pin(dual)['git_blob']=='8c2ca55826102efcba55537fe36fb6c85c85d5cb'
helpers=old[old.index('private theorem take_getD'):old.index('/-- Only the accepted column propagator')]
assert len(re.findall(r'^private theorem ',helpers,re.M))==6
trace=old[old.index('theorem trace_no_trap'):old.index('#print axioms trace_no_trap')].rstrip()
trace=trace.replace('theorem trace_no_trap','theorem trace_no_dual_trap')
trace=re.sub(r'\bTrap\b','DualTrap',trace).replace('column_trap','column_dual_trap')
start=old.index('  rcases edge_ports width (t-1) A B edgeA with',old.index('theorem moving_no_trap'))
end=old.index('  have sharedExit',start)
column_body=old[start:end]
header='''import P196.W20ScalarT240.MovingColumnTrap
import P196.W20ScalarT240.Terminal73IncomingDualTrap

/-! The dual moving-column obstruction retains the accepted actualState.
The actual column construction is exposed additively because it was local
inside moving_no_trap. Its six helpers and complete construction block are
copied exactly from the accepted source; no old source is changed. -/
namespace W20ScalarT240.MovingColumnDualTrap
open ColumnNormalization Terminal73WholeIncoming Terminal73IncomingDualTrap
open MovingColumnTrap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

'''
columns='''/-- Reuse the identical actual A/B cuts at j and the moving C cuts at j-1.
No initial prefix or equality between different actual words is required. -/
theorem moving_columns (width t : Nat) (A B C : List Nat)
    (edgeA : edgeB width (t-1) A B=true)
    (edgeB' : edgeB width t B C=true)
    (clockA : clock (t-1)=0) (advanceA : advance (t-1)≠1)
    (clockB : clock t=1) (advanceB : advance t=1) :
    ∀ j,0<j → j<width →
      ∃ x y z,Column (actualState t A B C j) (actualState t A B C (j+1)) x y z := by
'''+column_body+'''  exact columns

#print axioms moving_columns

'''
actual='''/-- The dual entry cannot reach the common scalar normalization exit
of the identical moving source B. The target C index stays i-1. -/
theorem moving_no_dual_trap (width t : Nat) (A B C : List Nat)
    (edgeA : edgeB width (t-1) A B=true)
    (edgeB' : edgeB width t B C=true)
    (clockA : clock (t-1)=0) (advanceA : advance (t-1)≠1)
    (clockB : clock t=1) (advanceB : advance t=1)
    (i : Nat) (hi : 0<i) (hiw : i≤width)
    (lo : lowCarryAt B (leftLow t (cut t)) i=1)
    (hb : highCarryAt B (scalarCarry t) i=0)
    (hc : highCarryAt C (scalarCarry ((t+1)%240)) (i-1)=0)
    (prev : highDigitAt B (scalarCarry t) (i-1)=9) : False := by
  have columns := moving_columns width t A B C edgeA edgeB' clockA advanceA clockB advanceB
  rcases edge_ports width t B C edgeB' with
    ⟨_lenB,_lenC,_boundB,_lowB,_highB,_zeroB,endB,_startB,exitB⟩
  have sharedExit : (actualState t A B C width).loB=(actualState t A B C width).hiB :=
    endB.trans exitB.symm
  have trap : DualTrap (actualState t A B C i) := by
    refine ⟨lo,hb,hc,?_⟩
    simpa only [actualState,show i≠0 by omega,↓reduceIte] using prev
  exact trace_no_dual_trap width i (actualState t A B C) hi hiw columns sharedExit trap

#print axioms moving_no_dual_trap

end W20ScalarT240.MovingColumnDualTrap
'''
source=header+helpers+'''/-- The accepted dual propagator and equality of the two B exit carries
suffice. No incoming Run prefix or initial-state condition is assumed. -/
'''+trace+'\n\n#print axioms trace_no_dual_trap\n\n'+columns+actual
p=D/'source/P196/W20ScalarT240/MovingColumnDualTrap.lean';p.parent.mkdir(parents=True,exist_ok=True);p.write_text(source)
receipt=dict(schema='p196-moving-column-dual-source-construction-v1',source=pin(source),local_source=str(p),
 accepted_moving_source=pin(old),accepted_dual_source=pin(dual),
 unchanged_actual_state='W20ScalarT240.MovingColumnTrap.actualState',
 byte_exact_helpers=dict(count=6,pin=pin(helpers)),byte_exact_column_construction=pin(column_body),
 new_math='The generic trace proof substitutes the accepted DualTrap and column_dual_trap for Trap and column_trap; the same B exit equality contradicts carries1/0.',
 original_source_edits=0,native_calls=0,query_calls=0)
(D/'SOURCE_CONSTRUCTION.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
