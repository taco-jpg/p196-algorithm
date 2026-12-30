from pathlib import Path
import re,hashlib,json
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase25_forward';S=D/'source/P196/W20ScalarT240';S.mkdir(parents=True,exist_ok=True)
algebra='''import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal29PairFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row30 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 29 [17,v.val] a.val).take 2
def row31 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 30 (row30 v a) b.val).take 2
def row32 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 31 (row31 v a b) c.val).take 2
def row33 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 32 (row32 v a b c) d.val).take 1

def RowsProfile (v : Fin 19) (a b c d : Fin 2) : Prop :=
  c.val=1 ∧
  row30 v a=[15,13-9*a.val] ∧
  row31 v a b=[8,10] ∧
  row32 v a b c=[18,1] ∧
  row33 v a b c d=[10]

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (RowsProfile v a b c d) := by
  unfold RowsProfile
  infer_instance

def Gate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  headDigit (row30 v a)=15 →
  headDigit (row32 v a b c)=18 →
  headDigit (row33 v a b c d)=10 →
  v.val=16-5*a.val ∧ RowsProfile v a b c d

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate v a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate v a b c d := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal29PairFuture
'''
old=(R/'root_pending/checkpoint267/source/P196/W20ScalarT240/Terminal25PairFutureActual.lean').read_text()
old_pin=hashlib.sha1(f'blob {len(old.encode())}\0'.encode()+old.encode()).hexdigest()
assert old_pin=='2f3d8ad78ba55fffa1f1c55ccd4779aece68121d'
actual=old
actual=re.sub(r'(?<![0-9])(25|26|27|28|29)(?![0-9])',lambda m:str(int(m.group())+4),actual)
def rep(a,b):
 global actual
 assert a in actual,a
 actual=actual.replace(a,b)
rep('headDigit (rows.getD (base+29) [])=8','headDigit (rows.getD (base+29) [])=17')
rep('headDigit (rows.getD (base+30) [])=17','headDigit (rows.getD (base+30) [])=15')
rep('headDigit (rows.getD (base+32) [])=9','headDigit (rows.getD (base+32) [])=18')
rep('headDigit (rows.getD (base+33) [])=17','headDigit (rows.getD (base+33) [])=10')
rep('[8,v]','[17,v]');rep('[8,17-5*a.val]','[17,16-5*a.val]');rep('v=17-5*a.val','v=16-5*a.val')
rep('[17,14-9*a.val]','[15,13-9*a.val]');rep('[14,13]','[8,10]');rep('[9,7]','[18,1]')
rep('(scalarCarry (base+31)) 2=0','(scalarCarry (base+31)) 2=1')
rep('[8,12]','[17,11]');rep('[8,17]','[17,16]')
rep('caps_phase31_cut_two_zero','caps_phase31_cut_two_one')
actual=re.sub(r'\bc0\b','c1',actual)
for n,s in [('Terminal29PairFutureAlgebra',algebra),('Terminal29PairFutureActual',actual)]:
 p=S/(n+'.lean');p.write_text(s);b=s.encode();print(json.dumps({'path':str(p),'git_blob':hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}))
