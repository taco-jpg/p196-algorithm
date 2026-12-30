from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
data=json.loads((ROOT/'research/four_row_width23_result.json').read_text())
target=ROOT/'source/P196/W20ScalarT240/FourRowPhase24Controls.lean'
assert not target.exists()
def ls(a):return '['+','.join(map(str,a))+']'
rows=[]
for b in data['bases']:
    for c in b['cases']:
        assert c['all_checks']
        rows.append('  ⟨'+str(b['base'])+','+str(c['profile'])+',23,'+','.join(ls(c['rows'][k]) for k in ['A','B','C','D'])+'⟩')
source='''import P196.W20ScalarT240.Spec

/-! Exact local controls from the saved four-row graph. These are three
physical edges at phases23..25, with the fourth row's normalization exits.
They realize all eight phase24 entry profiles at width23 in all three bases.
They do not assert a 240-row cap or any P196 verdict. -/
namespace W20ScalarT240.FourRowPhase24Controls
set_option maxHeartbeats 0
set_option maxRecDepth 200000

structure Control where
  base : Nat
  profile : Nat
  width : Nat
  A : List Nat
  B : List Nat
  C : List Nat
  D : List Nat
  deriving Inhabited

def controls : List Control := [
'''+',\n'.join(rows)+'''
]

def lowCut (q : List Nat) (t k : Nat) : Nat :=
  (norm (q.take k) (leftLow t (cut t))).2
def highCut (q : List Nat) (t k : Nat) : Nat :=
  (norm (q.drop k).reverse (scalarCarry t)).2
def entryA (p : Nat) : List Nat :=
  if p < 2 then [16,11,4] else if p < 4 then [16,11,9] else [16,11,8]
def entryB (p : Nat) : List Nat :=
  if p < 4 then [14,3,9] else [14,3,18]

def controlB (w : Control) : Bool :=
  edgeB w.width (w.base+23) w.A w.B &&
  edgeB w.width (w.base+24) w.B w.C &&
  edgeB w.width (w.base+25) w.C w.D &&
  decide (w.width = 23) &&
  decide ((norm w.D (leftLow (w.base+26) (cut (w.base+26)))).2 = scalarCarry (w.base+26)) &&
  decide ((norm w.D.reverse (scalarCarry (w.base+26))).2 = leftHigh (w.base+26) (cut (w.base+26))) &&
  decide (w.A.take 3 = entryA w.profile) &&
  decide (w.B.take 3 = entryB w.profile) &&
  decide (w.C.take 2 = [8,12]) && decide (w.D.take 2 = [17,5]) &&
  decide (lowCut w.A (w.base+23) 3 = if 2 ≤ w.profile ∧ w.profile < 4 then 1 else 0) &&
  decide (highCut w.A (w.base+23) 3 = if w.profile < 4 then 0 else 1) &&
  decide (lowCut w.B (w.base+24) 3 = if w.profile < 4 then 0 else 1) &&
  decide (highCut w.B (w.base+24) 3 = if 6 ≤ w.profile then 1 else 0) &&
  decide (lowCut w.C (w.base+25) 2 = 1) &&
  decide (highCut w.C (w.base+25) 2 = 1) &&
  decide (lowCut w.D (w.base+26) 2 = 0) &&
  decide (highCut w.D (w.base+26) 2 = w.profile % 2) &&
  decide (w.A.getD (w.width-1) 0 = scalar (w.base+23)) &&
  decide (w.B.getD (w.width-1) 0 = scalar (w.base+24)) &&
  decide (w.C.getD (w.width-1) 0 = scalar (w.base+25)) &&
  decide (w.D.getD (w.width-1) 0 = scalar (w.base+26))

theorem controls_length : controls.length = 24 := rfl

theorem indexed_controls : ∀ (b : Fin 3) (p : Fin 8),
    let w := controls.getD (8*b.val+p.val) default
    w.base = 80*b.val ∧ w.profile = p.val ∧ controlB w = true := by
  decide +kernel

#print axioms controls_length
#print axioms indexed_controls
end W20ScalarT240.FourRowPhase24Controls
'''
target.parent.mkdir(parents=True,exist_ok=True)
target.write_text(source)
raw=target.read_bytes()
print(json.dumps({'path':str(target),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}))
