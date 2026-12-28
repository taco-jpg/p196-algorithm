from pathlib import Path
import ast,hashlib,json
ROOT=Path(__file__).resolve().parent;OLD=ROOT.parent/'checkpoint268/research'
target=ROOT/'source/P196/W20ScalarT240/FiveRowPhase24Controls.lean'
out=ROOT/'research/five_row_width23_controls.json'
assert not target.exists() and not out.exists()
raw=(ROOT/'research/five_row_column_result.json').read_bytes();data=json.loads(raw)
tree=ast.parse((OLD/'four_row_column_resume.py').read_text())
spec=(ROOT.parent/'checkpoint267/research/Spec_input.lean').read_text()
LR=ast.literal_eval(spec.split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),'saved_physical_checker','exec'))
cases=[];literals=[]
def ls(xs):return '['+','.join(map(str,xs))+']'
for b in data['bases']:
    base=b['base']
    for c in b['cases']:
        assert c['all_checks'] and c['width']<=23
        rows={k:q+[scalar(base+t)]*(23-c['width']) for (k,q),t in zip(c['rows'].items(),[23,24,25,26,27])}
        A,B,C,D,E=rows.values()
        checks={'edges':all(edge(23,base+23+j,s,t) for j,(s,t) in enumerate([(A,B),(B,C),(C,D),(D,E)])),
          'E_low_exit':norm(E,ll(base+27,(base+30)//4))[1]==sc(base+27),
          'E_high_exit':norm(E[::-1],sc(base+27))[1]==hh(base+27,(base+30)//4),
          'E_low_cut2':norm(E[:2],ll(base+27,(base+30)//4))[1]==1,
          'E_high_cut2':norm(E[2:][::-1],sc(base+27))[1]==0}
        assert all(checks.values()),(base,c['profile'],checks)
        cases.append({'base':base,'profile':c['profile'],'width':23,'rows':rows,'checks':checks})
        core='⟨'+str(base)+','+str(c['profile'])+',23,'+','.join(ls(rows[k]) for k in ['A','B','C','D'])+'⟩'
        literals.append('  ⟨'+core+','+ls(E)+'⟩')
out.write_text(json.dumps({'schema':'P196_FIVE_ROW_WIDTH23_CONTROLS_V1','status':'PENDING_LEAN_CERTIFICATE','source_result_sha256':hashlib.sha256(raw).hexdigest(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'graph_queries':0,'method':'Append scalar coefficients to saved witnesses; verify each concrete resulting width23 control. No general padding theorem is asserted.','cases':cases},indent=2)+'\n')
source='''import P196.W20ScalarT240.FourRowPhase24Controls

/-! Concrete width23 controls for the fifth SAME row. Only four original
physical edges and their normalization exits are asserted, not capsB. -/
namespace W20ScalarT240.FiveRowPhase24Controls
open FourRowPhase24Controls
set_option maxHeartbeats 0
set_option maxRecDepth 200000

structure Control where
  core : FourRowPhase24Controls.Control
  E : List Nat
  deriving Inhabited

def controls : List Control := [
'''+',\n'.join(literals)+'''
]

def controlB (w : Control) : Bool :=
  FourRowPhase24Controls.controlB w.core &&
  edgeB w.core.width (w.core.base+26) w.core.D w.E &&
  decide ((norm w.E (leftLow (w.core.base+27) (cut (w.core.base+27)))).2 = scalarCarry (w.core.base+27)) &&
  decide ((norm w.E.reverse (scalarCarry (w.core.base+27))).2 = leftHigh (w.core.base+27) (cut (w.core.base+27))) &&
  decide (w.E.take 2 = [14,13]) &&
  decide (lowCut w.E (w.core.base+27) 2 = 1) &&
  decide (highCut w.E (w.core.base+27) 2 = 0) &&
  decide (w.E.getD (w.core.width-1) 0 = scalar (w.core.base+27))

theorem controls_length : controls.length = 24 := rfl

theorem indexed_controls : ∀ (b : Fin 3) (p : Fin 8),
    let w := controls.getD (8*b.val+p.val) default
    w.core.base = 80*b.val ∧ w.core.profile = p.val ∧ controlB w = true := by
  decide +kernel

#print axioms controls_length
#print axioms indexed_controls
end W20ScalarT240.FiveRowPhase24Controls
'''
target.parent.mkdir(parents=True,exist_ok=True);target.write_text(source);b=target.read_bytes()
print(json.dumps({'path':str(target),'bytes':len(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'controls':len(cases)}))
