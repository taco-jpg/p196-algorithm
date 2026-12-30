"""Regenerate the Lean image witnesses after an independent decimal replay."""
import itertools
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'power-refinement'))
from audit_models import first_pal,fold,ordinary,step

PREFIX='P196.Automata.Actual196.FoldedDFA.TransitionImages.'
PRELUDE="""
namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

"""
END='\nend Fusion196.TransitionImages\n'

def pair(s):
    return '['+','.join(str(ord(x)-97) for x in s)+']'

def word(w):
    center='none' if w[-1]=='A' else 'some '+str(2*(ord(w[-1])-66))
    return '⟨'+pair(w[:-1])+', '+center+'⟩'

def witness(a,b,t,d,rev,orbit):
    u=fold(orbit[t])
    p,q=(b,a) if rev else (a,b)
    assert u.startswith(p) and len(p)<len(u)
    tail=u[len(p):]
    alternate=q+tail
    n=ordinary(alternate)
    ending=first_pal(n,d)
    moves=['.r '+word(tail) if rev else '.l '+word(tail)]
    for _ in range(d):
        n=step(n)
        moves.append('.f '+word(fold(n)))
    assert step(n)==ending
    return '('+word(u)+', ['+', '.join(moves)+'])'

def generate(src,dst):
    dest=Path(dst)
    dest.mkdir(parents=True,exist_ok=True)
    orbit=[196]
    for _ in range(95):orbit.append(step(orbit[-1]))
    counts=[]
    total=0
    for x,row in enumerate(json.loads(Path(src).read_text())):
        k=len(row['clique'])
        assert x==row['letter'] and k>=2
        p=row['clique']
        assert sorted(set(p))==p and all(a.endswith(chr(97+x)) for a in p)
        pairs=list(itertools.combinations(p,2))
        assert len(pairs)==len(row['witnesses'])
        checked=[witness(a,b,*h,orbit) for (a,b),h in zip(pairs,row['witnesses'])]
        data=[]
        j=0
        for n in range(k-1,-1,-1):
            data.append('[\n    '+',\n    '.join(checked[j:j+n])+']' if n else '[]')
            j+=n
        assert j==len(checked)
        total+=j
        counts.append(k)
        ps='['+', '.join(pair(a[:-1]) for a in p)+']'
        table='[\n  '+',\n  '.join(data)+']'
        source=f"""def input{x} : List P := {ps}
def rows{x} : List (List Trace) := {table}

theorem checked{x} : checkClique (input{x}.map (fun p => p ++ [{x}])) rows{x} = true := by
  decide +kernel

theorem image{x} {{N : Nat}} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA {x} {k} :=
  checked_image B raw rb pass {x} input{x} rows{x} checked{x}
"""
        (dest/f'Letter{x:02d}.lean').write_text('import '+PREFIX+'Core\n'+PRELUDE+source+END)
    assert len(counts)==19 and total==329
    functions='\n'.join(f'  | {x} => {n}' for x,n in enumerate(counts))
    split=' ∨ '.join(f'x.val = {i}' for i in range(19))
    result=f"""def bound : Nat → Nat
{functions}
  | _ => 0

/-- Per-letter lower bounds on the cardinalities of the transition images. -/
theorem all_images {{N : Nat}} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) (x : Fin 19) :
    ImageAtLeast B.toDFA x.val (bound x.val) := by
  have h : {split} := by omega
  rcases h with {' | '.join('h'+str(i) for i in range(19))}
"""+''.join(f'  · rw [h{i}]\n    exact image{i} B raw rb pass\n' for i in range(19))+"""

#print axioms all_images
"""
    imports=''.join(f'import {PREFIX}Letter{i:02d}\n' for i in range(19))
    (dest/'All.lean').write_text(imports+PRELUDE+result+END)
    print('PASS: independently replayed 329 arithmetic paths across all 19 image bounds.')

if __name__=='__main__':
    generate(*sys.argv[1:])
