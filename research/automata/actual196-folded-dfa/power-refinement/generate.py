"""Independently replay word powers and generate kernel-checkable Lean data."""
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'adjacent'))
from verify import first_pal, fold, realize, step

def coeff(s):
    return [ord(c)-97 for c in s]

def word(s):
    center = 'none' if s[-1]=='A' else 'some '+str(2*(ord(s[-1])-66))
    return f'⟨{coeff(s[:-1])}, {center}⟩'

def generate(source,dest):
    orbit = [196]
    for _ in range(95):
        orbit.append(step(orbit[-1]))
    rows = [[] for _ in range(19)]
    seen = set()
    tests = 0
    for line in Path(source).read_text().splitlines():
        if line.startswith('TRIALS '):
            tests += int(line.split()[-1])
            continue
        x,a,b,t,position,d,reverse,u,v = line.split()
        x,a,b,t,position,d,reverse = map(int,(x,a,b,t,position,d,reverse))
        assert 0<=x<19 and 1<=a<b<=12 and 0<=t<=95
        assert u == fold(orbit[t]) and reverse in (0,1)
        aa,bb = chr(x+97)*a,chr(x+97)*b
        before,after = (bb,aa) if reverse else (aa,bb)
        head,tail = u[:position],u[position+len(before):]
        assert u == head+before+tail and v == head+after+tail
        assert (x,a,b) not in seen
        seen.add((x,a,b))
        n = realize(v)
        last = first_pal(n,d)
        moves = [f'.exchange {coeff(head)} {word(tail)} {str(bool(reverse)).lower()}']
        for _ in range(d):
            n = step(n)
            moves.append('.forward '+word(fold(n)))
        assert step(n) == last
        if (a,b) != (1,2):
            cert = f'⟨{coeff(aa)}, {coeff(bb)}, {word(u)}, [\n    ' + ',\n    '.join(moves) + ']⟩'
            rows[x].append(cert)
    assert len(seen)==138 and sum(map(len,rows))==119
    pre = 'P196.Automata.Actual196.FoldedDFA.PowerRefinement.'
    out = Path(dest)
    out.mkdir(exist_ok=True)
    header = """
/-! Generated witness data for the tested powers of letter actions. -/
namespace Fusion196.PowerRefinement
open Fusion196.TransitionActions Fusion196.LocalCounts
open Agent104.DFASafety Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

"""
    names = []
    for i,certs in enumerate(rows):
        for j in range(0,len(certs),9):
            name = f'Chunk{i:02d}_{j//9}'
            names.append(name)
            data = ',\n  '.join(certs[j:j+9])
            s = f"""def table{name} : List Certificate := [
  {data}]

theorem verified{name} : (table{name}.all Certificate.valid) = true := by decide +kernel
"""
            (out/(name+'.lean')).write_text('import P196.Automata.Actual196.FoldedDFA.TransitionActions.Core\n'+header+s+'\nend Fusion196.PowerRefinement\n')
    s = """def certificates : List Certificate :=
  """+' ++ '.join('table'+n for n in names)+"""

theorem certificates_valid : certificates.all Certificate.valid = true := by
  simp only [certificates, List.all_append,
    """+', '.join('verified'+n for n in names)+""", Bool.and_self]

theorem recorded_powers_distinct {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    ∀ key ∈ certificates.map Certificate.key, ¬ SameAction B.toDFA key.1 key.2 :=
  Fusion196.TransitionActions.row_sound _ (of_boolean B raw rb pass) certificates certificates_valid

def letters : List Nat := [1, 2, 4, 7, 8, 9, 15, 16]

theorem covered : ∀ x : Fin 19, x.val ∈ letters → ∀ b : Fin 13, 3 ≤ b.val →
    ([x.val], List.replicate b.val x.val) ∈ certificates.map Certificate.key := by
  decide +kernel

/-- Eight concrete letters differ from every tested higher power through twelve. -/
theorem short_powers_unequal {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true)
    (x : Fin 19) (hx : x.val ∈ letters) (b : Fin 13) (hb : 3 ≤ b.val) :
    ¬ SameAction B.toDFA [x.val] (List.replicate b.val x.val) :=
  recorded_powers_distinct B raw rb pass _ (covered x hx b hb)

#print axioms recorded_powers_distinct
#print axioms short_powers_unequal
"""
    (out/'All.lean').write_text(''.join(f'import {pre}{n}\n' for n in names)+header+s+'\nend Fusion196.PowerRefinement\n')
    print(f'{tests} terminating-history tests. Verified 138 histories, including 119 new power relations.')

if __name__=='__main__':
    generate(*sys.argv[1:])
