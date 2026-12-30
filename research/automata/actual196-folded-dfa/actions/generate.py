"""Check the decimal histories and write the Lean action-inequality certificates."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'adjacent'))
from verify import first_pal, fold, realize, step

def letters(s):
    return [ord(c)-97 for c in s]

def word(s):
    center = 'none' if s[-1] == 'A' else 'some ' + str(2*(ord(s[-1])-66))
    return f'⟨{letters(s[:-1])}, {center}⟩'

def advance(s):
    return fold(step(realize(s)))

def certificate(a, b, first, moves):
    return f'⟨{a}, {b}, {word(first)}, [\n    ' + ',\n    '.join(moves) + ']⟩'

def skip(s, count, moves):
    for _ in range(count):
        s = advance(s)
        moves.append(f'.forward {word(s)}')
    return s

def generate(src, dest):
    out = Path(dest)
    out.mkdir(exist_ok=True)
    orbit = [196]
    for _ in range(95):
        orbit.append(step(orbit[-1]))
    rows = [[] for _ in range(19)]
    seen = set()
    script = src/'identities.log'
    for line in script.read_text().splitlines()[1:]:
        mode,x,y,t,idx,d,u,v = line.split()
        x,y,t,idx,d = map(int,(x,y,t,idx,d))
        assert u == fold(orbit[t])
        head,tail = letters(u[:idx]),word(u[idx+1:])
        if mode == 'square':
            assert x == y == ord(u[idx])-97 and v == u[:idx+1] + u[idx:]
            key = ((x,),(x,x))
            reverse = False
        else:
            assert mode == 'distinct' and x < y and sorted(letters(u[idx]+v[idx])) == [x,y]
            assert u[:idx] == v[:idx] and u[idx+1:] == v[idx+1:]
            key = ((x,),(y,))
            reverse = u[idx] > v[idx]
        assert key not in seen
        seen.add(key)
        moves = [f'.exchange {head} {tail} {str(reverse).lower()}']
        finish = skip(v,d,moves)
        assert step(realize(finish)) == first_pal(realize(v),d)
        rows[x].append((key,certificate(list(key[0]),list(key[1]),u,moves)))

    path = (src/'zero-five.log').read_text().splitlines()
    status, tested, last, d = path[0].split()
    assert status == 'FOUND' and int(tested) == 3
    t, first, _ = path[1].split()
    prev = int(t)
    s = first
    assert s == fold(orbit[prev])
    moves = []
    for exchange in path[1:]:
        t,u,v = exchange.split()
        s = skip(s,int(t)-prev,moves)
        assert s == u and len(u) == len(v)
        diff = [i for i,(a,b) in enumerate(zip(u,v)) if a != b]
        assert len(diff) == 1
        i, = diff
        assert {u[i],v[i]} == {'a','f'}
        moves.append(f'.exchange {letters(u[:i])} {word(u[i+1:])} {str(u[i] == "f").lower()}')
        s, prev = v, int(t)
    assert prev == int(last)
    finish = skip(s,int(d),moves)
    palindrome = first_pal(realize(s),int(d))
    assert step(realize(finish)) == palindrome
    key = ((0,),(5,))
    assert key not in seen
    rows[0].append((key,certificate([0],[5],first,moves)))
    seen.add(key)
    assert seen == {((a,),(b,)) for a,b in combinations(range(19),2)} | {((a,),(a,a)) for a in range(19)}
    module_prefix = 'P196.Automata.Actual196.FoldedDFA.TransitionActions.'
    prelude = """
/-! Generated certificates for the stated transition-action inequalities. -/
namespace Fusion196.TransitionActions
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
open Fusion196.LocalCounts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

"""
    footer = '\nend Fusion196.TransitionActions\n'
    for i, rows_i in enumerate(rows):
        row = ',\n  '.join(v for _,v in sorted(rows_i))
        s = f"""def witnesses{i} : List Certificate := [
  {row}]

theorem verified{i} : witnesses{i}.all Certificate.valid = true := by decide +kernel
"""
        (out/f'Data{i:02d}.lean').write_text('import '+module_prefix+'Core\n'+prelude+s+footer)
    imports = ''.join(f'import {module_prefix}Data{i:02d}\n' for i in range(19))
    s = """def certificates : List Certificate :=
  """+' ++ '.join(f'witnesses{i}' for i in range(19))+"""

theorem certificates_valid : certificates.all Certificate.valid = true := by
  simp only [certificates, List.all_append,
    """+', '.join(f'verified{i}' for i in range(19))+""", Bool.and_self]

def keys : List (List Nat × List Nat) := certificates.map Certificate.key

theorem distinct_key : ∀ a b : Fin 19, a.val < b.val → ([a.val],[b.val]) ∈ keys := by
  decide +kernel

theorem square_key : ∀ a : Fin 19, ([a.val],[a.val,a.val]) ∈ keys := by
  decide +kernel

/-- At least one state distinguishes the action of any two different letters. -/
theorem all_letters_distinct {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) (a b : Fin 19)
    (hne : a ≠ b) : (fun q => B.toDFA.step q a.val) ≠ fun q => B.toDFA.step q b.val := by
  intro eq
  have reject : ∀ key ∈ keys, ¬ SameAction B.toDFA key.1 key.2 :=
    row_sound _ (of_boolean B raw rb pass) certificates certificates_valid
  have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hv with hab | hba
  · exact reject _ (distinct_key a b hab) (fun q => congrFun eq q)
  · exact reject _ (distinct_key b a hba) (fun q => congrFun eq.symm q)

/-- Every letter acts non-idempotently somewhere. The statement includes letter 18. -/
theorem no_letter_idempotent {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) (a : Fin 19) :
    ¬ ∀ q, B.toDFA.step (B.toDFA.step q a.val) a.val = B.toDFA.step q a.val := by
  intro eq
  exact row_sound _ (of_boolean B raw rb pass) certificates certificates_valid _
    (square_key a) (fun q => (eq q).symm)

#print axioms all_letters_distinct
#print axioms no_letter_idempotent
"""
    (out/'All.lean').write_text(imports+prelude+s+footer)
    print(f'190 inequalities verified by decimal replay. The two-exchange palindrome is {palindrome}.')

if __name__ == '__main__':
    generate(Path(sys.argv[1]),Path(sys.argv[2]))
