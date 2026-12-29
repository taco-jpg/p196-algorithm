"""Keep the exact edges touched by the two equal-length inputs."""
from strip import actual,padded
import json
from pathlib import Path

support="""import PaddedAliases

/-! A sparse transition certificate. Only the displayed edges are assumed.
    Any completion of one of these partial transition functions is excluded.
    The binary file and the archived emitter are outside the Lean theorem. -/
namespace Fusion196.Padded
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

abbrev Rows := List ((Nat × Nat) × Nat)

def follow (r : Rows) (i : Nat) : List Nat → Option Nat
  | [] => some i
  | x :: xs => (r.lookup (i,x)).bind fun j => follow r j xs

variable {N : Nat} {B : BooleanDFA N} {raw : Fin N → MonitorState → Bool}
    {rb : State → Fin N → Fin N → Bool}

def Extends (M : DFA N) (r : Rows) : Prop :=
  ∀ (q : Fin N) (x j : Nat), r.lookup (q.val,x) = some j → (M.step q x).val = j

theorem follow_ok {M : DFA N} {r : Rows} (h : Extends M r)
    (q : Fin N) (xs : List Nat) (j : Nat)
    (e : follow r q.val xs = some j) : (M.run q xs).val = j := by
  induction xs generalizing q with
  | nil => exact Option.some.inj e
  | cons x xs ih =>
    cases hx : r.lookup (q.val,x) with
    | none => simp [follow, hx] at e
    | some k =>
      rw [DFA.run_cons]
      apply ih
      rw [h q x k hx]
      simpa only [follow, hx, Option.bind_some] using e

def hit (r : Rows) (q : Nat) : Bool :=
  decide (follow r 0 w74.pairs = some q) &&
  decide (follow r 0 (fsnE.word 8).pairs = some q)

theorem hit_excludes (r : Rows) (q : Nat) (hh : hit r q = true)
    (he : Extends B.toDFA r) (pass : checkBooleanCertificate196 B raw rb = true) : False := by
  simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at hh
  have h1 := follow_ok he B.toDFA.start w74.pairs q hh.1
  have h2 := follow_ok he B.toDFA.start (fsnE.word 8).pairs q hh.2
  exact separate74 pass 8 (Fin.ext (h1.trans h2.symm))

theorem exact_length_collision :
    w74.pairs.length = (fsnE.word 8).pairs.length ∧
    w74.center = (fsnE.word 8).center ∧ w74 ≠ fsnE.word 8 := by decide +kernel

"""
def main():
    out=support
    data=[json.loads(l) for l in Path("matrix-paths.jsonl").read_text().splitlines()]
    assert [r['round'] for r in data]==[2,3,4,5]
    for row in data:
        i=row['round']
        path=row['paths'][0]
        assert path['t']==74 and path['pattern']=='fsnE' and path['zeros']==13
        source,alias=list(actual(74))[-1],padded('fsnE',13)
        edges={}
        for xs,ys in [(source[0],path['source']),(alias[0],path['alias'])]:
            assert len(ys)==len(xs)+1 and ys[0]==0 and ys[-1]==path['source'][-1]
            for q,x,j in zip(ys,xs,ys[1:]):
                assert edges.setdefault((q,x),j)==j
        q=path['source'][-1]
        out+=f'-- Matrix SHA-256 {row["sha256"]}\n'
        out+=f'def rows{i} : Rows := [\n'
        out+=',\n'.join(f'  (({a},{x}),{b})' for (a,x),b in edges.items())+']\n\n'
        out+=f'''theorem collision{i} : hit rows{i} {q} = true := by decide +kernel

theorem excludes{i} (he : Extends B.toDFA rows{i}) :
    checkBooleanCertificate196 B raw rb ≠ true :=
  hit_excludes rows{i} {q} collision{i} he

'''
    out+='''#print axioms exact_length_collision
#print axioms excludes2
#print axioms excludes3
#print axioms excludes4
#print axioms excludes5
end Fusion196.Padded
'''
    Path('ResetTraces.lean').write_text(out)

if __name__=='__main__': main()
