"""Emit original-arithmetic finite checks, without trusting graph generation."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
rows = json.loads((HERE/'canonical_pair_witnesses.json').read_text())['witnesses']
witnesses = {(r['x'],r['y']):r for r in rows}
header = r'''import P196.Actual196NongrowthAdjacency.Profiles

/-!
Every Compatible pair occurs in a positive canonical ordinary number whose
first palindrome is exactly three genuine nongrowth additions later.
These are explicit ordinary witnesses, not members of the orbit of 196.
Original decimal reversal, canonical representation, carries, and columns
are checked directly. No graph-search correctness is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.CanonicalSharpness

open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def digit (n i : Nat) : Nat := n / 10 ^ i % 10

def FiniteCanonical (n L : Nat) : Prop :=
  0 < L ∧ 0 < digit n (L - 1) ∧ value (digit n) L = n

instance (n L : Nat) : Decidable (FiniteCanonical n L) := by
  unfold FiniteCanonical
  infer_instance

theorem finiteCanonical_sound {n L : Nat} (h : FiniteCanonical n L) :
    Canonical n (digit n) L := by
  refine ⟨h.1, ?_, h.2.1, h.2.2⟩
  intro i _
  have hm := Nat.mod_lt (n / 10 ^ i) (by decide : 0 < 10)
  change n / 10 ^ i % 10 ≤ 9
  omega

structure Witness where
  n : Nat
  width : Nat
  index : Nat
  deriving Repr, DecidableEq

def Satisfies (w : Witness) (x y : Nat) : Prop :=
  0 < w.n ∧
  FiniteCanonical w.n w.width ∧
  FiniteCanonical (step w.n) w.width ∧
  FiniteCanonical (step (step w.n)) w.width ∧
  FiniteCanonical (step (step (step w.n))) w.width ∧
  carry (columnSum (digit w.n) w.width) w.width = 0 ∧
  carry (columnSum (digit (step w.n)) w.width) w.width = 0 ∧
  carry (columnSum (digit (step (step w.n))) w.width) w.width = 0 ∧
  ¬ Palindrome w.n ∧ ¬ Palindrome (step w.n) ∧
  ¬ Palindrome (step (step w.n)) ∧ Palindrome (step (step (step w.n))) ∧
  w.index + 1 < w.width ∧
  columnSum (digit w.n) w.width w.index = x ∧
  columnSum (digit w.n) w.width (w.index + 1) = y

instance (w : Witness) (x y : Nat) : Decidable (Satisfies w x y) := by
  unfold Satisfies
  infer_instance

/-- An ordinary, actual-carry witness. All four words have the SAME width,
and the first three transitions have their own actual zero terminal carries.
The original time0 word is also required not to be a palindrome. -/
def OrdinaryFirstHitPair (x y : Nat) : Prop :=
  ∃ n L i, 0 < n ∧
    (∀ k, k ≤ 3 → Canonical (orbit n k) (digit (orbit n k)) L) ∧
    (∀ k, k < 3 → carry (columnSum (digit (orbit n k)) L) L = 0) ∧
    Palindrome (orbit n 3) ∧ (∀ k, k < 3 → ¬ Palindrome (orbit n k)) ∧
    i + 1 < L ∧ columnSum (digit n) L i = x ∧
    columnSum (digit n) L (i + 1) = y

theorem satisfies_sound {w : Witness} {x y : Nat} (h : Satisfies w x y) :
    OrdinaryFirstHitPair x y := by
  rcases h with ⟨hn, h0, h1, h2, h3, hc0, hc1, hc2,
    hp0, hp1, hp2, hp3, hi, hx, hy⟩
  refine ⟨w.n, w.width, w.index, hn, ?_, ?_, hp3, ?_, hi, hx, hy⟩
  · intro k hk
    have cases_k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases_k with rfl | rfl | rfl | rfl
    · exact finiteCanonical_sound h0
    · exact finiteCanonical_sound h1
    · exact finiteCanonical_sound h2
    · exact finiteCanonical_sound h3
  · intro k hk
    have cases_k : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases_k with rfl | rfl | rfl
    · exact hc0
    · exact hc1
    · exact hc2
  · intro k hk
    have cases_k : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases_k with rfl | rfl | rfl
    · exact hp0
    · exact hp1
    · exact hp2

'''
parts = [header, 'def witnessTable : Array Witness := #[\n']
for x in range(19):
    line=[]
    for y in range(19):
        r=witnesses.get((x,y))
        vals=(r['n'],r['width'],r['index']) if r else (0,0,0)
        line.append('⟨%s, %s, %s⟩'%vals)
    parts.append('  '+', '.join(line)+(',' if x<18 else '')+'\n')
parts.append(']\n\ndef witness (x y : Nat) : Witness := witnessTable.getD (19 * x + y) ⟨0,0,0⟩\n\n')
for x in range(19):
    parts.append(f'theorem checked_row_{x:02} : ∀ y : Symbol,\n'
                 f'    Compatible {x} y.val → Satisfies (witness {x} y.val) {x} y.val := by\n  decide\n\n')
parts.append('theorem all_compatible_checks (x y : Symbol) (h : Compatible x.val y.val) :\n'
             '    Satisfies (witness x.val y.val) x.val y.val := by\n'
             '  have hx := x.isLt\n'
             '  have hx_cases : '+' ∨ '.join(f'x.val = {x}' for x in range(19))+' := by omega\n'
             '  rcases hx_cases with '+' | '.join(f'h{x}' for x in range(19))+'\n')
for x in range(19):
    parts.append(f'  · simpa only [h{x}] using (checked_row_{x:02} y (by simpa only [h{x}] using h))\n')
parts.append('''
/-- Full physical boundary conditions and exact first-hit timing remove no
additional pairs from the169-pair Compatible relation. No orbit196 inclusion
is asserted for these ordinary witnesses. -/
theorem every_compatible_pair_has_first_hit_three (x y : Symbol)
    (h : Compatible x.val y.val) : OrdinaryFirstHitPair x.val y.val :=
  satisfies_sound (all_compatible_checks x y h)

theorem witness_table_length : witnessTable.size = 361 := by decide

#print axioms finiteCanonical_sound
#print axioms satisfies_sound
#print axioms all_compatible_checks
#print axioms every_compatible_pair_has_first_hit_three
#print axioms witness_table_length

end P196.Actual196NongrowthAdjacency.CanonicalSharpness
''')
dest=ROOT/'lean/P196/Actual196NongrowthAdjacency/CanonicalSharpness.lean'
dest.write_text(''.join(parts))
print(dest)
