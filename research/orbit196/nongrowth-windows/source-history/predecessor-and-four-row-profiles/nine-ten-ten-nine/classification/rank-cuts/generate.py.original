#!/usr/bin/env python3
"""Render the literal saved 23-row selection; no inverse or rank search."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
selection = ROOT.parent / "p9_rank_selection.json"
data = json.loads(selection.read_text())
assert len(data["rows"]) == 23 and len(data["roots"]) == 18
rows = []
for word, parents_a, parents_b in data["rows"]:
    # The selected packet's stated rank is zero for a terminal row and one
    # for its immediate child. No recursive rank propagation is performed.
    rank = 1 if parents_a or parents_b else 0
    pivot = 1
    for digit in word:
        pivot = 19 * pivot + digit
    rows.append((pivot, word, rank))
rows.sort()
assert len({tuple(w) for _,w,_ in rows}) == 23
lookup = {tuple(w): (a,b) for w,a,b in data["rows"]}
for word, a, b in data["rows"]:
    for parent in a + b:
        assert lookup[tuple(parent)] == ([], [])

def word(w):
    return "[" + ",".join(map(str,w)) + "]"

def build_tree(items):
    if not items:
        return "RankTree.empty", "True.intro"
    middle = len(items)//2
    i, (pivot, w, rank) = items[middle]
    left, left_proof = build_tree(items[:middle])
    right, right_proof = build_tree(items[middle+1:])
    return (f"(RankTree.node {pivot} {word(w)} {rank}\n  {left}\n  {right})",
            f"⟨{left_proof}, fast_row_{i:03d}, {right_proof}⟩")

tree, tree_proof = build_tree(list(enumerate(rows)))
roots_literal = "[\n  " + ",\n  ".join(word(w) for w in data["roots"]) + "\n]"
ns = "P196.Direct196Nongrowth.QGrowingEighteenRankCuts"
prefix = '''import P196.Agent104P620Witness.FastInverse
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
Rank certificate for eighteen growing Q parents of the P9 classifier.
The twenty-three literal rows are selected from the already saved relation
4da280e3bd060efab543a3f1fe666b4175d01016, projection
3007bca4e2b910a223dea350c887f6cddd4b4203. No new inverse enumeration
or rank propagation was used to prepare the source.

Every complete predecessor row is checked in the Lean kernel. Membership
equivalence transports these checks to the original predecessor relation.
The numeric consumer reuses the accepted width-and-age theorem on the same
canonical row of the same supplied positive-seed orbit.
-/
namespace P196.Direct196Nongrowth.QGrowingEighteenRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

'''
source = prefix + f"def rankTree : RankTree :=\n  {tree}\n\ndef cutRoots : List Word := {roots_literal}\n\n"
source += '''/-- The six growing predecessor forms for a supplied final digit. -/
def growthRoots (z : Nat) : List Word := [
  [18,1,18,0,z],
  [18,1,18,0,z+9],
  [18,1,18,9,z+9],
  [18,10,18,0,z],
  [18,10,18,0,z+9],
  [18,10,18,9,z+9]
]

'''
for i,(_,w,r) in enumerate(rows):
    source += f"private theorem fast_row_{i:03d} :\n    checkRow rankTree SevenColumn.fastPrefixPredecessors {word(w)} {r} = true := by\n  decide +kernel\n\n"
source += f"private theorem checked_fast_rows :\n    CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by\n  exact {tree_proof}\n\n"
source += '''theorem checked_rows :
    CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact checkedRows_of_complete_enumeration
    (tree := rankTree)
    (pred := SevenColumn.prefixPredecessors)
    (fast := SevenColumn.fastPrefixPredecessors)
    checked_fast_rows
    (fun p q h =>
      (SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h)

theorem checked_widths :
    rankTree.All (fun w _r => w.length = 5 ∧
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
  decide

theorem checked_initials :
    cutRoots.all (checkInitial rankTree 1) = true := by
  decide

/-- Every displayed growing predecessor at z = 7, 8, or 9 is in the
eighteen-root certificate. This interface preserves its literal word. -/
theorem growthRoot_mem_cutRoots (z : Nat) (hz : z = 7 ∨ z = 8 ∨ z = 9)
    (w : Word) (hw : w ∈ growthRoots z) : w ∈ cutRoots := by
  have hc : (growthRoots z).all (fun p => decide (p ∈ cutRoots)) = true := by
    rcases hz with rfl | rfl | rfl <;> decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) w hw)

/-- At age at least two, every positive-seed orbit avoids all eighteen
growing Q prefixes in this complete rank certificate. -/
theorem numeric_after_two_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots) := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r, hr, hr1⟩ := checkInitial_sound hc
  have htime :=
    P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
      rankTree checked_rows checked_widths n hn t d L r hd hL hr
  omega

#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms growthRoot_mem_cutRoots
#print axioms numeric_after_two_no_cut_prefix

end P196.Direct196Nongrowth.QGrowingEighteenRankCuts
'''
out = ROOT / "original"
out.mkdir(exist_ok=True)
path = out / "QGrowingEighteenRankCuts.lean"
assert not path.exists(), "Preserve an existing generated source instead of overwriting"
path.write_text(source)
audit = f'''import {ns}

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example : CheckedRows {ns}.rankTree SevenColumn.prefixPredecessors :=
  {ns}.checked_rows

example :
    {ns}.rankTree.All (fun w _r => w.length = 5 ∧
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) :=
  {ns}.checked_widths

example : {ns}.cutRoots.all
    (checkInitial {ns}.rankTree 1) = true :=
  {ns}.checked_initials

example (z : Nat) (hz : z = 7 ∨ z = 8 ∨ z = 9) (w : Word)
    (hw : w ∈ ([
      [18,1,18,0,z], [18,1,18,0,z+9], [18,1,18,9,z+9],
      [18,10,18,0,z], [18,10,18,0,z+9], [18,10,18,9,z+9]
    ] : List Word)) : w ∈ ({roots_literal} : List Word) :=
  {ns}.growthRoot_mem_cutRoots z hz w hw

example
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ ({roots_literal} : List Word)) :=
  {ns}.numeric_after_two_no_cut_prefix n t hn ht d L hd hL

#print axioms {ns}.checked_rows
#print axioms {ns}.checked_widths
#print axioms {ns}.checked_initials
#print axioms {ns}.growthRoot_mem_cutRoots
#print axioms {ns}.numeric_after_two_no_cut_prefix
'''
(out / "QGrowingEighteenRankCutsAudit.lean").write_text(audit)
(ROOT / "SAVED_SELECTION.json").write_bytes(selection.read_bytes())
def ident(p):
    b=p.read_bytes()
    return {"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
manifest={"source":ident(path),"audit":ident(out / "QGrowingEighteenRankCutsAudit.lean"),
          "selection":ident(ROOT / "SAVED_SELECTION.json"),"rows":23,"roots":18,
          "rank_choices":[{"word":w,"rank":r} for _,w,r in rows],
          "new_inverse_enumerations":0,"rank_searches":0}
(ROOT / "GENERATION.json").write_text(json.dumps(manifest,indent=2)+"\n")
print(json.dumps(manifest,indent=2))
