"""Consume exactly the four already-checked trees. Build no predecessor rows."""
import hashlib,json,re,subprocess,sys
from pathlib import Path
src=Path(sys.argv[1])
entries=[]
for line in Path('SUPPLIERS.txt').read_text().splitlines():
    m,blob,o,h=line.split()
    p=src/(m+'.lean')
    assert subprocess.check_output(['git','hash-object',p]).decode().strip()==blob
    if 'Direct196Nongrowth/' not in m:continue
    rows=[(int(i),json.loads(w),int(r)) for i,w,r in re.findall(r'RankTree.node (\d+) (\[.*?\]) (\d+)',p.read_text())]
    print(p.stem,len(rows),max(r for _,_,r in rows))
    entries+=rows
assert len(entries)==len(set(i for i,_,r in entries))==164
words=[w for i,w,r in sorted(entries)]
Path('prefix164.json').write_text(json.dumps(words,separators=(',',':'))+'\n')
header="""import PrefixBarrier
import ShortGuard
namespace Fusion196.Forward
open DecimalDigits FoldedDecimal Lychrel196
open Agent107.FoldedTransducer
open SevenColumnProjection
open SevenColumn.Certificate (wordCode)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 120000

def treeWords : List (List Nat) := [
"""
body="""

def increasing (last : Nat) : List (List Nat) → Bool
  | [] => true
  | p::ps => decide (last < wordCode p) && increasing (wordCode p) ps

theorem increasing_sound (last : Nat) (ps : List (List Nat)) (h : increasing last ps = true) :
    ps.Nodup ∧ ∀ p ∈ ps, last < wordCode p := by
  induction ps generalizing last with
  | nil => simp
  | cons w ws ih =>
    simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hn,he⟩ := ih _ h.2
    refine ⟨List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (he _ h),hn⟩,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact h.1
    · exact Nat.lt_trans h.1 (he _ hp)

theorem certified_list :
    treeWords.length = 164 ∧ treeWords.Nodup ∧ ∀ w ∈ treeWords, block164 w = true := by
  refine ⟨by decide +kernel, (increasing_sound 0 treeWords (by decide +kernel)).1, ?_⟩
  exact List.all_eq_true.mp (by decide +kernel : treeWords.all block164 = true)

theorem all164 {L t : Nat} {d : Nat → Nat}
    (hc : Canonical (orbit 196 t) d L) (hw : 5 ≤ L) :
    wordPrefix (columnSum d L) 5 ∉ treeWords := by
  intro hm
  have he := certified_list.2.2 _ hm
  rw [no_tree_prefix hc hw] at he
  contradiction

def productGuard := both (both gate smallGuard) (outside 5 block164)

theorem product_closed : ClosedFrom productGuard :=
  both_closed (both_closed gate_closed small_closed) block164_closed

theorem product_live {L t : Nat} {d : Nat → Nat} (hc : Canonical (orbit 196 t) d L) :
    productGuard (foldPrefix L (columnSum d L)) = true :=
  actual_in product_closed (t:=t) ⟨d,L,hc,rfl⟩

#print axioms certified_list
#print axioms all164
#print axioms product_closed
#print axioms product_live
end Fusion196.Forward
"""
Path('CombinedCuts.lean').write_text(header+',\n'.join('  '+json.dumps(w,separators=(',',':')) for w in words)+']'+body)
