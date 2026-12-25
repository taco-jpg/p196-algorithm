#!/usr/bin/env python3
"""Render a SOURCE-ONLY row129 lookup decomposition from exact original literals.
No Lean, checker, graph, SCC, lookup evaluation, or physical transition is run.
The only numeric operations are source token counts and balanced syntax layout.
"""
from pathlib import Path
import hashlib,json,re,sys

PINS={
 "Phase129.lean":("95ecf9c8201cabee061b3a4da83d0d1d27b8deacbaf6686f55d18668f117115e",33006,1473,"SparseEntry","source"),
 "Phase130.lean":("3bef246424582cb29b36cd62ea363ef4144475969597ea2754e3c9b7e14ee9ec",266472,12086,"SparseEntry","target"),
 "Periods.lean":("6781626a626b11393de6aee65ceffacfbad0dc2efb171cc4b55a5d34b37d96d1",23962,1405,"PeriodEntry","period")
}
LEAF_ENTRIES=32 # Existing failed range width, retained; no benchmark/tuning.
BASE="PeriodicCapReturn.Full684QuadCertificate.Cut2"
MOD="P196."+BASE
OPTIONS="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 20000000\n"
def sha(b): return hashlib.sha256(b).hexdigest()
def parse(p,pin):
 b=p.read_bytes()
 assert sha(b)==pin[0] and len(b)==pin[1],(p,sha(b),len(b))
 text=b.decode()
 start=text.index(":= #[")+len(":= #[")
 end=text.index("\n]",start)
 body=text[start:end]
 entries=re.findall(r"⟨([0-9]+),([0-9]+)⟩",body)
 assert len(entries)==pin[2],(p,len(entries))
 residue=re.sub(r"⟨[0-9]+,[0-9]+⟩","",body)
 assert not residue.replace(",","").strip(),p
 return entries
def render_tree(prefix,typ,entries):
 lines=[]; leaves=[]; joins=[]
 for offset in range(0,len(entries),LEAF_ENTRIES):
  part=entries[offset:offset+LEAF_ENTRIES]
  name=f"{prefix}_leaf_{len(leaves):03d}"
  literals=",\n".join("  ⟨"+a+","+b+"⟩" for a,b in part)
  lines += [f"def {name} : ReadTree {typ} {len(part)} :=\n  .leaf #[\n{literals}\n]\n"]
  leaves.append((name,len(part)))
 def build(items):
  if len(items)==1: return items[0]
  k=len(items)//2
  left,nl=build(items[:k]); right,nr=build(items[k:])
  name=f"{prefix}_node_{len(joins):03d}"
  lines.append(f"def {name} : ReadTree {typ} {nl+nr} :=\n  ReadTree.join (m:={nl}) (n:={nr}) {left} {right}\n")
  joins.append((name,left,right,nl+nr))
  return name,nl+nr
 root,n=build(leaves)
 lines.append(f"def {prefix}Tree : ReadTree {typ} {n} := {root}\n")
 return "\n".join(lines),leaves,joins,root

def main():
 if len(sys.argv)!=3: raise SystemExit("usage: render_source.py EXACT_INPUT_DIRECTORY EMPTY_OUTPUT_DIRECTORY")
 inp=Path(sys.argv[1]); out=Path(sys.argv[2])
 out.mkdir(parents=True,exist_ok=False)
 entries={name:parse(inp/name,pin) for name,pin in PINS.items()}
 pieces=[]; layouts={}
 for name,pin in PINS.items():
  text,leaves,joins,root=render_tree(pin[4],pin[3],entries[name])
  pieces.append(text);layouts[pin[4]]=(leaves,joins,root)
 data=f"import {MOD}.ReadNormalForm\n\nnamespace {BASE}.ReadData\nopen ReadNormalForm\n{OPTIONS}\n"+(
 "/- Exact literal copies used solely by proof read normal forms.\n"
 "The original arrays remain imported and unchanged. Bindings are proved in\n"
 "ReadBindings; this file asserts no numerical result. UNCOMPILED. -/\n\n"
 )+"\n".join(pieces)+f"\nend {BASE}.ReadData\n"
 (out/"ReadData.lean.txt").write_text(data)
 bindings=f"""import {MOD}.ReadData
import {MOD}.Phase129
import {MOD}.Phase130
import {MOD}.Periods

namespace {BASE}.ReadBindings
open ReadNormalForm ReadData
{OPTIONS}
/- These are genuine kernel obligations, not hash assumptions. The potentially
large representation equalities are isolated from every physical check.
All declarations are UNCOMPILED until the official gate accepts them. -/

theorem source_binding : sourceTree.toList=Phase129.entries.toList := by rfl
theorem target_binding : targetTree.toList=Phase130.entries.toList := by rfl
theorem period_binding : periodTree.toList=periodEntries.toList := by rfl

theorem source_size : Phase129.entries.size=1473 := by rfl
theorem target_size : Phase130.entries.size=12086 := by rfl
theorem period_size : periodEntries.size=1405 := by rfl

theorem source_get (i : Nat) : sourceTree.get? i=Phase129.entries[i]? :=
  ReadTree.get_eq_array sourceTree Phase129.entries source_binding i
theorem target_get (i : Nat) : targetTree.get? i=Phase130.entries[i]? :=
  ReadTree.get_eq_array targetTree Phase130.entries target_binding i
theorem period_get (i : Nat) : periodTree.get? i=periodEntries[i]? :=
  ReadTree.get_eq_array periodTree periodEntries period_binding i

def sourceLabel (key : Nat) : Option Label :=
  findLabelRead sourceTree.get? key 32 0 1473
def targetLabel (key : Nat) : Option Label :=
  findLabelRead targetTree.get? key 32 0 12086
def periodValue (key : Nat) : Nat :=
  (findPeriodRead periodTree.get? key 32 0 1405).getD 1

theorem sourceLabel_eq (key : Nat) :
    sourceLabel key=findLabel Phase129.entries key 32 0 Phase129.entries.size := by
  rw [source_size]
  exact findLabelRead_eq Phase129.entries sourceTree.get? source_get key 32 0 1473
theorem targetLabel_eq (key : Nat) :
    targetLabel key=findLabel Phase130.entries key 32 0 Phase130.entries.size := by
  rw [target_size]
  exact findLabelRead_eq Phase130.entries targetTree.get? target_get key 32 0 12086
theorem periodValue_eq (key : Nat) :
    periodValue key=(findPeriod periodEntries key 32 0 periodEntries.size).getD 1 := by
  rw [period_size]
  exact congrArg (fun v : Option Nat => v.getD 1)
    (findPeriodRead_eq periodEntries periodTree.get? period_get key 32 0 1405)

#print axioms source_binding
#print axioms target_binding
#print axioms period_binding
#print axioms sourceLabel_eq
#print axioms targetLabel_eq
#print axioms periodValue_eq
end {BASE}.ReadBindings
"""
 (out/"ReadBindings.lean.txt").write_text(bindings)
 pilot=f"""import {MOD}.ReadBindings
import P196.PeriodicCapReturn.Full684QuadCertificate.SparseCoverage

/-! SOURCE-ONLY replacement proof of the exact original row129 equation.
Original pilotRows, pilotCertificate, checker, witnesses, fuel and options
are unchanged. Only proven lookup equations and stock List.all composition
are used to factor reduction. No numerical leaf has run or passed. -/
namespace {BASE}
open ReadData ReadBindings
{OPTIONS}
def pilotRows : Nat → Array SparseEntry
  | 129 => Phase129.entries
  | 130 => Phase130.entries
  | _ => #[]

def pilotCertificate : Certificate :=
  sparseCertificate pilotRows periodEntries

private def pilotEntryCheck (e : SparseEntry) : Bool :=
  nodeAtB pilotCertificate 2 129
    (PeriodicCapReturn.Full684QuadCertificate.SparseCoverage.unpackedCode e.code)

private theorem source_label (A : List Nat) :
    pilotCertificate.label 129 A =
      (if A.length=4 then sourceLabel (packedCode A) else none) := by
  simp only [pilotCertificate,sparseCertificate,pilotRows,sourceLabel_eq]

private theorem target_label (A : List Nat) :
    pilotCertificate.label 130 A =
      (if A.length=4 then targetLabel (packedCode A) else none) := by
  simp only [pilotCertificate,sparseCertificate,pilotRows,targetLabel_eq]

private theorem period_value (r : Nat) :
    pilotCertificate.period r=periodValue r := by
  simp only [pilotCertificate,sparseCertificate,periodValue_eq]

private theorem next_phase : (129+1)%228=130 := rfl

"""
 leaves,joins,root=layouts["source"]
 for name,n in leaves:
  pilot+=f"""private theorem checked_{name} :
    {name}.toList.all pilotEntryCheck=true := by
  simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
    edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  decide

"""
 for name,left,right,n in joins:
  pilot+=f"""private theorem checked_{name} :
    {name}.toList.all pilotEntryCheck=true := by
  change ({left}.toList ++ {right}.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_{left},checked_{right}⟩

"""
 pilot+=f"""private theorem sparse_row129_checked :
    PeriodicCapReturn.Full684QuadCertificate.SparseCoverage.sparseRowB
      pilotRows periodEntries 2 129=true := by
  change Phase129.entries.all pilotEntryCheck=true
  rw [← Array.all_toList]
  rw [← source_binding]
  exact checked_{root}

theorem row129_checked : rowB pilotCertificate 2 129=true := by
  exact PeriodicCapReturn.Full684QuadCertificate.SparseCoverage.rowB_of_sparseRowB
    pilotRows periodEntries 2 129 sparse_row129_checked

#print axioms row129_checked
end {BASE}
"""
 (out/"Pilot129.lean.txt").write_text(pilot)
 manifest={
 "status":"SOURCE_ONLY_UNCOMPILED_NO_NUMERICAL_EXECUTION",
 "original_input_pins":{name:{"sha256":p[0],"bytes":p[1],"entries":p[2]} for name,p in PINS.items()},
 "leaf_entries":LEAF_ENTRIES,
 "leaf_width_origin":"unchanged 32-entry width in failed source 6269ccac; not benchmarked",
 "source_leaves":len(leaves),"source_join_proofs":len(joins),
 "physical_witnesses_per_labelled_node":38,
 "row_endpoint":"PeriodicCapReturn.Full684QuadCertificate.Cut2.row129_checked",
 "input_semantic_operations":[],
 "copy_only_literal_pairs":sum(len(v) for v in entries.values()),
 "files":{}
 }
 for p in sorted(out.iterdir()):
  b=p.read_bytes();manifest["files"][p.name]={"sha256":sha(b),"bytes":len(b)}
 (out/"GENERATED_SOURCE_MANIFEST.json").write_text(json.dumps(manifest,indent=2)+"\n")
 print(json.dumps(manifest,indent=2))

if __name__=="__main__": main()
