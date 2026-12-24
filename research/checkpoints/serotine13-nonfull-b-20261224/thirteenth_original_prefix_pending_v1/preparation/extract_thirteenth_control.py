"""Read one existing four-column path; do not rerun physical transitions."""
from pathlib import Path
import hashlib,json

root=Path(__file__).resolve().parent
saved=root/'thirteen_prefix_diagnostic'
layers=json.loads((saved/'layers.json').read_text())
edges=json.loads((saved/'edges.json').read_text())
indices=[None]*5;indices[4]=0;path=[None]*4
for depth in reversed(range(4)):
    matches=[e for e in edges if e['depth']==depth and e['target_index']==indices[depth+1]]
    assert len(matches)==1
    path[depth]=matches[0];indices[depth]=matches[0]['source_index']
assert indices[0]==0
ports=[layers[i][indices[i]][0] for i in range(5)]
assert all(len(ss)==13 for ss in ports)
inputs=[e['input'] for e in path]; outputs=[e['output'] for e in path]
assert inputs[:3] in [[5,14,2],[5,14,3],[5,14,7],[5,14,8]]
assert outputs==[11,11,0,0]
header='''import DeltaOneTripleOverflowDefs

/-! Lean specification and a fixed physical control for the already saved
four-column thirteen-clock diagnostic. The accepted original transition
and feed definitions are reused. No centre, complete canonical word,
original196 membership, or growth exclusion is claimed.
Pending compilation, official replay, and imported audits. -/
namespace P196Research13.BThirteenthPrefix

open Agent107.FoldedTransducer
open Direct196Overflow.DeltaOneTripleOverflow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def clock13 : List Nat := [0,1,0,0,1,0,0,0,1,1,0,0,0]
def initial13 : Node := ⟨clock13.map initial,0⟩

def inputs13 (g : Nat) : List Nat :=
  if g = 0 then [5] else if g = 1 then [14]
  else if g = 2 then [2,3,7,8] else List.range 19

def next13 (s : Node) : List Node :=
  (inputs13 s.grammar).flatMap fun a => (feed s.ports a).filterMap fun v =>
    (nextG s.grammar v.1).bind fun g =>
      if g = 8 then none else some ⟨v.2,g⟩

def layers13 : Nat → List Node
  | 0 => [normalize initial13]
  | n + 1 => (layers13 n).flatMap next13

'''
text=header
for i in range(1,5):
    ss=[f'⟨{s[0]},{s[1]},{s[2]},{s[3]},{str(s[4]).lower()}⟩' for s in ports[i]]
    text+=f'def controlPorts{i} : List FState :=\n  ['+',\n   '.join(ss)+']\n\n'
text+='''/-- Four exact original physical steps survive the fixed target prefix. -/
theorem four_column_physical_control :
'''
for i,(a,y) in enumerate(zip(inputs,outputs)):
    start='initial13.ports' if i==0 else f'controlPorts{i}'
    text+=f'    PhysicalStep {start} {a} controlPorts{i+1} {y}'+(' ∧\n' if i<3 else ' := by\n')
text+='''  simp only [initial13,clock13,List.map_cons,List.map_nil,
    controlPorts1,controlPorts2,controlPorts3,controlPorts4,
    PhysicalStep,Transition] <;> decide +kernel

/-- Exact saved diagnostic counts and one concrete surviving endpoint.
This is a finite-prefix control, not a full-word existence statement. -/
theorem four_layer_counts_and_control :
    (List.range 5).map (fun k => (layers13 k).length) = [1,8,16,32,136] ∧
      (⟨controlPorts4,4⟩ : Node) ∈ layers13 4 := by
  decide +kernel

#print axioms four_column_physical_control
#print axioms four_layer_counts_and_control

end P196Research13.BThirteenthPrefix
'''
output=root/'BThirteenthPrefixDefs.lean.txt';output.write_text(text)
receipt={'status':'SOURCE_ONLY_PATH_EXTRACTED_FROM_SAVED_DIAGNOSTIC','inputs':inputs,'outputs':outputs,'layer_indices':indices,'source':output.name,'source_sha256':hashlib.sha256(text.encode()).hexdigest(),'input_files':{n:hashlib.sha256((saved/n).read_bytes()).hexdigest() for n in ['layers.json','edges.json']},'new_physical_transitions':0,'new_graph_nodes':0,'native_processes':0}
(root/'thirteenth_control_extraction_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
