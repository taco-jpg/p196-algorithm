#!/usr/bin/env python3
"""Render the next complete row from preserved data; execute no checker."""
from pathlib import Path
import hashlib
import json
import re
import zipfile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / 'full684_original_sources_recovery_0001' / 'P196_Full684_Emitted_Lean_Sources_UNCOMPILED_2026-12-24.zip'
MEMBER = 'cut2/emitted/sources/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/Phase128.lean.txt'
EXPECTED = 'cc709d2343cb81de64b5781669ac1455e9b50c5ac0c6b8beab66fd54ededc376'
BASE = 'P196.PeriodicCapReturn.Full684QuadCertificate.Cut2'
NS = 'PeriodicCapReturn.Full684QuadCertificate.Cut2'
DATA = NS + '.Row128.ReadData'
CTX = NS + '.SparseChecks.Phase128'
OPTIONS = 'set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 20000000\n'
files = {}
modules = []
endpoints = []

def digest(b):
    return hashlib.sha256(b).hexdigest()

def emit(module, body):
    path = 'sources/' + module.replace('.', '/') + '.lean.txt'
    files[path] = body
    modules.append(module)

with zipfile.ZipFile(ARCHIVE) as archive:
    original = archive.read(MEMBER)
assert digest(original) == EXPECTED
original_text = original.decode('utf-8')
array_body = original_text.split('def entries : Array SparseEntry := #[', 1)[1].split('\n]', 1)[0]
pairs = [(int(a), int(b)) for a, b in re.findall(r'⟨(\d+),(\d+)⟩', array_body)]
assert not re.sub(r'[\s,]', '', re.sub(r'⟨\d+,\d+⟩', '', array_body))
assert len(pairs) == 2123
files['prior/Phase128.original.lean.txt'] = original_text

data_lines = [f'import {BASE}.ReadNormalForm\n\nnamespace {DATA}\n', f'open {NS}.ReadNormalForm\n', OPTIONS,
              '\n/- Exact original phase128 code/rank order. Representation only; no numerical check is assumed. -/\n']
leaves = []
nodes = []
group_records = []
for start in range(0, len(pairs), 32):
    part = pairs[start:start + 32]
    name = f'leaf_{len(leaves):03d}'
    leaves.append((name, len(part)))
    data_lines.append(f'\ndef {name} : ReadTree SparseEntry {len(part)} :=\n  .leaf #[\n')
    data_lines.append(',\n'.join(f'  ⟨{a},{b}⟩' for a, b in part))
    data_lines.append('\n]\n')

def join_tree(items, selected_nodes):
    if len(items) == 1:
        return items[0]
    middle = len(items) // 2
    left = join_tree(items[:middle], selected_nodes)
    right = join_tree(items[middle:], selected_nodes)
    name = f'node_{len(nodes):03d}'
    size = left[1] + right[1]
    row = {'name': name, 'size': size, 'left': left[0], 'right': right[0]}
    nodes.append(row)
    selected_nodes.append(row)
    data_lines.append(f'\ndef {name} : ReadTree SparseEntry {size} :=\n  ReadTree.join (m:={left[1]}) (n:={right[1]}) {left[0]} {right[0]}\n')
    return name, size

chunks = []
for start in range(0, len(leaves), 8):
    selected = leaves[start:start + 8]
    selected_nodes = []
    root = join_tree(selected, selected_nodes)
    chunk = f'chunk_{len(chunks):03d}'
    data_lines.append(f'\ndef {chunk} : ReadTree SparseEntry {root[1]} := {root[0]}\n')
    chunks.append((chunk, root[1]))
    group_records.append({'chunk': chunk, 'entries': root[1], 'leaves': selected, 'nodes': selected_nodes, 'root': root[0]})
global_nodes = []
root = join_tree(chunks, global_nodes)
data_lines.append(f'\ndef sourceTree : ReadTree SparseEntry {len(pairs)} := {root[0]}\n\nend {DATA}\n')
data_text = ''.join(data_lines)
assert [(int(a), int(b)) for a, b in re.findall(r'⟨(\d+),(\d+)⟩', data_text)] == pairs
emit(BASE + '.Row128.ReadData', data_text)

phase = f'''import {BASE}.Row128.ReadData

namespace {NS}.Phase128
{OPTIONS}
/- Exact original2123 ordered pairs, shared with proof reads through sourceTree.
Original source SHA256 {EXPECTED} is preserved separately. -/
def entries : Array SparseEntry :=
  ({DATA}.sourceTree.toList).toArray

end {NS}.Phase128
'''
emit(BASE + '.Phase128', phase)

context = f'''import {BASE}.Phase128
import {BASE}.ReadBindings
import P196.PeriodicCapReturn.Full684QuadCertificate.SparseCoverage

namespace {CTX}
open PeriodicCapReturn.Full684QuadCertificate
open {NS}
open {NS}.ReadNormalForm
{OPTIONS}
def localRows : Nat → Array SparseEntry
  | 128 => {NS}.Phase128.entries
  | 129 => {NS}.Phase129.entries
  | _ => #[]

def localCertificate : Certificate :=
  sparseCertificate localRows {NS}.periodEntries

theorem source_binding :
    {DATA}.sourceTree.toList={NS}.Phase128.entries.toList := by
  have harray : {NS}.Phase128.entries = {DATA}.sourceTree.toList.toArray := rfl
  exact (List.toList_toArray (as:={DATA}.sourceTree.toList)).symm.trans
    (congrArg Array.toList harray).symm

theorem source_size : {NS}.Phase128.entries.size={len(pairs)} := by
  have harray : {NS}.Phase128.entries = {DATA}.sourceTree.toList.toArray := rfl
  calc
    {NS}.Phase128.entries.size = {DATA}.sourceTree.toList.toArray.size := congrArg Array.size harray
    _ = {DATA}.sourceTree.toList.length := List.size_toArray
    _ = {len(pairs)} := ReadTree.length_toList {DATA}.sourceTree

theorem source_get (i : Nat) :
    {DATA}.sourceTree.get? i={NS}.Phase128.entries[i]? :=
  ReadTree.get_eq_array {DATA}.sourceTree {NS}.Phase128.entries source_binding i

def sourceLabel128 (key : Nat) : Option Label :=
  findLabelRead {DATA}.sourceTree.get? key 32 0 {len(pairs)}

theorem sourceLabel128_eq (key : Nat) :
    sourceLabel128 key=findLabel {NS}.Phase128.entries key 32 0 {NS}.Phase128.entries.size := by
  rw [source_size]
  exact findLabelRead_eq {NS}.Phase128.entries {DATA}.sourceTree.get? source_get key 32 0 {len(pairs)}

def entryCheck (e : SparseEntry) : Bool :=
  nodeAtB localCertificate 2 128 (SparseCoverage.unpackedCode e.code)

theorem source_label (A : List Nat) :
    localCertificate.label 128 A =
      (if A.length=4 then sourceLabel128 (packedCode A) else none) := by
  simp only [localCertificate,sparseCertificate,localRows,sourceLabel128_eq]

theorem target_label (A : List Nat) :
    localCertificate.label 129 A =
      (if A.length=4 then ReadBindings.sourceLabel (packedCode A) else none) := by
  simp only [localCertificate,sparseCertificate,localRows,ReadBindings.sourceLabel_eq]

theorem period_value (r : Nat) :
    localCertificate.period r=ReadBindings.periodValue r := by
  simp only [localCertificate,sparseCertificate,ReadBindings.periodValue_eq]

theorem next_phase : (128+1)%228=129 := rfl

end {CTX}
'''
emit(BASE + '.SparseChecks.Phase128.Context', context)

def node_proof(row, left_proof, right_proof):
    return f'''\nprivate theorem checked_{row['name']} :
    {row['name']}.toList.all entryCheck=true := by
  change ({row['left']}.toList ++ {row['right']}.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨{left_proof},{right_proof}⟩
'''

for index, group in enumerate(group_records):
    suffix = f'Chunk{index:03d}'
    namespace = CTX + '.' + suffix
    body = [f'import {BASE}.SparseChecks.Phase128.Context\n\nnamespace {namespace}\n',
            'open PeriodicCapReturn.Full684QuadCertificate\n', f'open {CTX}\nopen {DATA}\n', OPTIONS]
    proof_of = {}
    for name, size in group['leaves']:
        body.append(f'''\nprivate theorem checked_{name} :
    {name}.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide
''')
        proof_of[name] = 'checked_' + name
    for row in group['nodes']:
        body.append(node_proof(row, proof_of[row['left']], proof_of[row['right']]))
        proof_of[row['name']] = 'checked_' + row['name']
    body.append(f"\ntheorem checked : {group['chunk']}.toList.all entryCheck=true :=\n  {proof_of[group['root']]}\n\n#print axioms checked\nend {namespace}\n")
    emit(BASE + '.SparseChecks.Phase128.' + suffix, ''.join(body))
    endpoints.append(namespace + '.checked')
    audit = f'''import {BASE}.SparseChecks.Phase128.{suffix}
set_option autoImplicit false
open PeriodicCapReturn.Full684QuadCertificate
example : {DATA}.{group['chunk']}.toList.all
    (fun e => nodeAtB {CTX}.localCertificate 2 128
      (SparseCoverage.unpackedCode e.code))=true := {namespace}.checked
#print axioms {namespace}.checked
'''
    files['audits/' + suffix + '.lean.txt'] = audit

body = [f'import {BASE}.SparseChecks.Phase128.Chunk{i:03d}\n' for i in range(len(chunks))]
body += [f'\nnamespace {CTX}\nopen PeriodicCapReturn.Full684QuadCertificate\nopen {NS}\nopen {DATA}\n', OPTIONS]
proof_of = {name: f'Chunk{i:03d}.checked' for i, (name, _) in enumerate(chunks)}
for row in global_nodes:
    body.append(node_proof(row, proof_of[row['left']], proof_of[row['right']]))
    proof_of[row['name']] = 'checked_' + row['name']
body.append(f'''\nprivate theorem sparse_row128_checked :
    SparseCoverage.sparseRowB localRows {NS}.periodEntries 2 128=true := by
  change {NS}.Phase128.entries.all entryCheck=true
  rw [← Array.all_toList]
  rw [← source_binding]
  exact {proof_of[root[0]]}

theorem checked : rowB localCertificate 2 128=true := by
  exact SparseCoverage.rowB_of_sparseRowB localRows
    {NS}.periodEntries 2 128 sparse_row128_checked

#print axioms checked
end {CTX}
''')
emit(BASE + '.SparseChecks.Phase128', ''.join(body))
endpoints.append(CTX + '.checked')
files['audits/Phase128.lean.txt'] = f'''import {BASE}.SparseChecks.Phase128
set_option autoImplicit false
example : PeriodicCapReturn.Full684QuadCertificate.rowB
    {CTX}.localCertificate 2 128=true := {CTX}.checked
#print axioms {CTX}.checked
'''
assert len(modules) == 13 and len(endpoints) == 10
files['SOURCE_STATUS.json'] = json.dumps({
    'schema': 1, 'status': 'SOURCE_ONLY_UNCOMPILED', 'P196_resolved': False,
    'row': 128, 'cut': 2, 'new_modules': modules, 'selected_endpoints': endpoints,
    'source_entries': len(pairs), 'complete_target_entries': 1473,
    'read_leaf_entries': 32, 'maximum_entries_per_proof_module': 256,
    'proof_modules': len(chunks), 'read_leaves': len(leaves),
    'chunk_sizes': [size for _, size in chunks],
    'original_phase_source': {'member': MEMBER, 'bytes': len(original), 'sha256': EXPECTED},
    'original_library': {'library_file_id': 'libfile_2877a108bfd8819183b1da472dad9cef',
        'sha256': '38e33ebad9767113859d0610a0c543baa3c4f704385b53bac3b557bb9115c58a'},
    'source_order_and_all_pairs_exact': True, 'target_and_period_tables_reused_without_edits': True,
    'old_Pilot129_reexecution': False, 'new_physical_query': False, 'new_SCC_traversal': False,
    'new_original_data_emission': False, 'Lean_processes': 0,
    'measured_original_pilot': {'run': 51726897000, 'job': 159906552089,
        'observed_compile_seconds': 867.232131796, 'observed_peak_rss_bytes': 4558970880,
        'source_entries': 1473, 'per_leaf_or_new_chunk_performance_claimed': False},
    'resource_limits_changed': False, 'predicate_changed': False, 'witnesses_per_node': 38,
    'lookup_fuel': 32, 'global_certificate_or_full_root_claimed': False,
    'existing_complete_assembly_reused': '7a7cd7133d3794adaf084a3355373e0a2b8eb2ba',
}, indent=2) + '\n'
files['README.md'] = '''# Complete row128 proof source

This packet checks all2123 original source entries with the original38 successor witnesses. It retains both complete adjacent rows128/129 and the original period lookup. The existing sparse-coverage theorem concludes the original full rowB predicate; no root or full228-phase certificate is claimed.

The original accepted row129 proof took867.232131796 observed compile seconds with4,558,970,880 bytes peak RSS. This next source uses nine proof modules with at most256 source entries each, preserving the existing32-entry read leaves. This is a conservative preparation choice; new timing or memory success remains unmeasured. The per-file20-minute/8GiB limits are unchanged.

Only the new phase128 data representation is factored. Its complete ordered2123 literal pairs match the original archived source exactly. Phase129, all accepted ReadNormalForm/ReadBindings/ReadData declarations and the period table are reused as genuine imports. No graph query, SCC pass, original data emission, old proof compilation or numerical checker was run by the generator.

The final public endpoint keeps the original pending pipeline name and statement. Existing rowB_congr_at and the complete assembly remain the canonical transport; this packet adds no duplicate generic theorem. All13 modules and10 endpoints remain source-only until the unchanged official verification policy accepts them.
'''
files['source_manifest.json'] = json.dumps({'schema': 1, 'status': 'SOURCE_ONLY_UNCOMPILED',
    'files': {p: {'bytes': len(s.encode()), 'sha256': digest(s.encode())} for p, s in sorted(files.items())}}, indent=2) + '\n'
out = HERE / 'packet'
for name, body in files.items():
    path = out / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body, encoding='utf-8')
print(json.dumps({'packet': str(out), 'files': len(files), 'modules': len(modules),
    'endpoints': len(endpoints), 'source_entries': len(pairs),
    'chunk_sizes': [size for _, size in chunks],
    'manifest_sha256': digest(files['source_manifest.json'].encode()),
    'Lean_processes': 0, 'physical_queries': 0}))
