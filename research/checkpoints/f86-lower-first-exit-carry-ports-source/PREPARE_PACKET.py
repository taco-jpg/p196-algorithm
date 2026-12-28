from pathlib import Path
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parent
PACKET = ROOT / 'packet'
REPO = Path('/workspace/scratch/b18db2e8ff6b/repo')
REV = '5b869c5143fae1b5e1d7d4c917d76d04512258d9'
NATIVE = Path('/workspace/scratch/root468-lower-nine-finite-exit166-correction01/native')
CHECKED = Path('/workspace/scratch/root468-lower-nine-finite-exit-checked166')

def fp(data):
    if isinstance(data, str): data = data.encode()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(), 'mode': '100644'}

def copy(src, name):
    data = Path(src).read_bytes()
    path = PACKET / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return fp(data)

def save(name, value):
    (PACKET / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

for name in ['ASSEMBLE_SOURCE.py', 'GENERIC_PROOFS.lean.txt', 'PREPARE_PACKET.py']:
    copy(ROOT / name, name)
copy(NATIVE / 'source/LowerNineFiniteMatchedExit.lean', 'reference/PARENT_SOURCE.lean')
copy(NATIVE / 'source/LowerNineFiniteMatchedExitAudit.lean', 'reference/PARENT_LITERAL_AUDIT.lean')
copy(NATIVE / 'LEAN_VERIFICATION.json', 'reference/PARENT_LEAN_VERIFICATION.json')
copy(CHECKED / 'packet/CHECKED_COMPONENT.json', 'reference/PARENT_CHECKED_COMPONENT.json')
copy(CHECKED / 'PUBLICATION_COMPLETE.json', 'reference/PARENT_PUBLICATION.json')
copy(CHECKED / 'READBACK_COMPLETE.json', 'reference/PARENT_READBACK_PUBLICATION.json')
copy(CHECKED / 'readback/SOURCE_READBACK.json', 'reference/PARENT_SOURCE_READBACK.json')
input_bytes = (NATIVE / 'INPUT_BINDINGS.json').read_bytes()
inputs = json.loads(input_bytes)
report = json.loads((NATIVE / 'LEAN_VERIFICATION.json').read_text())
assert fp(input_bytes) == report['input_bindings']
save('reference/PARENT_ACCEPTED_IMPORTS.json', {
    'status': 'EXACT_OBJECT_MAP_EXTRACTION_FROM_WHOLE_HASH_BOUND_INPUT_BODY',
    'whole_input_binding': fp(input_bytes),
    'whole_input_local_path': str(NATIVE / 'INPUT_BINDINGS.json'),
    'extraction': 'objects only; no omitted runtime field is represented as a new current runtime validation',
    'objects': inputs['objects'],
    'parent_generated_object': report['generated_objects']['LowerNineFiniteMatchedExit'],
    'native_stage_reruns': 0,
})
old_modules = {row['module']: row for row in inputs['objects']}
closure = {}
def collect(module):
    if module in closure: return
    path = 'lean/' + module.replace('.', '/') + '.lean'
    data = subprocess.check_output(['git', '-C', str(REPO), 'show', REV + ':' + path])
    local = (REPO / path).read_bytes()
    assert data == local, ('Pinned repository source differs from local file', module)
    text = data.decode()
    imports = [name for line in text.splitlines() if line.startswith('import ') for name in line.split()[1:]]
    dest = 'repository_sources/' + module.replace('.', '/') + '.lean'
    target = PACKET / dest
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    closure[module] = {'repository_commit': REV, 'repository_file': path,
                       'saved_file': dest, 'binding': fp(data), 'imports': imports,
                       'already_in_checked_parent_object_map': module in old_modules,
                       'checked_parent_object': old_modules.get(module)}
    for dep in imports:
        if dep.startswith('P196.'): collect(dep)
collect('P196.PaperBandBudgets.Runs')
profile_dir = Path('/workspace/scratch/root64-six-r92-original-20261225/evidence/r64-middle-eleven-twelve-through-seventeen-native/evidence/imports/P196/Actual196NongrowthAdjacency')
profile_bindings = {}
for name in ['Profiles.lean', 'Basic.lean']:
    profile_bindings[name] = copy(profile_dir / name, 'reference/' + name)
copy('/workspace/scratch/cap-normal-sixteen-upper-nine-matched-return-0001/packet/reference/ActualAncestorPhaseClosure.lean.txt',
     'reference/ActualAncestorPhaseClosure.lean.txt')
copy('/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.lean',
     'reference/NineMatchedAncestorPorts.lean.txt')
for path in sorted((ROOT / 'history/before_future_length_bound').iterdir()):
    copy(path, 'history/before_future_length_bound/' + path.name)
save('SOURCE_INPUT_CLOSURE.json', {
    'schema': 1, 'status': 'SOURCE_ONLY_ADMISSION_REQUIRED_BEFORE_NATIVE',
    'source_imports': ['LowerNineFiniteMatchedExit', 'P196.PaperBandBudgets.Runs'],
    'checked_parent': '1b4a9f5dfd38c9c511437d38ab71d23c0db62dad',
    'checked_parent_readback': '0e1e838a79cdeb43728a76c8aba3b6560b7df9d1',
    'parent_inputs': len(inputs['objects']), 'parent_object': report['generated_objects']['LowerNineFiniteMatchedExit'],
    'repository_source_snapshot': REV,
    'observed_worktree_head': subprocess.check_output(['git', '-C', str(REPO), 'rev-parse', 'HEAD']).decode().strip(),
    'repository_sources': closure,
    'required_modules_not_in_this_parent_input_map': [module for module, row in closure.items() if not row['already_in_checked_parent_object_map']],
    'scope_of_missing_observation': 'Current checked finite-exit input map only; no exhaustive global object-availability claim.',
    'existing_profile_source_custody': {'path': str(profile_dir), 'bindings': profile_bindings,
                                       'status': 'Existing saved accepted dependency source, no new original acquisition'},
    'existing_run_results_reused': ['PaperBandBudgets.band_carry', 'PaperBandBudgets.band_mirror', 'PaperBandBudgets.nine_run_no_overflow'],
    'incoming_carry_source': {'path': 'lean/P196/Foundations/IncomingCarry.lean',
                              'status': 'Inspected earlier for reuse; not imported or re-proved in this candidate.'},
    'native_executions': 0, 'new_object': None, 'runtime_revalidation': False,
})
save('SCOPE_AND_PROVENANCE.json', {
    'schema': 1, 'status': 'SOURCE_ONLY_UNCOMPILED',
    'ownership': 'Root468 existing lower-carry-ports source assignment; live lease not inferred from the historical handoff.',
    'actual_public_arity': 51, 'new_actual_public_premises': [],
    'entire_checked_parent_source_and_literal_conclusion_retained': True,
    'same_parent_j_base_and_run_witness': True,
    'eight_returned_guards_retained': True,
    'base_zero_is_not_assumed_impossible': True,
    'result_summary': [
        'The same finite first exit has low U/T carries 1/0, low U after the exit 0, and reflected U carry 0.',
        'For base zero the same exit lies at j = 39, 40, or 41; the zero branch is not discharged.',
        'At that zero exit Q j is not 9. If Q j is at least 9, it is 10, 11, or 12; the SAME next ancestor is matched base8 with P next8.',
        'The exact corresponding next Q supports are 16/17, 18, and 9.',
    ],
    'proof_dependency_note': 'The nearby bound uses the existing Compatible residue restriction on the actual future B row. Adjacent interior Q=18 values would force B=18, forbidden by that existing public API.',
    'historical_draft': 'The initial three-generic source/audit is preserved before the additive future-length refinement. It was never compiled.',
    'original153_separate_ledger': {'ceiling_seconds': '1200', 'consumed_seconds': '1177.128410577997596', 'residual_seconds': '22.871589422002404',
                                  'status': 'UNCHANGED_CLOSED_HISTORY_NO_NEW_NATIVE_AUTHORITY', 'audit_timeout_cause': 'UNESTABLISHED'},
    'native_executions': 0, 'original_acquisitions': 0, 'controller_executions': 0,
    'accepted_parent_stage_reruns': 0, 'new_runtime_or_resource_allowance': False,
    'original17_composition': False, 'canonical_pool_admission': False, 'P196': 'UNDECIDED',
})
(PACKET / 'README.md').write_text('''# Lower first-exit carry ports

Source-only continuation of the checked finite lower-mismatch exit. The whole actual51 parent conclusion and all eight returned guards are retained. The same first exit and same ancestor witnesses receive the new carry and next-column restrictions; base zero remains a conditional branch.

The four generic proofs reuse the repository's existing band-carry and neutral-run results. Their source dependency cone is pinned exactly, but sixteen modules are outside this parent's checked input map. Supplier admission and genuine review are required before any future native check; this packet starts no process.

The complete literal audit retains the expanded parent statement and expands all new matched/mismatch predicates. No original17 or global P196 result is claimed. Historical High100 audit costs and both timeouts remain unchanged.
''')
print(json.dumps({'repository_source_modules': len(closure), 'outside_parent_input_map': sum(not row['already_in_checked_parent_object_map'] for row in closure.values()),
                  'packet_files': sum(p.is_file() for p in PACKET.rglob('*'))}))
