from pathlib import Path
import hashlib
import json
import shutil

ROOT = Path(__file__).resolve().parent
PACKET = ROOT / 'packet'
OLD = Path('/workspace/scratch/uniform-lower-first-exit-carry-ports-0001')
ADAPT = Path('/workspace/scratch/uniform-existing-neutral-run-import-adaptation-0001')

def pin(text):
    b = text.encode()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'mode': '100644'}

reference = {
    'PARENT_SOURCE.lean': ADAPT / 'packet/proposed_consumer/LowerFirstExitCarryPorts.lean',
    'PARENT_LITERAL_AUDIT.lean': ADAPT / 'packet/proposed_consumer/LowerFirstExitCarryPortsAudit.lean',
    'PARENT_SOURCE_CONSTRUCTION.json': OLD / 'packet/SOURCE_CONSTRUCTION.json',
    'PARENT_SOURCE_HANDOFF.json': OLD / 'readback/FINAL_HANDOFF.json',
    'PARENT_ADAPTATION_HANDOFF.json': ADAPT / 'readback/FINAL_HANDOFF.json',
    'PARENT_ADAPTATION_READBACK.json': ADAPT / 'readback/SOURCE_READBACK.json',
    'ExistingNeutralBandRunSupplier.lean': ADAPT / 'packet/ExistingNeutralBandRunSupplier.lean',
    'ExistingNeutralBandRunSupplierAudit.lean': ADAPT / 'packet/ExistingNeutralBandRunSupplierAudit.lean',
    'FOUNDATION_COMPATIBILITY.json': ADAPT / 'packet/FOUNDATION_COMPATIBILITY.json',
    'EXACT_DECLARATION_EXTRACTION.json': ADAPT / 'packet/EXACT_DECLARATION_EXTRACTION.json',
    'CONSUMER_IMPORT_DELTA.json': ADAPT / 'packet/CONSUMER_IMPORT_DELTA.json',
    'Profiles.lean': OLD / 'packet/reference/Profiles.lean',
    'Basic.lean': OLD / 'packet/reference/Basic.lean',
}
for name, path in reference.items():
    out = PACKET / 'reference' / name
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(path.read_bytes())
for name in ['GENERIC_PROOFS.lean.txt', 'ASSEMBLE_SOURCE.py', 'PREPARE_PACKET.py', 'CHECK_SOURCE_PACKET.py']:
    shutil.copyfile(ROOT / name, PACKET / name)

bindings = {name: {'local_source': str(path), **pin(path.read_text())} for name, path in reference.items()}
scope = {
    'schema': 1, 'status': 'SOURCE_ONLY_UNCOMPILED',
    'ownership': 'Continuation of the existing Root468 lower-carry-ports source assignment; no independent live-lease assertion.',
    'actual_arguments': 51, 'same_a_p_V_W_and_selected_j_base_run': True,
    'whole_parent_source_and_literal_conclusion_retained': True,
    'eight_existing_returned_guards_retained': True, 'additional_public_premises': [],
    'base_zero_result_retained_verbatim': True,
    'new_source_scope': 'Long-exit carry classification and finite location of bases0/1/2/3/5 on the SAME first-exit witness.',
    'accepted_upstream_parent': {'commit': '1b4a9f5dfd38c9c511437d38ab71d23c0db62dad',
        'readback': '0e1e838a79cdeb43728a76c8aba3b6560b7df9d1'},
    'immediate_parent_uncompiled': {'source_commit': '736b1f1146b11e850cb40f11b62a03b7db05dd5d',
        'source_readback': '0f644751fbde34e0a1e2472029e44c9b52a499ee',
        'import_adaptation_commit': 'af6ce8dbc8074e0455e6579456b75ba4029dfbc5',
        'import_adaptation_readback': '67f41d82eca3c8cc84359d85ed5b0e07ba58e03b'},
    'existing_band_theorems_reused_without_new_credit': True,
    'dependency_status': 'The exact13-declaration carrier and adapted first-exit consumer remain uncompiled; this extension cannot be admitted before those suppliers.',
    'native_executions': 0, 'computational_screening_runs': 0, 'original_acquisitions': 0,
    'controller_executions': 0, 'accepted_parent_stage_reruns': 0,
    'new_native_authority': None, 'new_resource_allowance': False, 'new_object': None,
    'original153_separate_closed_ledger': {'ceiling_seconds': '1200',
        'consumed_seconds': '1177.128410577997596', 'residual_seconds': '22.871589422002404',
        'new_charge_seconds': '0', 'audit_timeout_cause': 'UNESTABLISHED'},
    'original17_composition': False, 'global_pool_admission': False, 'branch_closure': False,
    'P196': 'UNDECIDED'}
(PACKET / 'SCOPE_AND_PROVENANCE.json').write_text(json.dumps(scope, indent=2) + '\n')
(PACKET / 'SOURCE_INPUT_BINDINGS.json').write_text(json.dumps({'schema': 1, 'bindings': bindings,
    'qualification': 'Exact source/interface references only; no new operational object manifest.'}, indent=2) + '\n')
(PACKET / 'README.md').write_text('''# Lower long-exit carry ports — source only

This additive actual51 module retains the entire first-exit carry result and the SAME selected `j`, `base`, and preceding lower-mismatch run. Its source proposes that `41 < j` forces low U/T/R carries `100`, reflected U/T/R carries `011`, and T/R/Q equal9 throughout the preceding neutral run.

The four long-exit families are base4 with T/R/Q9/9/9 and reflected-after011; base6 with14/9/9 and111; or the exact parameterized base7/base8 families in the literal type. Consequently bases0/1/2/3/5 must occur by column41. The prior stronger base0 conclusion, including `38 < j`, remains verbatim.

The proof source reuses existing band-carry/run theorems. A low reflected T or R carry would force adjacent actual future Q=18 columns, hence a B=18 column contradicted by the existing Compatible residue restriction. The remaining four families follow from the exact actual row equations.

The carrier adaptation, immediate parent, and this extension are UNCOMPILED. Static source/DATA checks are not Lean acceptance. No native process, original intake, resource allowance, foundational replay, or global branch closure is claimed.
''')
inputs = ['LowerLongExitCarryPorts.lean', 'LowerLongExitCarryPortsAudit.lean',
          'SOURCE_CONSTRUCTION.json', 'SCOPE_AND_PROVENANCE.json', 'SOURCE_INPUT_BINDINGS.json',
          'GENERIC_PROOFS.lean.txt', 'ASSEMBLE_SOURCE.py', 'PREPARE_PACKET.py']
inputs += ['reference/' + name for name in reference]
(PACKET / 'DATA_INPUT_RECIPE.json').write_text(json.dumps({'schema': 1,
    'entry': 'python3 CHECK_SOURCE_PACKET.py', 'ordered_texts': inputs,
    'scope': 'Current source/DATA bindings only; no Lean or historical suites.'}, indent=2) + '\n')
print(json.dumps({'reference_files': len(reference), 'recipe_texts': len(inputs), 'status': scope['status']}))
