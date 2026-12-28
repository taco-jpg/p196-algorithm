#!/usr/bin/env python3
"""Prepare fixed source derivatives and their reversible comparison; never import them."""
from pathlib import Path
import ast
import difflib
import hashlib
import json

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OUT = ROOT / 'tooling/native11_depth4_literal_control_v1'
REPO = ROOT / 'repo'
EMITTED = ROOT / 'tooling/native10_depth4_literal_split_v1/emitted'
EVIDENCE_PREFIX = 'research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/'
GATE_PATH = 'research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v1.py'
INTAKE_PATH = 'research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v1.py'
OLD_INTAKE_PATH = 'research/ci/e8_prefix_certificate_recovery/intake_native_targets.py'
GATE_SHA = 'b9fc2db1abbc97cfcd95569bd1981a8cb8ca8692d625b43df3d1703b0fedcbc5'
INTAKE_SHA = 'b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d'
UTILITY_SHA = '3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
NATIVE_SCHEMA = 'e8-native-depth4-partitioned-literal-gate-v1'
NEW_STATUS = 'EXACT_PARTITIONED_DEPTH4_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION'


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def read_exact(path, expected):
    raw = path.read_bytes()
    assert digest(raw) == expected, (str(path), digest(raw), expected)
    return raw


def write_once(relative, raw):
    path = OUT / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw)
    assert path.read_bytes() == raw
    return {'path': relative, 'sha256': digest(raw), 'bytes': len(raw)}


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def functions(raw):
    source = raw.decode()
    lines = source.splitlines(keepends=True)
    return {node.name: ''.join(lines[node.lineno - 1:node.end_lineno]).encode()
            for node in ast.parse(source).body
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))}


def change(source, records, label, before, after):
    assert source.count(before) == 1, (label, source.count(before))
    records.append({'label': label, 'before': before, 'after': after})
    return source.replace(before, after, 1)


def inverse(source, records):
    for record in reversed(records):
        assert source.count(record['after']) == 1, record['label']
        source = source.replace(record['after'], record['before'], 1)
    return source


def main():
    if not __debug__:
        raise RuntimeError('Python optimization is not permitted')
    assert not (OUT / 'SOURCE_PACKET.json').exists()
    gate_old = read_exact(REPO / 'research/ci/e8_prefix_certificate_recovery/gate_native.py', GATE_SHA)
    intake_old = read_exact(REPO / OLD_INTAKE_PATH, INTAKE_SHA)
    files = [
        write_once('history/gate_native.b9fc.py', gate_old),
        write_once('history/intake_native_targets.b00ded.py', intake_old),
    ]
    fixed = [
        ('candidate_modules.json', EMITTED / 'candidate_modules.json', '642051117a35152b37b6eb1cb36602ebc1fa4302c5093b42f6537031c1426885'),
        ('transformation_receipt.json', EMITTED / 'transformation_receipt.json', 'c6bd1ddd664d19f5682d7fe939b169d1cfef324549005a988b6c30a58777c82c'),
        ('subtree_bindings.json', EMITTED / 'subtree_bindings.json', '42c039ba8bcfdd5d50a20f454a1bb3f4b9e3c3debe28ebe2a02f52134b4fe7f6'),
        ('PARTITION_SPECIFICATION.json', ROOT / 'tooling/native10_depth4_literal_split_v1/PARTITION_SPECIFICATION.json', '111c1e3a81531affa6e9f0ce6148ccc9fff8bd0520b2b4aecc83b714105db40f'),
        ('split_depth4_literal.py', ROOT / 'tooling/native10_depth4_literal_split_v1/source/split_depth4_literal.py', '01aecd4b642db8a4cbd26650f8efb4aaf6468f59f57f0da49a193cad01e5c952'),
        ('transformer_source_review.json', ROOT / 'tooling/native10_depth4_literal_split_review_v1/source_review.frontier_audit.json', '2cf843c178aebe122ab4ba7dd3d731ebbff107fa027eb80a9d75bd806befc3a6'),
        ('actual_output_review.json', ROOT / 'tooling/native10_depth4_emitted_literal_review_v1/actual_output_review.frontier_audit.json', 'd2e10787d363d12678f8534ed3319e52f8b081640b4b9877bfebd2983eb59831'),
        ('ACTUAL_SOURCE_HANDOFF.json', ROOT / 'tooling/native10_depth4_literal_partition_invocation_v2/ACTUAL_SOURCE_HANDOFF.json', 'fd703f2ba51fa5c1805a7f5ac1343956c7e19bd6907134ed1191bf3db75f6f53'),
    ]
    profile = {
        'schema': 'e8-fixed-depth4-partitioned-literal-profile-v1',
        'original_source_sha256': 'f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a',
        'literal_module_count': 23,
        'mathematical_endpoint_count': 0,
        'files': {},
    }
    for name, path, expected in fixed:
        raw = read_exact(path, expected)
        files.append(write_once('evidence/' + name, raw))
        profile['files'][name] = {'path': EVIDENCE_PREFIX + name,
                                  'sha256': expected, 'bytes': len(raw)}
    candidates = json.loads((EMITTED / 'candidate_modules.json').read_bytes())
    assert len(candidates['modules']) == len(candidates['literal_module_order']) == 23
    assert candidates['literal_module_order'][-1] == 'P196.NeutralNineCap.RankDataRecovered.Depth4'
    assert set(candidates['literal_module_order']) == set(candidates['modules'])
    assert all(item['endpoints'] == [] and item['definition_only'] is True and
               item['new_mathematical_credit'] is False for item in candidates['modules'].values())
    files.append(write_once('FIXED_LITERAL_PROFILE.json', encoded(profile)))

    shared = '''
# This fixed profile records a new source representation, not new producer output.
DEPTH4_PARTITION_PROFILE = PROFILE_LITERAL
DEPTH4_CHUNK_PREFIX = "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks."

def partition_profile(plan, root):
    assert plan["literal_partition_profile"] == DEPTH4_PARTITION_PROFILE
    evidence = plan["evidence"]
    listed = {item["path"]: item for item in evidence}
    assert len(listed) == len(evidence), "Duplicate evidence path"
    for expected in DEPTH4_PARTITION_PROFILE["files"].values():
        assert listed[expected["path"]] == expected
        path = Path(root) / expected["path"]
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == expected["bytes"] and sha(path) == expected["sha256"]
    descriptor = DEPTH4_PARTITION_PROFILE["files"]["candidate_modules.json"]
    profile = json.loads((Path(root) / descriptor["path"]).read_bytes())
    assert profile["schema"] == "e8-depth4-partitioned-literal-candidates-v1"
    assert profile["status"] == "NOT_A_PROOF_PLAN_NOT_ALLOWLISTED_KERNEL_NOT_RUN"
    order = profile["literal_module_order"]
    assert len(order) == len(set(order)) == len(profile["modules"]) == 23
    assert set(order) == set(profile["modules"])
    assert profile["literal_module_count"] == 23 and profile["mathematical_endpoint_count"] == 0
    scheduled = [name for name in plan["target_order"] if name in profile["modules"]]
    assert scheduled == [name for name in order if name in set(scheduled)]
    return profile

def partition_literal(item, source, profile):
    name = item["module"]
    if name.startswith(DEPTH4_CHUNK_PREFIX):
        assert name in profile["modules"], "Unknown partition chunk"
    if name not in profile["modules"]:
        return False
    expected = profile["modules"][name]
    assert item["path"] == "lean/" + name.replace(".", "/") + ".lean"
    assert "literal_evidence" not in item, "Partitioned bytes are not original producer bytes"
    for key in ("sha256", "bytes", "imports", "classification", "definition_only", "endpoints",
                "new_mathematical_credit", "role", "original_literal_evidence", "literal_partition_evidence"):
        assert item[key] == expected[key], (name, key)
    assert item["classification"] == LITERAL
    assert item["definition_only"] is True and item["new_mathematical_credit"] is False
    assert item["endpoints"] == []
    assert type(item["bytes"]) is int and Path(source).stat().st_size == item["bytes"]
    assert sha(source) == item["sha256"]
    text = Path(source).read_text()
    assert re.findall(r"^\\s*import\\s+([A-Za-z0-9_.]+)\\s*$", text, re.M) == item["imports"]
    assert not re.search(r"\\b(sorry|admit|axiom|native_decide|implemented_by)\\b", text)
    assert not re.search(r"^\\s*#print\\s+axioms\\b", text, re.M)
    return True

'''.replace('PROFILE_LITERAL', repr(profile))
    files.append(write_once('SHARED_LITERAL_VALIDATION.py.source', shared.encode()))

    gate_records = []
    gate = gate_old.decode()
    gate = change(gate, gate_records, 'description',
        '"""Native proof-only continuation with explicit local context; hosted6501 remains unchanged."""',
        '"""Fixed Depth4 literal partition profile; original native/hosted controllers stay unchanged."""')
    gate = change(gate, gate_records, 'paired_native_schema',
        'NATIVE_SCHEMA = "e8-native-prefix-certificate-gate-v1"', 'NATIVE_SCHEMA = ' + repr(NATIVE_SCHEMA))
    gate = change(gate, gate_records, 'fixed_literal_validation', '\ndef main():\n', shared + '\ndef main():\n')
    gate = change(gate, gate_records, 'load_frozen_partition_profile',
        '        ready, bindings = set(modules), {}\n',
        '        partition = partition_profile(plan, repo)\n        ready, bindings = set(modules), {}\n')
    gate = change(gate, gate_records, 'exact_partitioned_literal_branch',
        '            if item["classification"] == LITERAL:\n',
        '            if partition_literal(item, source, partition):\n                pass\n            elif item["classification"] == LITERAL:\n')
    assert inverse(gate, gate_records).encode() == gate_old
    gate_raw = gate.encode()
    gate_new_sha = digest(gate_raw)
    files.append(write_once('source/gate_native_depth4_partition_v1.py', gate_raw))
    files.append(write_once('GATE_EXACT_REPLACEMENTS.json', encoded(gate_records)))
    files.append(write_once('gate_native.b9fc_to_partition.diff', ''.join(difflib.unified_diff(
        gate_old.decode().splitlines(True), gate.splitlines(True), fromfile='gate_native.b9fc.py',
        tofile='gate_native_depth4_partition_v1.py')).encode()))

    intake_records = []
    intake = intake_old.decode()
    intake = change(intake, intake_records, 'description',
        '"""Exact hosted/native passed-target intake with real native Git provenance; no proof or query."""',
        '"""Exact native results for the fixed Depth4 partition controller; original b00 ancestry is delegated."""')
    intake = change(intake, intake_records, 'paired_gate_pin',
        'NATIVE_GATE_SHA = "' + GATE_SHA + '"', 'NATIVE_GATE_SHA = ' + repr(gate_new_sha))
    intake = change(intake, intake_records, 'paired_native_schema',
        'NATIVE_SCHEMA = "e8-native-prefix-certificate-gate-v1"', 'NATIVE_SCHEMA = ' + repr(NATIVE_SCHEMA))
    intake = change(intake, intake_records, 'distinct_receipt_status_and_original_parent_pin',
        'INTAKE_STATUS = "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"',
        'INTAKE_STATUS = ' + repr(NEW_STATUS) + '\n' +
        'ORIGINAL_NATIVE_INTAKE_SHA = ' + repr(INTAKE_SHA) + '\n' +
        'ORIGINAL_NATIVE_INTAKE_PATH = ' + repr(OLD_INTAKE_PATH))
    intake = change(intake, intake_records, 'fixed_literal_validation',
        '\ndef batch_mode(artifact):\n', shared + '\ndef batch_mode(artifact):\n')
    intake = change(intake, intake_records, 'only_the_paired_native_batch',
        '    mode = batch_mode(artifact)\n    assert master["status"]',
        '    mode = batch_mode(artifact)\n    assert mode == "native", "Original hosted batches use their original intake helper"\n    assert master["status"]')
    intake = change(intake, intake_records, 'delegate_original_b00_parent_before_self',
        '    assert helper_sha == old_plan["intake_sha256"]\n    if helper_sha == AFTER144_INTAKE_SHA:',
        '    assert helper_sha == old_plan["intake_sha256"]\n' +
        '    if helper_sha == ORIGINAL_NATIVE_INTAKE_SHA:\n' +
        '        assert old_plan["intake_path"] == ORIGINAL_NATIVE_INTAKE_PATH\n' +
        '        spec = importlib.util.spec_from_file_location("exact_original_b00_ancestor", helper_path)\n' +
        '        helper = importlib.util.module_from_spec(spec)\n' +
        '        spec.loader.exec_module(helper)\n' +
        '        result = helper.recovered(directory, old_plan, util, depth + 1)\n' +
        '        assert result["receipt"]["status"] == "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"\n' +
        '        return result\n' +
        '    if helper_sha == AFTER144_INTAKE_SHA:')
    intake = change(intake, intake_records, 'source_class_profile_argument',
        'def source_class(item, source):\n', 'def source_class(item, source, partition):\n')
    intake = change(intake, intake_records, 'exact_partitioned_literal_branch',
        '    if kind == LITERAL:\n',
        '    if partition_literal(item, source, partition):\n        pass\n    elif kind == LITERAL:\n')
    intake = change(intake, intake_records, 'load_original_frozen_profile_evidence',
        '    input_plan, native_source = batch_context(directory, evidence, manifest, old_plan, master, plan, artifact)\n',
        '    input_plan, native_source = batch_context(directory, evidence, manifest, old_plan, master, plan, artifact)\n' +
        '    partition = partition_profile(old_plan, evidence / "inputs")\n')
    intake = change(intake, intake_records, 'transport_profile_to_each_source_class_check',
        '        source_class(item, source)\n', '        source_class(item, source, partition)\n')
    assert inverse(intake, intake_records).encode() == intake_old
    intake_raw = intake.encode()
    intake_new_sha = digest(intake_raw)
    files.append(write_once('source/intake_native_depth4_partition_v1.py', intake_raw))
    files.append(write_once('INTAKE_EXACT_REPLACEMENTS.json', encoded(intake_records)))
    files.append(write_once('intake_native.b00_to_partition.diff', ''.join(difflib.unified_diff(
        intake_old.decode().splitlines(True), intake.splitlines(True), fromfile='intake_native_targets.b00ded.py',
        tofile='intake_native_depth4_partition_v1.py')).encode()))

    reference_sources = [
        ('gate_utility.3207.py', REPO / 'research/ci/d13_spatial4_periodfree/gate.py', UTILITY_SHA),
        ('intake127.b148.py', REPO / 'research/ci/e8_prefix_certificate_recovery/intake127.py', 'b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95'),
        ('pack_native_result.4463.py', ROOT / 'transport/native7_publication6a/research/ci/e8_hosted_native6_wrapper_v1/pack_native_result_original.py', '4463617004e88746920cd2e6eb0ebd288611abf4c7158d515d51a958c1381a07'),
        ('hosted_native_d4_cohort_wrapper.394b.py', ROOT / 'tooling/native_d4_cohort_hosted_wrapper_v1/source/hosted_native_d4_cohort_wrapper.py', '394b6768add96b4b6ddd3f6820d2432b18306830b36fadfcc0e2a219ec0126a4'),
        ('intake_delta_content_transport.dd5e.py', ROOT / 'tooling/native10_publication_payload/publication/research/ci/e8_hosted_native10_wrapper_v1/intake_delta_content_transport.py', 'dd5e2dd17d8c143638f5835a2f5cf7b3b495991baa64918123296fd43cac3e03'),
    ]
    for name, path, expected in reference_sources:
        files.append(write_once('references/' + name, read_exact(path, expected)))

    gate_functions = functions(gate_raw)
    intake_functions = functions(intake_raw)
    before_gate_functions = functions(gate_old)
    before_intake_functions = functions(intake_old)
    changed_intake = {'batch_context', 'parent_recovered', 'source_class', 'bind_recursive'}
    unchanged_gate = [name for name, raw in before_gate_functions.items() if raw == gate_functions[name]]
    unchanged_intake = [name for name, raw in before_intake_functions.items() if raw == intake_functions[name]]
    assert set(before_gate_functions) - set(unchanged_gate) == {'main'}
    assert set(before_intake_functions) - set(unchanged_intake) == changed_intake
    assert all(gate_functions[name] == intake_functions[name] for name in ('partition_profile', 'partition_literal'))
    reconciliation = {
        'status': 'AST_AND_EXACT_SOURCE_RECONCILIATION_ONLY_CONTROLS_NOT_IMPORTED_OR_INVOKED',
        'gate': {'before_sha256': GATE_SHA, 'after_sha256': gate_new_sha, 'bytes': len(gate_raw),
                 'replacement_groups': len(gate_records), 'inverse_byte_identical': True,
                 'unchanged_functions': unchanged_gate, 'changed_functions': ['main']},
        'intake': {'before_sha256': INTAKE_SHA, 'after_sha256': intake_new_sha, 'bytes': len(intake_raw),
                   'replacement_groups': len(intake_records), 'inverse_byte_identical': True,
                   'unchanged_functions': unchanged_intake, 'changed_functions': sorted(changed_intake)},
        'shared_new_functions_byte_identical': ['partition_profile', 'partition_literal'],
        'utility_3207_and_legacy_b148_unchanged': True,
        'target_count_calculation_and_definition_only_provenance_unchanged': True,
        'no_helper_import_or_invocation': True, 'no_compiler_checker_query_intake_or_gate': True,
    }
    files.append(write_once('SOURCE_RECONCILIATION.json', encoded(reconciliation)))
    pairing = {
        'schema': 'e8-depth4-literal-control-pairing-v1',
        'status': 'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_DOWNSTREAM_INTEGRATION',
        'runner': {'path': GATE_PATH, 'sha256': gate_new_sha, 'bytes': len(gate_raw), 'master_schema': NATIVE_SCHEMA},
        'result_intake': {'path': INTAKE_PATH, 'sha256': intake_new_sha, 'bytes': len(intake_raw), 'receipt_status': NEW_STATUS},
        'first_gate_original_input_intake': {'path': OLD_INTAKE_PATH, 'sha256': INTAKE_SHA,
            'actual_receipt_required': True, 'proposed_count_not_an_accepted_input': 615},
        'later_same_controller_parent_dispatch': ['exact_original_b00', 'exact_self', 'unchanged_002cb_and_b42_anchors'],
        'fixed_literal_profile': profile,
        'all_23_sources_uncompiled': True,
        'mathematical_endpoint_credit_for_23_literals': 0,
        'conditional_fresh_scope_counts': [{'modules': 25, 'literal_modules': 23, 'new_proof_modules': 2, 'endpoints': 7},
                                           {'modules': 31, 'literal_modules': 23, 'new_proof_modules': 8, 'endpoints': 14}],
        'optional_six_d3_summaries_require_actual_sources_and_review': True,
        'unchanged_dependent_source_hashes': {r['module']: r['sha256'] for r in candidates['unchanged_dependencies']},
        'no_real_plan_or_future_master_or_acceptance_created': True,
    }
    files.append(write_once('CONTROL_PAIRING.json', encoded(pairing)))
    contract = {
        'schema': 'e8-depth4-literal-control-revision-contract-v1',
        'status': 'SOURCE_ONLY_CONTROLS_NOT_INVOKED',
        'scope': 'Admit only the 23 exact reviewed constructor-partition source identities under a distinct paired native controller and result intake.',
        'runner_path': GATE_PATH, 'runner_sha256': gate_new_sha,
        'result_intake_path': INTAKE_PATH, 'result_intake_sha256': intake_new_sha,
        'preserved_original_controls': {'gate': GATE_SHA, 'intake': INTAKE_SHA, 'utility': UTILITY_SHA},
        'classification': {'unchanged_literal_enum': 'EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL',
                           'definition_only': True, 'endpoints': [], 'new_mathematical_credit': False,
                           'no_tautological_endpoint_added': True},
        'profile_admission': [
            'Each fixed evidence descriptor must occur exactly in the original proof-plan evidence list; bytes and SHA256 are checked.',
            'The candidate manifest is fixed at 64205111, not selected by a runtime-supplied digest.',
            'Every partition source must match its exact module, canonical lean path, SHA256, byte count, imports, role and both original/partition provenance dictionaries.',
            'The original producer evidence remains tied to f298; literal_evidence is forbidden on a partition source to prevent false relabelling.',
            'Only the exact selected subsequence of the 23 fixed literal modules may be scheduled. Existing DAG and same-source no-retry checks remain mandatory.',
            'The old f298 facade-name source is rejected by this new profile and preserved only in original failed-history evidence.',
            'Only the new native controller/schema is accepted by the new result intake. Original hosted and native ancestors are validated by their exact original helpers.',
        ],
        'unchanged_validation': [
            'Original source/bundle/commit/tree verification and copied original input tuple.',
            'Exact completed prefix, failed or blocked source preservation, same-object equality and all original per-stage receipts/logs.',
            'Unchanged b148 verify_target and 3207 strict compilation, official replay and import-only audit for empty endpoints.',
            'Runtime/compiler/checker pins, 1 CPU, one Lean thread, 8 GiB, 1200 CPU seconds and 1210 wall seconds per stage.',
            'Original MAX_CHAIN_DEPTH 64 and explicit depth increment when delegating b00; this is a serial continuation, not a fan-in forest.',
            'Existing derived literal-order/count calculations and provenance.definition_only = classification == LITERAL.',
        ],
        'input_vs_result_intake': 'The first new gate consumes an actual original-b00 completed parent. Its proof-plan intake identity must still equal that original input plan. The new result-intake hash is not substituted into that old plan or receipt.',
        'evidence_custody': 'Original v1 output-path failure, diagnosed v2 source-only success, unmodified generated receipts and independent written-source inverse are retained. No accepted source was transformed.',
        'kernel_status': 'All 23 new literal sources remain uncompiled and unreplayed. Static inverse is not kernel acceptance and resource improvement is not demonstrated.',
        'future_execution_requires': ['Independent source review of this pair', 'Actual original accepted-prefix parent receipt/map/plan',
                                      'Separately reviewed source stager/packer/hosted wrapper and bound frozen plan',
                                      'Root-owned single execution with no accepted-source reruns'],
        'not_performed': ['candidate imports', 'gate', 'result intake', 'packer', 'runtime invocation', 'compiler', 'checker',
                          'predicate evaluation', 'graph query', 'source repo mutation', 'workflow/ref activation'],
    }
    files.append(write_once('CONTRACT.json', encoded(contract)))
    files.append(write_once('PREPARATION_OBSERVATION.json', encoded({
        'status': 'SOURCE_PREPARATION_AND_AST_RECONCILIATION_COMPLETE',
        'control_imports': 0, 'control_invocations': 0, 'compiler_calls': 0, 'checker_calls': 0,
        'intake_calls': 0, 'query_calls': 0, 'real_plan_created': False,
        'original_gate_and_intake_unchanged': (read_exact(REPO / 'research/ci/e8_prefix_certificate_recovery/gate_native.py', GATE_SHA) == gate_old and
                                               read_exact(REPO / OLD_INTAKE_PATH, INTAKE_SHA) == intake_old),
    })))
    files.append({'path': 'prepare_source_packet.py', 'sha256': digest(Path(__file__).read_bytes()),
                  'bytes': Path(__file__).stat().st_size})
    packet = {'schema': 'e8-depth4-literal-control-source-packet-v1',
              'status': 'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW', 'files': sorted(files, key=lambda item: item['path']),
              'control_pairing': pairing, 'new_accepted_modules': 0}
    packet_binding = write_once('SOURCE_PACKET.json', encoded(packet))
    print(json.dumps({'status': reconciliation['status'], 'gate_sha256': gate_new_sha,
                      'gate_bytes': len(gate_raw), 'intake_sha256': intake_new_sha,
                      'intake_bytes': len(intake_raw), 'packet': packet_binding,
                      'packet_members': len(files)}, sort_keys=True))


if __name__ == '__main__':
    main()
