from pathlib import Path
import hashlib
import json
import re

WORK = Path('/workspace/scratch/28b42a0e9b1e/work')
ROOT = WORK / 'lean/P196/Direct196History100'
OUT = WORK / 'long_run_review'
EXPECTED = {
    'NineRunExact': '18490d0388edcbba8a8c0e5dcdb7794ed2341434cdc747367a785e916bace48c',
    'NineRunExistence': '19bd40236091d2278b9195973d5e0e97f5e240ae632116a32769475e1525a299',
    'WholeProfile': '8c6a4a14edf32a4c507edb870ab6fcb7e3127918b188120313750a41197c40f8',
    'LongRunSecondScalar': '342e284d7dabffbb42b4b852128af05419eb11c73a2f56f3e620713e60447bf9',
    'NineRunShape': '619d1c8a0eb1a67934bf64f3e17c970000ee69943c300b05df9bfd6658afd641',
    'LongRunPhysical': '2558119aa91eeb37dd3ba21efebe3db028dcf61abea757b646ecbfc3f63f9bf2',
}
COMMENTS = {
    '    SOURCE ONLY: this module has not passed its native acceptance gates.':
    '    Component originally drafted separately; final gates bind this grouped source.',
    '/-! UNVERIFIED SOURCE DRAFT: no Lean or checker execution has been launched.':
    '/-! Scalar component of the original100 coherent-run completion.',
    '/-! UNVERIFIED SOURCE DRAFT: no native acceptance gate has run.':
    '/-! Physical-shape component of the original100 coherent-run completion.',
}
AGGREGATE_SHA = '407780cda675065dba226113854893c7a89a512b8921ba98073ea78a262bdc84'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()

aggregate_path = ROOT / 'RunCompletion.lean'
aggregate = aggregate_path.read_text()
assert sha(aggregate_path) == AGGREGATE_SHA
grouping_path = WORK / 'run_completion_grouping.json'
grouping = json.loads(grouping_path.read_text())
assert grouping['source_sha256'] == AGGREGATE_SHA
assert grouping['source_bytes'] == len(aggregate.encode()) == 38698
internal = {'P196.Direct196History100.' + n for n in EXPECTED}
positions = {name: i for i, name in enumerate(EXPECTED)}
comment_counts = dict.fromkeys(COMMENTS, 0)
external_imports = set()
records = []
expected_sections = []
endpoints = []

for name, source_hash in EXPECTED.items():
    path = ROOT / (name + '.lean')
    assert sha(path) == source_hash
    raw = path.read_text()
    output_lines, imports = [], []
    for line in raw.splitlines(keepends=True):
        if line.startswith('import '):
            module = line.strip()[7:]
            assert re.fullmatch(r'[A-Za-z0-9_.]+', module)
            imports.append(module)
            if module in internal:
                assert positions[module.rsplit('.', 1)[1]] < positions[name]
            else:
                external_imports.add(module)
            continue
        content = line.removesuffix('\n')
        if content in COMMENTS:
            comment_counts[content] += 1
            content = COMMENTS[content]
        output_lines.append(content + ('\n' if line.endswith('\n') else ''))
    expected_body = ''.join(output_lines)
    begin = '-- BEGIN COMPONENT ' + name + '\n'
    end = '\n-- END COMPONENT ' + name + '\n'
    assert aggregate.count(begin) == 1
    assert aggregate.count(end) == 1
    actual_body = aggregate.split(begin, 1)[1].split(end, 1)[0]
    assert actual_body == expected_body, name
    entry = next(x for x in grouping['components'] if x['component'] == name)
    assert entry['source_sha256'] == source_hash
    assert entry['body_sha256_after_documented_comment_edits'] == digest(actual_body)
    assert entry['removed_imports'] == ['import ' + m for m in imports]
    eps = ['Direct196History100.' + s for s in re.findall(r'^#print axioms (\w+)', raw, re.M)]
    assert entry['endpoints'] == eps
    endpoints += eps
    expected_sections.append(begin + expected_body + end)
    records.append({
        'component': name, 'source_sha256': source_hash, 'source_bytes': len(raw.encode()),
        'body_sha256': digest(actual_body), 'body_equal_after_only_allowed_changes': True,
        'removed_imports': imports, 'public_endpoint_count': len(eps),
        'public_theorem_count': len(re.findall(r'^theorem ', raw, re.M)),
        'private_theorem_count': len(re.findall(r'^private theorem ', raw, re.M)),
        'definition_or_abbreviation_count': len(re.findall(r'^(?:def|abbrev) ', raw, re.M)),
    })

assert all(n == 1 for n in comment_counts.values())
assert grouping['comment_only_replacements'] == COMMENTS
assert sorted(external_imports) == grouping['accepted_imports']
assert len(endpoints) == len(set(endpoints)) == grouping['endpoint_count'] == 21
assert len(records) == grouping['component_count'] == 6
header = ('/-! Original100 coherent-run completion.\n'
          'Only new, previously uncompiled declaration bodies are grouped here.\n'
          'Completed scalar/physical/nine-run dependencies are imported unchanged.\n'
          'Acceptance status belongs to the exact source/object verification receipt. -/\n\n')
expected_complete = '\n'.join('import ' + m for m in sorted(external_imports)) + '\n\n' + header + '\n'.join(expected_sections)
assert aggregate == expected_complete
assert not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b', aggregate)
audit_path = WORK / 'lean/RunCompletionAudit.lean'
expected_audit = 'import P196.Direct196History100.RunCompletion\n\n' + '\n'.join(
    '#check ' + n + '\n#print axioms ' + n for n in endpoints) + '\n'
assert audit_path.read_text() == expected_audit

import_identities = []
for name in ['NineBoundary', 'NineRunProfile', 'NineRuns', 'Scalar']:
    source = ROOT / (name + '.lean')
    obj = ROOT / (name + '.olean')
    receipt_path = WORK / 'verification' / name / 'replay01.json'
    receipt = json.loads(receipt_path.read_text())
    log = receipt_path.with_suffix('.log')
    assert sha(source) == receipt['source_sha256'] == receipt['source_sha256_after']
    assert sha(obj) == receipt['object_sha256_before'] == receipt['object_sha256_after']
    assert sha(log) == receipt['log_sha256']
    assert receipt['exit_code'] == 0
    import_identities.append({
        'module': 'P196.Direct196History100.' + name,
        'source_sha256': sha(source), 'object_sha256': sha(obj),
        'existing_replay_receipt': str(receipt_path), 'receipt_sha256': sha(receipt_path),
        'log_sha256': sha(log), 'current_bytes_match_existing_successful_receipt': True,
        'new_replay_executed': False,
    })

reuse_path = WORK / 'nine_runs_dependency_reuse.json'
reuse = json.loads(reuse_path.read_text())
accepted_path = Path(reuse['accepted_receipt'])
assert sha(accepted_path) == reuse['accepted_receipt_sha256']
accepted = json.loads(accepted_path.read_text())
assert accepted['status'] == 'passed' and accepted['mode'] == 'full'
assert accepted['source_commit'] == reuse['source_commit']
module = 'P196.Foundations.IncomingCarry'
assert accepted['phases']['kernel_replay']['accepted_module_keys'][module] == reuse['accepted_kernel_key']
for binding in reuse['files']:
    assert sha(Path(binding['path'])) == binding['sha256']
incoming_source = WORK / 'lean/P196/Foundations/IncomingCarry.lean'
incoming_object = incoming_source.with_suffix('.olean')
assert accepted['source_modules_sha256'][module] == sha(incoming_source)
import_identities.append({
    'module': module, 'source_sha256': sha(incoming_source), 'object_sha256': sha(incoming_object),
    'reuse_receipt': str(reuse_path), 'reuse_receipt_sha256': sha(reuse_path),
    'accepted_receipt': str(accepted_path), 'accepted_receipt_sha256': sha(accepted_path),
    'accepted_commit': reuse['source_commit'], 'accepted_kernel_key': reuse['accepted_kernel_key'],
    'current_bytes_match_existing_acceptance': True, 'new_replay_executed': False,
})
toolchain = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain')
import_identities.append({
    'module': 'Std', 'toolchain': 'leanprover/lean4:v4.19.0',
    'source_path': str(toolchain / 'src/lean/Std.lean'),
    'source_sha256': sha(toolchain / 'src/lean/Std.lean'),
    'object_path': str(toolchain / 'lib/lean/Std.olean'),
    'object_sha256': sha(toolchain / 'lib/lean/Std.olean'),
    'status': 'Pinned toolchain library import; no new acceptance claim.',
})

report = {
    'kind': 'independent_grouping_identity_review', 'status': 'PASS',
    'scope': 'Source identity 和 exact body preservation; no Lean/native execution.',
    'aggregate_path': str(aggregate_path), 'aggregate_sha256': sha(aggregate_path),
    'aggregate_bytes': len(aggregate.encode()), 'component_count': len(records),
    'component_source_bytes': sum(x['source_bytes'] for x in records),
    'public_endpoint_count': len(endpoints),
    'public_theorem_count': sum(x['public_theorem_count'] for x in records),
    'private_theorem_count': sum(x['private_theorem_count'] for x in records),
    'definition_or_abbreviation_count': sum(x['definition_or_abbreviation_count'] for x in records),
    'comment_replacement_counts': comment_counts, 'components': records,
    'accepted_import_identities': import_identities,
    'grouping_manifest_path': str(grouping_path), 'grouping_manifest_sha256': sha(grouping_path),
    'audit_source_path': str(audit_path), 'audit_source_sha256': sha(audit_path),
    'all_mathematical_declarations_and_proof_bodies_unchanged': True,
    'internal_imports_resolved_by_prior_sections': True,
    'no_extra_aggregate_content': True,
    'builder_rerun': False, 'compiler_run': False, 'kernel_replay_run': False,
    'theorem_acceptance_claimed': False,
}
OUT.mkdir(exist_ok=True)
report_path = OUT / 'grouping_review.json'
report_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({k: report[k] for k in ['status', 'aggregate_sha256', 'aggregate_bytes', 'component_count',
    'component_source_bytes', 'public_endpoint_count', 'public_theorem_count', 'private_theorem_count',
    'definition_or_abbreviation_count', 'all_mathematical_declarations_and_proof_bodies_unchanged']}, indent=2))
print('REVIEW_RECEIPT_SHA256', sha(report_path))
