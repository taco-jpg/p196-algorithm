from pathlib import Path
import hashlib, json, re, shutil

root = Path('/home/agent/root_five_nine38_recdepth_source')
old = Path('/home/agent/root_five_nine38_recovery/packet')
failure = Path('/home/agent/root_five_nine38_failure_custody/packet')
packet_path = 'research/checkpoints/f86-five-nine-eighth-recdepth-diagnostic-source-20261225'
checks = []
def check(name, value):
    checks.append({'name': name, 'passed': bool(value)})
    if not value:
        raise AssertionError(name)
def spec(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(), 'mode': '100644'}
def write_json(name, value):
    dest = root / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')
def copy_exact(src, dest):
    out = root / dest
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(src.read_bytes())
    check('complete copied bytes: ' + dest, out.read_bytes() == src.read_bytes())

source_name = 'OuterElevenFiveNineEighthFirstSupport.lean.txt'
audit_name = 'ImportedAudit.lean.txt'
original = (old / 'source_packet/draft' / source_name).read_bytes()
audit_old = (old / 'source_packet/draft/FullTypeAudit.lean.txt').read_bytes()
source = (root / source_name).read_bytes()
audit = (root / audit_name).read_bytes()
before = b'set_option maxRecDepth 100000'
after = b'set_option maxRecDepth 1024'
check('exact one original global setting', original.count(before) == 1)
check('exact one new global setting', source.count(after) == 1)
check('complete forward transform', source == original.replace(before, after, 1))
check('complete inverse transform', source.replace(after, before, 1) == original)
check('complete original source copy', (root / 'ORIGINAL_SOURCE.lean.txt').read_bytes() == original)
check('complete audit unchanged', audit == audit_old)
design_old = json.loads((old / 'source_packet/SOURCE_DESIGN.json').read_text())
text = source.decode()
audit_text = audit.decode()
check('literal original public type unchanged', design_old['public_type'] in text)
check('literal original binder telescope unchanged', design_old['binder_text_exact'] in text)
check('literal expanded audit type unchanged', design_old['literal_audit_type'] in audit_text)
check('original19/16 explicitly retained', design_old['original_binders'] == 19 and design_old['original_premises'] == 16)
declaration_pattern = r'(?m)^(?:private |protected )?(?:theorem|lemma|def|structure|abbrev|inductive)\s+([^\s(:]+)'
declarations = re.findall(declaration_pattern, text)
check('all declaration names/order unchanged', declarations == re.findall(declaration_pattern, original.decode()))
check('single accepted direct import unchanged', re.findall(r'(?m)^import .+$', text) == re.findall(r'(?m)^import .+$', original.decode()))
check('no proof escape declarations introduced', not re.search(r'(?m)^\s*(?:axiom|constant|opaque)\s', text))
check('no sorry/admit/native_decide token', not re.search(r'\b(?:sorry|admit|native_decide)\b', text + audit_text))
check('heartbeats unchanged', re.findall(r'(?m)^set_option maxHeartbeats.*$', text) == re.findall(r'(?m)^set_option maxHeartbeats.*$', original.decode()))
check('async setting unchanged', re.findall(r'(?m)^set_option Elab.async.*$', text) == re.findall(r'(?m)^set_option Elab.async.*$', original.decode()))

copies = {
    'authority/ACCEPTED_INPUTS38.json': old / 'source_packet/ACCEPTED_INPUTS38.json',
    'authority/accepted_imports.json': old / 'accepted_imports.json',
    'authority/EXACT_SOURCE_CLOSURE.json': old / 'EXACT_SOURCE_CLOSURE.json',
    'authority/PRIOR_SOURCE_DESIGN.json': old / 'source_packet/SOURCE_DESIGN.json',
    'authority/PRIOR_SOURCE_REVIEW.json': old / 'source_reviews/EIGHTH_INDEPENDENT_SOURCE_REVIEW.json',
    'authority/PRIOR_SOURCE_BINDINGS.json': old / 'source_reviews/EIGHTH_INDEPENDENT_BINDINGS.json',
    'authority/ORIGINAL_FAILURE_OUTCOME.json': failure / 'OUTCOME.json',
    'authority/ORIGINAL_COMPILE.log': failure / 'original/r64-five-nine-eighth-first-native/evidence/OuterElevenFiveNineEighthFirstSupport.compile.log',
}
for dest, src in copies.items():
    copy_exact(src, dest)
check('exact original diagnostic log', (root / 'authority/ORIGINAL_COMPILE.log').read_bytes() == b'\nStack overflow detected. Aborting.\n')

design = {k: design_old[k] for k in ['module', 'endpoint', 'original_binders', 'original_premises', 'binder_text_exact', 'public_type', 'literal_audit_type']}
design.update({
    'schema': 1, 'status': 'SOURCE_ONLY_UNCOMPILED_DIAGNOSTIC',
    'source_file': source_name, 'source': spec(source), 'audit_file': audit_name, 'audit': spec(audit),
    'accepted_inputs': 38, 'new_modules': 1, 'new_endpoints': 1, 'prospective_native_stages': 3,
    'change': {'option': 'maxRecDepth', 'before': 100000, 'after': 1024, 'stricter_limit': True,
               'all_declaration_bodies_and_types_unchanged': True, 'external_memory_cpu_wall_stack_limits_unchanged': True},
    'original_failure': {'head': '554e5fdd6ab0c5088d0e585ab866c14963d51b3c', 'run_id': 51875475520,
                         'job_id': 160382302071, 'attempt': 1,
                         'complete_custody_commit': '69ce4eb805f5f5e38b6b8d00b75e6440909f346f',
                         'faulting_declaration': 'UNKNOWN', 'new_object': None, 'accepted': False},
    'qualification': 'This stricter recursion bound is a diagnostic candidate only. No particular failing declaration, recursion cause, successful elaboration, or performance improvement is claimed. Numeric Lean defaultMaxRecDepth is unverified.',
    'official_option_source': 'https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/Lean/Util/RecDepth.lean',
    'Lean_processes': 0, 'finite_model_evaluations': 0, 'controller_or_helper_executions': 0,
    'original_provider_acquisitions': 0, 'ref_actions': 0, 'P196_status': 'UNDECIDED'
})
write_json('SOURCE_DESIGN.json', design)
write_json('OPTION_DELTA.json', {
    'schema': 1, 'before_exact': before.decode(), 'after_exact': after.decode(), 'occurrences': 1,
    'original_source': spec(original), 'new_source': spec(source), 'audit_unchanged': spec(audit),
    'complete_forward_inverse_checked': True, 'all_declarations': declarations,
    'mathematical_bytes_changed': 0, 'native_resource_limits_increased': False,
    'native_validation': 'PENDING', 'faulting_declaration': 'UNKNOWN'
})
write_json('SOURCE_REUSE.json', {
    'schema': 1, 'original_source_commit': '52a1b9dfbd6ae34e9c0e981717864a618c7b9667',
    'prior_genuine_source_review': '1b88acf86417a96b955fc70460da485df5f308b3',
    'prior_genuine_control_review': '840f0f695d73daadef47c7d1638b7a834f707404',
    'prior_review_qualification': 'Historical approval applies to the exact original source and controls, not this new option revision. New genuine independent source/control review is required before native activation.',
    'original_failed_custody_is_sole_parent': '69ce4eb805f5f5e38b6b8d00b75e6440909f346f',
    'accepted_imports_unchanged': True, 'accepted_objects_recompiled_or_replayed': 0,
    'old_model_evaluations': 0, 'lost_original_model_full_output': 'UNKNOWN_NOT_RECONSTRUCTED',
    'old_census_reruns': 0, 'complete_original_log_and_artifact_requests': 'Already acquired once each; this authoring performs zero additional requests.',
    'complementary_U6_eq_5_source': 'Separate uncompiled source9e2487486806156628a06be6f4f747a5f60e1be7; not imported here.'
})
(root / 'README.md').write_text('# FiveNine38 recursion diagnostic\n\nSource only; uncompiled. P196 remains undecided.\n\nThe sole executable source change is `set_option maxRecDepth 100000` to `set_option maxRecDepth 1024`. The complete inverse restores the original source. Every declaration, mathematical proof body, public type, original 19 binders / 16 premises, and audit remains byte-identical. Memory, CPU, wall-time, and stack bounds are not increased.\n\nThe first original native compile aborted with a stack overflow and did not identify a declaration. The smaller recursion setting is a diagnostic, not a validated fix or a claim of localization. Historical source and control approvals are preserved as historical evidence only; genuine new review and native validation are pending. All accepted input records remain exact, and no old calculation, accepted-proof replay, provider acquisition, or ref action occurs in this packet.\n')
copy_exact(Path(__file__), 'authoring/BUILD_DIAGNOSTIC_SOURCE.py')
write_json('AUTHOR_STATIC_CHECKS.json', {'schema': 1, 'status': 'PASS', 'author': 'root64', 'checks': checks,
    'count': len(checks), 'independent_review': False, 'Lean_processes': 0, 'model_evaluations': 0,
    'controller_executions': 0, 'provider_acquisitions': 0, 'accepted_theorems': 0})
rows = []
for file in sorted(root.rglob('*')):
    if file.is_file() and file.name != 'SOURCE_MANIFEST.json':
        rows.append({'path': str(file.relative_to(root)), **spec(file.read_bytes())})
write_json('SOURCE_MANIFEST.json', {'schema': 1, 'packet_root': packet_path, 'status': 'SOURCE_ONLY_UNCOMPILED_DIAGNOSTIC',
    'sole_parent': '69ce4eb805f5f5e38b6b8d00b75e6440909f346f', 'files': rows,
    'self_exclusion': 'SOURCE_MANIFEST.json is excluded from its own manifest; Git/readback binds it externally.'})
payload = []
for file in sorted(root.rglob('*')):
    if file.is_file():
        payload.append({'path': packet_path + '/' + str(file.relative_to(root)), 'type': 'blob', 'mode': '100644', 'content': file.read_text()})
Path('/home/agent/root_five_nine38_recdepth_source_payload.json').write_text(json.dumps(payload, ensure_ascii=False))
print(json.dumps({'status': 'PASS', 'checks': len(checks), 'files': len(payload), 'source': spec(source), 'audit': spec(audit),
                  'payload_chars': len(Path('/home/agent/root_five_nine38_recdepth_source_payload.json').read_text()), 'Lean_processes': 0}))
