#!/usr/bin/env python3
"""Author disabled controls using static byte transforms only; never import or invoke gate code."""
from pathlib import Path
import ast, copy, hashlib, json, os, re, shutil, stat

HERE = Path('/home/agent/audit_five_nine38_recdepth_gate_0001')
SPEC = json.loads((HERE / 'TRANSFORM_SPEC.json').read_text())
OLD = Path(SPEC['original_local'])
PACKET = HERE / 'packet'
CHECKS = []
MODIFIED = set()
HISTORY = 'prior/recdepth_original38/'
def check(name, value, detail=None):
    row = {'check': name, 'passed': bool(value)}
    if detail is not None:
        row['detail'] = detail
    CHECKS.append(row)
    if not value:
        raise AssertionError(name)
def sha(b):
    return hashlib.sha256(b).hexdigest()
def pin(b):
    return {'bytes': len(b), 'sha256': sha(b),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'mode': '100644'}
def json_bytes(x):
    return (json.dumps(x, ensure_ascii=False, indent=2) + '\n').encode()
def records(root):
    result = []
    for p in sorted(root.rglob('*')):
        if p.is_symlink():
            raise AssertionError('Unexpected linked authoring file: ' + str(p))
        if p.is_file():
            result.append({'path': p.relative_to(root).as_posix(), **pin(p.read_bytes()),
                           'local_mode': format(stat.S_IMODE(p.stat().st_mode), '04o')})
    return result
def merkle(rows):
    node = {}
    for row in rows:
        at = node
        parts = row['path'].split('/')
        for part in parts[:-1]:
            at = at.setdefault(part, {})
        at[parts[-1]] = ('100644', row['git_blob_sha1'])
    def walk(at):
        entries = []
        for name, value in at.items():
            directory = isinstance(value, dict)
            mode, digest = ('40000', walk(value)) if directory else value
            entries.append((name + ('/' if directory else ''), mode, name, digest))
        raw = b''.join(mode.encode() + b' ' + name.encode() + b'\0' + bytes.fromhex(digest)
                       for _, mode, name, digest in sorted(entries, key=lambda v: v[0].encode()))
        return hashlib.sha1(b'tree ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    return walk(node)
def atomic(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + '.author_tmp')
    temp.write_bytes(data)
    temp.chmod(0o644)
    os.replace(temp, path)
def preserve(name):
    old = OLD / name
    if old.is_file():
        dest = PACKET / HISTORY / name
        if dest.exists():
            check('existing history copy exact: ' + name, dest.read_bytes() == old.read_bytes())
        else:
            atomic(dest, old.read_bytes())
        MODIFIED.add(name)
def write(name, data):
    if isinstance(data, str):
        data = data.encode()
    p = PACKET / name
    if p.exists() and p.read_bytes() == data:
        return
    if (OLD / name).is_file():
        preserve(name)
    atomic(p, data)
def write_json(name, data):
    write(name, json_bytes(data))
def transform(text, spec, label):
    check(label + ' exact baseline', pin(text.encode())['sha256'] == spec['before']['sha256'])
    current = text
    for item in spec['changes']:
        check(label + ' occurrence: ' + item['label'], current.count(item['before']) == item['occurrences'])
        current = current.replace(item['before'], item['after'])
    inverse = current
    for item in reversed(spec['changes']):
        check(label + ' inverse occurrence: ' + item['label'], inverse.count(item['after']) == item['occurrences'])
        inverse = inverse.replace(item['after'], item['before'])
    check(label + ' complete inverse', inverse == text)
    check(label + ' exact result', pin(current.encode())['sha256'] == spec['after']['sha256'])
    return current
def consts(text):
    result = {}
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                result[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                pass
    return result

check('unique new author packet directory', not PACKET.exists())
base_rows = records(OLD)
BASE = {r['path']: r for r in base_rows}
check('complete original855 count and byte total',
      len(base_rows) == 855 and sum(r['bytes'] for r in base_rows) == 68189780)
check('original855 modes and exact Git tree',
      all(r['local_mode'] == '0644' for r in base_rows)
      and merkle(base_rows) == SPEC['original']['tree'])
shutil.copytree(OLD, PACKET, copy_function=shutil.copyfile)
for p in PACKET.rglob('*'):
    if p.is_file():
        p.chmod(0o644)
check('complete original855 copy', records(PACKET) == base_rows)

old_controller = (OLD / 'run_gate.py').read_text()
old_workflow = (OLD / 'WORKFLOW.yml').read_text()
controller = transform(old_controller, SPEC['controller'], 'controller')
workflow = transform(old_workflow, SPEC['workflow'], 'workflow')
new_constants, old_constants = consts(controller), consts(old_controller)
check('complete restoration and main suffix unchanged',
      controller[controller.index('def restore_and_bind38('):] ==
      old_controller[old_controller.index('def restore_and_bind38('):])
native_start = '        def stage(target, stage_name, command, new_object=None):\n'
native_end = '        need(len(record["targets"]) == 1'
native = controller[controller.index(native_start):controller.index(native_end)]
old_native = old_controller[old_controller.index(native_start):old_controller.index(native_end)]
check('exact3921-byte native stage and loop', native == old_native and len(native.encode()) == 3921
      and sha(native.encode()) == 'cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
check('scope, resource, receipt schema and all executable lists unchanged',
      all(new_constants[k] == old_constants[k] for k in
          ['SCHEMA', 'TASK', 'SCOPE', 'LIMITS', 'CODE', 'EXACT_HELPERS', 'RUNTIME_SHA',
           'RUNTIME_RECORD_SHA', 'EXACT_ENDPOINTS', 'ORIGINAL37_CONTROLLER_SHA',
           'ORIGINAL36_CONTROLLER_SHA', 'ORIGINAL35_CONTROLLER_SHA']))
write('run_gate.py', controller)
write('WORKFLOW.yml', workflow)
source_local = Path(SPEC['source_local'])
for r in SPEC['source']['files']:
    b = (source_local / r['path']).read_bytes()
    check('current source packet identity: ' + r['path'], len(b) == r['bytes'] and sha(b) == r['sha256'])
    write('recdepth_source/' + r['path'], b)
review_local = Path(SPEC['source_review_local'])
for key, name in [('review', 'INDEPENDENT_SOURCE_REVIEW.json'), ('bindings', 'INDEPENDENT_BINDINGS.json')]:
    b = (review_local / name).read_bytes()
    check('genuine current ' + key + ' full bytes', pin(b)['sha256'] == SPEC['source_review'][key]['sha256']
          and len(b) == SPEC['source_review'][key]['bytes'])
    write('recdepth_source/' + name, b)
    write('source_reviews/RECDEPTH_' + name, b)
failed_local = Path(SPEC['original_failure_local'])
for r in SPEC['original_failure']['files']:
    b = (failed_local / r['path']).read_bytes()
    check('original failure body: ' + r['path'], pin(b)['sha256'] == r['sha256']
          and len(b) == r['bytes'] and pin(b)['git_blob_sha1'] == r['git_blob_sha1'])
    write('original_failure/' + r['path'], b)
failure = json.loads((PACKET / 'original_failure/OUTCOME.json').read_text())
check('actual first original failed without acceptance',
      failure['original']['run'] == 51875475520 and failure['stage']['returncode'] == -6
      and failure['new_object'] is None and not failure['official_replay_started']
      and not failure['imported_audit_started'])
source = (source_local / 'OuterElevenFiveNineEighthFirstSupport.lean.txt').read_bytes()
audit = (source_local / 'ImportedAudit.lean.txt').read_bytes()
old_pins_raw = (OLD / 'gate_pins.json').read_bytes()
old_pins = json.loads(old_pins_raw)
pins = copy.deepcopy(old_pins)
target = pins['targets'][0]
old_source = (OLD / target['source_file']).read_bytes()
check('one exact option-only source inverse',
      source == old_source.replace(b'set_option maxRecDepth 100000\n',
                                   b'set_option maxRecDepth 1024\n', 1)
      and source.replace(b'set_option maxRecDepth 1024\n',
                         b'set_option maxRecDepth 100000\n', 1) == old_source)
check('literal audit unchanged', audit == (OLD / target['audit_file']).read_bytes())
write(target['source_file'], source)
write(target['audit_file'], audit)
current_review = json.loads((PACKET / 'source_reviews/RECDEPTH_INDEPENDENT_SOURCE_REVIEW.json').read_text())
current_bindings = json.loads((PACKET / 'source_reviews/RECDEPTH_INDEPENDENT_BINDINGS.json').read_text())
current_design = json.loads((PACKET / 'recdepth_source/SOURCE_DESIGN.json').read_text())
union = json.loads((PACKET / 'source_packet/ACCEPTED_INPUTS38.json').read_text())
check('actual genuine source-review schema', current_review['schema'] == 1
      and current_review['status'] == 'PASS_UNCOMPILED'
      and current_review['candidate']['commit'] == SPEC['source']['commit']
      and current_review['source']['sha256'] == sha(source)
      and current_review['audit']['sha256'] == sha(audit)
      and current_review['exact_source_scope'] == {'accepted_inputs': 38, 'pending_inputs': 0,
          'new_modules': 1, 'endpoints': 1, 'prospective_native_stages': 3}
      and current_review['static_verification']['checks'] == 177
      and current_review['static_verification']['failed'] == []
      and current_review['blocking_findings'] == [])
check('genuine companion actual schema', current_bindings['candidate'] == current_review['candidate']
      and current_bindings['status'] == 'PASS_INDEPENDENT_STATIC_BINDINGS'
      and current_bindings['checks']['failed'] == []
      and current_review['static_verification']['body_evidence']['sha256'] ==
          sha((PACKET / 'source_reviews/RECDEPTH_INDEPENDENT_BINDINGS.json').read_bytes()))
check('current source review exactly binds unchanged38 authority',
      current_review['accepted_input_authority']['source_union']['sha256'] ==
          sha((PACKET / 'source_packet/ACCEPTED_INPUTS38.json').read_bytes())
      and current_review['accepted_input_authority']['original38_manifest']['sha256'] ==
          sha((PACKET / 'accepted_imports.json').read_bytes()))
check('full19/16 and literal audit unchanged',
      current_review['original_public_binders'] == 19 and current_review['original_telescope_premises'] == 16
      and current_review['full_audit_text'] == audit.decode()
      and current_review['literal_full_type'] == current_design['public_type']
      and current_review['literal_expanded_audit_type'] == current_design['literal_audit_type'])
for name in ['accepted_imports.json', 'INPUTS38_HANDOFF.json', 'EXACT_SOURCE_CLOSURE.json',
             'BASELINE_PRESERVATION.json', 'runtime_manifest.json', *SPEC['code_files'][1:]]:
    check('unchanged input/runtime/helper boundary: ' + name, (PACKET / name).read_bytes() == (OLD / name).read_bytes())

source_authority = {
    'source_commit': SPEC['source']['commit'], 'review_commit': SPEC['source_review']['commit'],
    'review': {'file': 'source_reviews/RECDEPTH_INDEPENDENT_SOURCE_REVIEW.json',
               **pin((PACKET / 'source_reviews/RECDEPTH_INDEPENDENT_SOURCE_REVIEW.json').read_bytes())},
    'bindings': {'file': 'source_reviews/RECDEPTH_INDEPENDENT_BINDINGS.json',
                 **pin((PACKET / 'source_reviews/RECDEPTH_INDEPENDENT_BINDINGS.json').read_bytes())}}
placeholder = {'schema': 1, 'status': 'PENDING_INDEPENDENT_CONTROL_REVIEW',
               'required_status': SPEC['required_status'], 'author_control_approval': False,
               'scope': old_pins['new_scope'], 'enabled': False,
               'qualification': 'No independent approval has been fabricated or inherited for this candidate. Root must supply the genuine complete current review.'}
write_json('INDEPENDENT_CONTROL_REVIEW.json', placeholder)
pins['enabled'] = False
pins['targets'][0]['source_sha256'] = sha(source)
pins['control_review'] = {'file': 'INDEPENDENT_CONTROL_REVIEW.json',
                         'sha256': sha((PACKET / 'INDEPENDENT_CONTROL_REVIEW.json').read_bytes())}
pins['native_task_fence'] = SPEC['task']['fence']
pins['activation_blockers'] = ['Genuine independent current control review pending',
                              'Root fresh live task, unused route, main/workflow and final binding checks pending']
pins['proposed_branch'] = SPEC['branch']
pins['proposed_workflow'] = SPEC['workflow_path']
pins['source_authorities'] = {'EighthFirstSupport': source_authority}
pins['diagnostic_generation'] = 1
pins['original_failure'] = {
    'commit': SPEC['original_failure']['commit'], 'run': failure['original']['run'],
    'job': failure['original']['job'], 'attempt': failure['original']['attempt'],
    'head': failure['original']['head'], 'status': failure['status'], 'compile_returncode': -6,
    'faulting_declaration': 'UNKNOWN', 'new_object': None, 'evidence_root': 'original_failure',
    'original_requests_already_completed': True, 'original_reacquisitions_by_author': 0}
pins['recursion_diagnostic'] = {'old_explicit_maxRecDepth': 100000, 'new_explicit_maxRecDepth': 1024,
                              'all_mathematical_source_bytes_unchanged': True,
                              'native_validation': 'PENDING', 'effectiveness': 'UNKNOWN'}
write_json('ACTUAL_NATIVE_CLAIM.json', {'task': SPEC['task']})
write_json('CLAIM_HISTORY.json', {'schema': 1, 'current_task_snapshot': SPEC['task'],
    'current_snapshot_is_live_preflight': False, 'root_only_live_renewal_and_activation': True,
    'original_fence1_claim': HISTORY + 'ACTUAL_NATIVE_CLAIM.json',
    'historical_seventh_claim': 'original37/ACTUAL_NATIVE_CLAIM.json',
    'original_failed_run_fence': 1, 'current_fence': 2, 'historical_fences_unchanged': True})
scope = json.loads((OLD / 'SCOPE.json').read_text())
scope.update(status='DISABLED_PENDING_INDEPENDENT_CONTROL_REVIEW',
             native_task_fence=2, branch=SPEC['branch'], workflow=SPEC['workflow_path'])
write_json('SCOPE.json', scope)
endpoints = json.loads((OLD / 'ENDPOINTS.json').read_text())
endpoints['endpoints'][0]['source_review'] = source_authority['review']
write_json('ENDPOINTS.json', endpoints)
write_json('SOURCE_REVIEW_SCHEMA_BINDINGS.json', {'schema': 1,
    'genuine_source_review': source_authority,
    'historical_baseline_source_review': {'file': 'source_reviews/EIGHTH_INDEPENDENT_SOURCE_REVIEW.json',
         'sha256': sha((PACKET / 'source_reviews/EIGHTH_INDEPENDENT_SOURCE_REVIEW.json').read_bytes()),
         'qualification': 'Historical original-source review only; never used as approval of the new recursion option.'},
    'actual_schema_fields': ['candidate.commit', 'source', 'audit', 'module', 'endpoint',
        'original_public_binders', 'original_telescope_premises', 'literal_full_type',
        'literal_expanded_audit_type', 'full_audit_text', 'exact_source_scope',
        'static_verification.checks', 'static_verification.failed', 'static_verification.body_evidence',
        'accepted_input_authority.source_union', 'accepted_input_authority.original38_manifest'],
    'companion_fields': ['candidate', 'status', 'checks.failed', 'exact_source_delta'],
    'current_design': 'recdepth_source/SOURCE_DESIGN.json',
    'exact_source_inverse': 'recdepth_source/OPTION_DELTA.json',
    'literal_type_convention': 'The current controller starts after the theorem/example newline; genuine review literals omit that same leading newline.',
    'qualification': SPEC['author_role']})
write_json('READINESS.json', {'schema': 1, 'source_review': 'PASS_UNCOMPILED',
    'source_review_commit': SPEC['source_review']['commit'], 'source_candidate': SPEC['source']['commit'],
    'original_failed_run': failure['original'], 'faulting_declaration': 'UNKNOWN',
    'recursion_change_effectiveness': 'UNKNOWN', 'current38_restoration': 'PENDING',
    'independent_control_review': 'PENDING', 'enabled': False,
    'selected_new_object': None, 'native_acceptance': None, 'root_only_finalizer': True})
write_json('PREPARATION_STATUS.json', {'schema': 1,
    'status': 'COMPLETE_DISABLED_CANDIDATE_PENDING_INDEPENDENT_CONTROLS',
    'scope': pins['new_scope'], 'enabled': False, 'native_task_fence': 2,
    'source_review': source_authority, 'baseline': SPEC['original'],
    'original_failure_commit': SPEC['original_failure']['commit'],
    'source_compilation_performed': False, 'controller_invocations': 0, 'runtime_helper_invocations': 0,
    'provider_or_artifact_acquisitions': 0, 'old_replays': 0, 'refs_changed': 0,
    'prior_original_preservation': 'ORIGINAL38_BASELINE_PRESERVATION.json',
    'current_AST': 'AST_RECEIPT.json',
    'authoring_qualification': SPEC['author_role']})
inherit = json.loads((OLD / 'INHERITED_WORKFLOW_BINDINGS.json').read_text())
inherit.update(proposed_new_workflow=SPEC['workflow_path'], proposed_route=SPEC['branch'],
               original38_inventory=HISTORY+'INHERITED_WORKFLOW_BINDINGS.json',
               existing_workflows_changed_by_author=False)
write_json('INHERITED_WORKFLOW_BINDINGS.json', inherit)
projection = json.loads((OLD / 'BYTE_PROJECTION.json').read_text())
projection['new_source'] = {'bytes': len(source), 'sha256': sha(source)}
projection['original_projection_algorithm_unchanged'] = True
write_json('BYTE_PROJECTION.json', projection)
write_json('CONTROLLER_DELTA.json', {'schema': 1, 'baseline': {**SPEC['original'], 'file': HISTORY+'run_gate.py'},
    'current': {'file': 'run_gate.py', **pin(controller.encode())},
    'before': SPEC['controller']['before'], 'after': SPEC['controller']['after'],
    'groups': len(SPEC['controller']['changes']), 'changes': SPEC['controller']['changes'],
    'forward_exact': True, 'inverse_exact': True, 'native_main_unchanged': True,
    'scope_and_limits_unchanged': True,
    'qualification': 'Only current source/hash/schema bindings, exact option inverse, fresh branch and both current-fence guards change.'})
write_json('WORKFLOW_DELTA.json', {'schema': 1, 'baseline': {**SPEC['original'], 'file': HISTORY+'WORKFLOW.yml'},
    'current': {'file': 'WORKFLOW.yml', **pin(workflow.encode())},
    'before': SPEC['workflow']['before'], 'after': SPEC['workflow']['after'],
    'groups': len(SPEC['workflow']['changes']), 'changes': SPEC['workflow']['changes'],
    'forward_exact': True, 'inverse_exact': True, 'outer_minutes': 150,
    'runtime_download_and_hydration_unchanged': True, 'native_stages_unchanged': True,
    'permissions_and_projection_algorithm_unchanged': True, 'active_workflow_installed_by_author': False})
main = controller[controller.index('def main():'):]
restoration = controller[controller.index('def restore_and_bind38('):controller.index('def main():')]
write_json('NATIVE_BODY_DELTA.json', {'schema': 1, 'baseline': {**SPEC['original'], 'file': HISTORY+'run_gate.py'},
    'current': {'file': 'run_gate.py'}, 'native_body': pin(native.encode()),
    'native_body_exact': True, 'complete_main': pin(main.encode()), 'complete_main_exact': True,
    'complete_restoration': pin(restoration.encode()), 'complete_restoration_exact': True,
    'scope': pins['new_scope'], 'process_limits_unchanged': pins['limits'], 'outer_minutes': 150,
    'all_three_archived_controllers_unchanged': True, 'all_four_object_root_failure_statuses_propagate': True,
    'mode_and_runtime_failure_statuses_propagate': True})
write_json('ORIGINAL_FAILURE_BINDINGS.json', {**SPEC['original_failure'],
    'schema': 1, 'current_prefix': 'original_failure/', 'original_custody_reused_not_repeated': True,
    'scope': failure['scope'], 'result': failure['status'], 'original_run': failure['original'],
    'new_source_diagnostic': SPEC['source'], 'faulting_declaration': 'UNKNOWN',
    'new_original_native_processes_by_author': 0})
write_json('HISTORICAL_RECORDS.json', {'schema': 1,
    'original38_controls': HISTORY, 'original38_bootstrap': SPEC['original'],
    'original38_genuine_control_review': {**SPEC['original_review'], 'current_file': HISTORY+'INDEPENDENT_CONTROL_REVIEW.json'},
    'prior_source_packet': 'source_packet/', 'prior_source_reviews': [
        'source_reviews/EIGHTH_INDEPENDENT_SOURCE_REVIEW.json',
        'source_reviews/EIGHTH_INDEPENDENT_BINDINGS.json'],
    'original_failure': 'original_failure/', 'all_historical_originals_preserved': True,
    'no_historical_approval_applied_to_current_controls': True,
    'current_review_aliases': source_authority, 'current_independent_control_review': 'PENDING',
    'original_fence1_not_rewritten': True})
write('README.md', '# FiveNine38 recursion-diagnostic native controls\n\n'
    'Disabled. Independent current control approval and root finalization remain pending.\n\n'
    'The selected source changes only maxRecDepth 100000 to 1024. Genuine source review c41cb39d '
    'binds the exact original 19-binder / 16-premise endpoint and unchanged full audit. '
    'This diagnostic is uncompiled; its effect on the original unlocalized stack overflow is unknown.\n\n'
    'The original 38 accepted inputs, all four restoration roots (38/37/36/35), original trace/key null states '
    'and modes, full 5,151-entry runtime and seven selected code boundaries are preserved. '
    'Only the new target may run compile, official same-object replay and imported full-type audit. '
    'Every root, mode, source/object/link or runtime preservation failure rejects success.\n\n'
    'The original 3,921-byte native stage/loop and complete main/restoration bodies are exact. '
    'The outer job remains 150 minutes; each process keeps 8 GiB, one CPU, 1,200 CPU/wall seconds and a 64 MiB stack. '
    'The sealed archive and its nine-member byte projection remain bounded and preserve actual failure evidence.\n\n'
    'All 855 original bootstrap bodies remain available unchanged or as exact historical copies. '
    'The complete 28-file original failure, old source/reviews and current genuine source packet remain pinned separately. '
    'No original or accepted proof is recompiled or replayed during preparation. No controller, helper, Lean, model, '
    'provider, artifact or ref action was performed. Root owns fresh live-claim checks, activation and original collection.\n')
write('authoring/CONTROL_TRANSFORM_SPEC.json', (HERE/'TRANSFORM_SPEC.json').read_bytes())
write('authoring/BUILD_PACKET.py', Path(__file__).read_bytes())
write_json('PREPARATION_OBSERVATIONS.json', {'schema': 1, 'observations': SPEC['preparation_observations'],
    'source_or_native_failures_during_authoring': [], 'all_original_failures_preserved': True})

ast_rows = []
for name in SPEC['code_files']:
    text = (PACKET/name).read_text()
    parsed = ast.parse(text, filename=name)
    ast_rows.append({'file': name, **pin(text.encode()), 'parse': 'PASS',
                     'top_level_nodes': len(parsed.body), 'executed': False})
write_json('AST_RECEIPT.json', {'schema': 1, 'status': 'PASS_STATIC_PARSE_ONLY',
    'files': ast_rows, 'controller_invocations': 0, 'runtime_helper_executions': 0,
    'qualification': 'ast.parse only; no import, compile, eval, exec, controller --check or native process.'})
for name in ['AUTHOR_STATIC_CHECKS.json', 'SOURCE_MANIFEST.json', 'gate_pins.json']:
    preserve(name)
requirements = {
    'schema': 1, 'required_status': SPEC['required_status'],
    'approved_scope': pins['new_scope'], 'approved_limits': pins['limits'],
    'approved_code_sha256': {name: sha((PACKET/name).read_bytes()) for name in SPEC['code_files']},
    'approved_workflow_sha256': sha(workflow.encode()),
    'approved_input_handoff_sha256': sha((PACKET/'INPUTS38_HANDOFF.json').read_bytes()),
    'approved_operative_closure': pins['closure'],
    'approved_immutable_input_sha256_rule': 'Exactly all gate_pins.files excluding only INDEPENDENT_CONTROL_REVIEW.json.',
    'operative_control_review_spec_rule': 'Exactly {file,sha256}; no bytes field.',
    'native_source_audits': pins['targets'], 'genuine_source_review': source_authority,
    'source_review_actual_schema': 'Exact genuine c41c fields, including pending_inputs/prospective_native_stages, 177 checks with failed=[], pinned body_evidence and exact_source_delta; no old approval fields are fabricated.',
    'current_task_snapshot': SPEC['task'], 'current_task_snapshot_is_live_preflight': False,
    'outer_job_minutes': 150,
    'original_main_and_3921_native_body_unchanged': True,
    'author_qualification': SPEC['author_role'],
    'allowed_root_finalization': [
        'Replace only INDEPENDENT_CONTROL_REVIEW.json with the genuine complete independent current approval.',
        'Set gate_pins.enabled true, clear activation_blockers, and bind the actual review hash in files and the exact two-field descriptor.',
        'Install byte-identical WORKFLOW.yml at '+SPEC['workflow_path']+' after fresh live fence2 task, unused route/run, main/workflow and full final binding checks.'
    ],
    'review_required': [
        'Complete preservation of all855 original38 bootstrap bodies and all28 published original failure bodies.',
        'Genuine current option-only source and source-review schema, full19/16 type and unchanged literal audit.',
        'Exact controller/workflow/config inverses and unchanged entire main/restoration/native3921 bodies.',
        'Original38/37/36/35 input, runtime, mode and null-field authority; each status failure rejects success.',
        'All seven code hashes and the complete immutable map excluding only the current control-review file.',
        'Fresh fence2 snapshot is historical actual evidence; root separately checks the live lease before sole activation.',
        'Nine bounded raw-byte projection members after the exact sealed archive, preserving missing-result reports.'
    ],
    'author_actions': {'controller_invocations': 0, 'runtime_helper_invocations': 0, 'Lean_processes': 0,
        'checker_processes': 0, 'model_evaluations': 0, 'provider_or_artifact_acquisitions': 0,
        'old_replays': 0, 'refs_changed': 0}}
write_json('CONTROL_REVIEW_REQUIREMENTS.json', requirements)

def no_files(x):
    return {k: v for k, v in x.items() if k != 'files'}
old_config, new_config = no_files(old_pins), no_files(pins)
config_changes = []
for key in list(old_config) + [k for k in new_config if k not in old_config]:
    before, after = old_config.get(key), new_config.get(key)
    if key not in old_config or key not in new_config or before != after:
        config_changes.append({'key': key, 'before_present': key in old_config,
                               'after_present': key in new_config, 'before': before, 'after': after})
forward = copy.deepcopy(old_config)
for row in config_changes:
    if row['after_present']:
        forward[row['key']] = row['after']
    else:
        forward.pop(row['key'], None)
inverse = copy.deepcopy(new_config)
for row in reversed(config_changes):
    if row['before_present']:
        inverse[row['key']] = row['before']
    else:
        inverse.pop(row['key'], None)
check('exact config forward and inverse', forward == new_config and inverse == old_config)
write_json('CONFIG_DELTA.json', {'schema': 1, 'baseline': {'commit': SPEC['original']['commit'],
    'file': HISTORY+'gate_pins.json', **pin(old_pins_raw)}, 'current_file': 'gate_pins.json',
    'non_file_changes': len(config_changes), 'changes': config_changes,
    'old_top_level_key_order': list(old_pins), 'new_top_level_key_order': list(pins),
    'old_non_files': old_config, 'new_non_files': new_config, 'forward_exact': True, 'inverse_exact': True,
    'files_forward_rule': 'Compute the SHA256 of every current regular packet file except gate_pins.json.',
    'files_inverse_rule': 'Restore the exact files map from prior/recdepth_original38/gate_pins.json and the original key order; its complete original bytes/hash are preserved.',
    'self_binding_rule': 'The final current pins are bound externally by the actual Git blob and publication readback. No self-referential hash is placed here.'})
check('native flags and command implementation exact', native == old_native)
check('outer150 and permission envelope unchanged', 'timeout-minutes: 150\n' in workflow
      and workflow.split('permissions:\n')[1].split('concurrency:\n')[0] ==
          old_workflow.split('permissions:\n')[1].split('concurrency:\n')[0])
check('both strict fence2 guards present',
      'claim.get("fence") == 2' in controller and 'pins.get("native_task_fence") == 2' in controller)
check('current descriptor exactly two fields', set(pins['control_review']) == {'file', 'sha256'})
check('all historical source reviews unchanged',
      all((PACKET/name).read_bytes() == (OLD/name).read_bytes() for name in [
          'source_reviews/EIGHTH_INDEPENDENT_SOURCE_REVIEW.json',
          'source_reviews/EIGHTH_INDEPENDENT_BINDINGS.json']))
check('complete original19/16 endpoint metadata unchanged except review locator',
      {k:v for k,v in endpoints['endpoints'][0].items() if k!='source_review'} ==
      {k:v for k,v in json.loads((OLD/'ENDPOINTS.json').read_text())['endpoints'][0].items() if k!='source_review'})
preservation_rows = []
for row in base_rows:
    target_path = HISTORY+row['path'] if row['path'] in MODIFIED else row['path']
    b = (PACKET/target_path).read_bytes()
    if pin(b)['sha256'] != row['sha256']:
        raise AssertionError('Lost baseline body: '+row['path'])
    preservation_rows.append({**row, 'current_preserved_path': target_path,
                              'preservation_kind': 'prior_exact_copy' if row['path'] in MODIFIED else 'unchanged_current_body'})
check('all855 original full bodies remain exact', len(preservation_rows) == 855)
write_json('ORIGINAL38_BASELINE_PRESERVATION.json', {'schema': 1, 'baseline': SPEC['original'],
    'genuine_historical_control_review': SPEC['original_review'], 'files': preservation_rows,
    'modified_original_count': len(MODIFIED), 'unchanged_original_count': 855-len(MODIFIED),
    'complete_original_preservation': True, 'historical_fence1_preserved': True,
    'all_original_inputs_objects_runtime_retained': True, 'source_or_object_execution': 0})
write_json('CHANGE_INVENTORY.json', {'schema': 1, 'baseline': SPEC['original'],
    'new_packet_root': SPEC['packet_root'], 'original_files': 855,
    'modified_original_paths': sorted(MODIFIED), 'history_prefix': HISTORY,
    'originals_deleted': [], 'repository_scope': 'Exactly one new checkpoint subtree; original paths and .github remain unchanged.',
    'current_complete_inventory': 'BODY_BINDINGS.json and gate_pins.json',
    'controller_groups': len(SPEC['controller']['changes']),
    'workflow_groups': len(SPEC['workflow']['changes']), 'config_non_file_groups': len(config_changes)})
write_json('AUTHOR_STATIC_CHECKS.json', {'schema': 1, 'status': 'PASS_AUTHOR_STATIC_ONLY',
    'independent_control_approval': False, 'checks': CHECKS, 'count': len(CHECKS),
    'executed': {'author_data_builder': 1, 'controller': 0, 'runtime_helpers': 0,
                 'Lean': 0, 'checker': 0, 'model': 0, 'provider': 0, 'refs': 0},
    'final_map_verification': 'Performed only after the packet maps are sealed and retained in the external LOCAL_VERIFY.json readback; no self-reference.'})
manifest_exclusions = {'SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json'}
manifest_rows = [{k:v for k,v in r.items() if k!='local_mode'}
                 for r in records(PACKET) if r['path'] not in manifest_exclusions]
write_json('SOURCE_MANIFEST.json', {'schema': 1, 'packet_root': SPEC['packet_root'],
    'parent': SPEC['parent']['commit'], 'rows': manifest_rows,
    'excluded_self_describing_files': sorted(manifest_exclusions),
    'exclusion_reason': 'Avoid self-reference and permit only the genuine current review/pins finalization.',
    'complete_original38_files': 855, 'complete_original_failure_files': 28,
    'current_native_scope': pins['new_scope'], 'source_only_review': source_authority,
    'status': 'DISABLED_PENDING_GENUINE_INDEPENDENT_CONTROL_REVIEW'})
binding_exclusions = {'BODY_BINDINGS.json','gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json'}
body_rows = [{k:v for k,v in r.items() if k!='local_mode'}
             for r in records(PACKET) if r['path'] not in binding_exclusions]
write_json('BODY_BINDINGS.json', {'schema': 1, 'packet_root': SPEC['packet_root'],
    'rows': body_rows, 'excluded': sorted(binding_exclusions),
    'qualification': 'Complete exact current data bindings; no independent control approval or execution.'})
pins['files'] = {r['path']: r['sha256'] for r in records(PACKET) if r['path'] != 'gate_pins.json'}
write_json('gate_pins.json', pins)
final_rows = records(PACKET)
final_map = {r['path']: r for r in final_rows}
check('final file map exactly covers current packet',
      set(pins['files']) | {'gate_pins.json'} == set(final_map)
      and all(final_map[n]['sha256'] == s for n,s in pins['files'].items()))
check('final manifest rows all exact', all(all(final_map[r['path']][k] == r[k]
      for k in ['bytes','sha256','git_blob_sha1','mode']) for r in manifest_rows)
      and {r['path'] for r in manifest_rows} == set(final_map)-manifest_exclusions)
check('final body rows all exact', all(all(final_map[r['path']][k] == r[k]
      for k in ['bytes','sha256','git_blob_sha1','mode']) for r in body_rows)
      and {r['path'] for r in body_rows} == set(final_map)-binding_exclusions)
check('final exact closure/handoff/code/workflow bindings',
      pins['closure']['sha256'] == pins['files']['accepted_imports.json']
      and requirements['approved_input_handoff_sha256'] == pins['files']['INPUTS38_HANDOFF.json']
      and requirements['approved_workflow_sha256'] == pins['files']['WORKFLOW.yml']
      and requirements['approved_code_sha256'] == {n:pins['files'][n] for n in SPEC['code_files']})
check('final current control remains disabled and genuinely pending',
      not pins['enabled'] and len(pins['activation_blockers']) == 2
      and json.loads((PACKET/'INDEPENDENT_CONTROL_REVIEW.json').read_text())['status'] == 'PENDING_INDEPENDENT_CONTROL_REVIEW'
      and pins['control_review'] == {'file':'INDEPENDENT_CONTROL_REVIEW.json',
                                     'sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']})
check('original855 input directory was not modified', records(OLD) == base_rows)
reconstructed = copy.deepcopy(old_pins)
check('original full raw config reconstruction', json_bytes(reconstructed) == old_pins_raw)
source_tree = merkle(final_rows)
summary = {'schema': 1, 'status': 'PASS_AUTHOR_STATIC_DATA_ONLY', 'packet_root': SPEC['packet_root'],
    'local_packet': str(PACKET), 'parent': SPEC['parent'], 'packet_tree': source_tree,
    'current_files': len(final_rows), 'current_bytes': sum(r['bytes'] for r in final_rows),
    'pin_count': len(pins['files']), 'immutable_approval_count': len(pins['files'])-1,
    'manifest_rows': len(manifest_rows), 'body_rows': len(body_rows),
    'modified_originals': len(MODIFIED), 'new_packet_paths_vs_original': len(final_rows)-855,
    'checks': CHECKS, 'check_count': len(CHECKS), 'failed': [x for x in CHECKS if not x['passed']],
    'complete_current_files': final_rows, 'required_status': SPEC['required_status'],
    'controller': pin(controller.encode()), 'workflow': pin(workflow.encode()),
    'gate_pins': pin((PACKET/'gate_pins.json').read_bytes()), 'source': pin(source), 'audit': pin(audit),
    'native_body': pin(native.encode()), 'complete_main': pin(main.encode()),
    'groups': {'controller': len(SPEC['controller']['changes']), 'workflow': len(SPEC['workflow']['changes']),
               'config_non_files': len(config_changes)},
    'executed': {'controller':0,'runtime_helpers':0,'Lean':0,'checker':0,'model':0,'provider':0,'refs':0},
    'independent_control_approval': False}
atomic(HERE/'LOCAL_VERIFY.json', json_bytes(summary))
print(json.dumps({k:v for k,v in summary.items() if k not in ['checks','complete_current_files']},
                 ensure_ascii=False))
