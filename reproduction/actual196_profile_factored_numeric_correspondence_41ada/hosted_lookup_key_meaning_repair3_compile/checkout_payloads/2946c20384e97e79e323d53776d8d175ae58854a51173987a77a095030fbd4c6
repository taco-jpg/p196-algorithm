#!/usr/bin/env python3
"""Authorize only the first same-object Compact replay after the retained scope failure."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
ORIGINAL = ROOT / 'profile_compact_transition_separator/repair1_verification'
RECOVERY = ROOT / 'profile_compact_transition_separator/official_recovery1'
STAGE = ORIGINAL / 'stages/00_ProfileCompactTransitionSeparator'
GATE = STAGE / 'official_gate'
ORIGINAL_GUARD_SHA = 'accc704e23c01e84f5349871308235052885755cc6127948cec72274bafdbcbf'
ORIGINAL_WRAPPER_SHA = 'd2f62f2cd49cc2199b18fae37306fd13e2cc3bac52fd6a9f3759bc913907efa2'
ORIGINAL_PLAN_SHA = '77553dc08ec12ef1a9eec26cda19f4b8430dc3c453603ad1ce57deca54a6f490'
ORIGINAL_AUTHORIZATION_SHA = '490a8046dc40d433c097ec5eb17847df16843d06a547678de558c23c67932f79'
SOURCE_SHA = '2be3a1042e72b0680d4ec9cafa1934b4bf70873a96dd33f4785d893bae6bea76'
OBJECT_SHA = '3a5b1444ceb2268b59c54b358354f1f8f6f88dde8a3852ddc687338556fd6ddd'
COMPILE_RECEIPT_SHA = '61ff6dc3da0975f51fcb35139109b21e48983839cec5ab13ef42bf6dd945ab8b'
PRIMARY_SHA = '9a58e3806f6cb977c08846313f8785da871e21608bfb9cecc386195f3bf704f1'
HELPER_SHA = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'
_accepted_original_guard = None

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def checked(path, pin, size=None):
    need(path.is_file() and not path.is_symlink(), 'Regular pinned recovery input')
    need(type(pin) is str and re.fullmatch('[0-9a-f]{64}', pin) is not None, 'Actual exact digest')
    need(size is None or (type(size) is int and path.stat().st_size == size), 'Exact original size')
    need(sha(path) == pin, 'Exact recovery input bytes')
    return path

def read(path, pin=None, size=None):
    if pin is not None:
        checked(path, pin, size)
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'Duplicate metadata key')
            result[key] = value
        return result
    return json.loads(path.read_bytes(), object_pairs_hook=pairs)

def exact(left, right, message):
    canonical = lambda x: json.dumps(x, sort_keys=True, separators=(',', ':'), ensure_ascii=False)
    need(canonical(left) == canonical(right), message)

def relative(name):
    p = Path(name)
    need(type(name) is str and not p.is_absolute() and p.parts and '..' not in p.parts and
         '\\' not in name and p.as_posix() == name, 'Canonical recovery package path')
    return p

def select(value, keys):
    need(type(keys) is list and keys and all(type(k) is str for k in keys), 'Explicit existing acceptance selector')
    for key in keys:
        need(type(value) is dict and key in value, 'Actual acceptance field exists')
        value = value[key]
    return value

def compiled_acceptance(package, plan):
    bound = plan['original_compile_acceptance']
    need(type(bound) is dict and bound['status'] == 'PASS_PROFILE_COMPACT_TRANSITION_SEPARATOR_ORIGINAL_STRICT_COMPILE',
         'Genuine independent compiled-only acceptance must be bound')
    acceptance = read(package / relative(bound['path']), bound['sha256'], bound['bytes'])
    expected = {'status': bound['status'], 'primary_sha256': PRIMARY_SHA,
                'source_sha256': SOURCE_SHA, 'object_sha256': OBJECT_SHA,
                'compile_receipt_sha256': COMPILE_RECEIPT_SHA}
    need(set(bound['selectors']) == set(expected), 'Exact five independent acceptance roles')
    for role, value in expected.items():
        exact(select(acceptance, bound['selectors'][role]), value, 'Actual compiled-only acceptance: ' + role)
    primary = read(RECOVERY / 'original_evidence/verification.json', PRIMARY_SHA, 413400)
    need(primary['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         primary['official_status'] == 'ORIGINAL_PREFLIGHT_FAILED_BEFORE_FIRST_KERNEL_REPLAY' and
         primary['module_count'] == 1 and primary['endpoint_count'] == 2 and
         primary['accepted_import_module_count'] == 84 and primary['complete_target_closure'] == 85 and
         primary['fresh_kernel_replays'] == primary['fresh_endpoint_audits'] == 0 and
         primary['full_kernel_acceptance'] is False and primary['source_recompile'] is False,
         'Original strict success remains distinct from pending official verification')
    row = primary['modules'][0]
    need(len(primary['modules']) == 1 and row['module'] == MODULE and
         row['source_sha256'] == SOURCE_SHA and row['object_sha256'] == OBJECT_SHA and
         row['object_bytes'] == 72152 and row['compile_receipt_sha256'] == COMPILE_RECEIPT_SHA and
         row['compile_protected_entries'] == 1710 and row['protected_inputs_unchanged'] is True,
         'Same original successful source, object, and strict receipt')
    return bound

def recovery_authority():
    package = RECOVERY / 'prepared_source'
    context = read(RECOVERY / 'execution_context.json')
    plan = read(package / 'plan.json', context['plan_sha256'])
    review = read(package / 'execution_review.json', context['execution_review_sha256'])
    manifest = read(package / 'source_manifest.json', context['source_manifest_sha256'])
    dispatch = read(package / 'dispatch.json', context['dispatch_sha256'])
    need(plan['schema'] == 'p196-compact-same-object-official-recovery-plan-v1' and
         plan['status'] == 'BOUND_ORIGINAL_COMPILED_ACCEPTANCE_PENDING_ROOT_ACTIVATION',
         'Only an actually bound official-only recovery')
    need(context['status'] == 'EXACT_REVIEWED_COMPACT_OFFICIAL_ONLY_RECOVERY_CONTEXT' and
         context['compile_calls'] == context['official_helper_calls'] == context['old_proof_replays'] == 0,
         'Actual fresh recovery preflight context')
    need(review['status'] == 'PASS_COMPACT_SAME_OBJECT_RECOVERY_EXECUTION_BOUNDARY' and
         review['reviewed_commit'] == dispatch['expected_parent'] and
         review['same_object_only'] is True and review['compile_calls_allowed'] == 0 and
         review['official_helper_calls_allowed'] == 1 and review['fresh_endpoint_audits'] == 2 and
         review['old_proof_replays_allowed'] == review['native_queries_allowed'] == 0,
         'Fresh independent authority for only the pending original same-object replay')
    for key, value in context['bindings'].items():
        exact(review[key], value, 'Independent recovery source binding: ' + key)
        exact(dispatch[key], value, 'Exact recovery dispatch binding: ' + key)
    need(context['bindings']['recovery_guard_sha256'] == sha(Path(__file__)) and
         context['bindings']['wrapper_sha256'] == sha(package / 'run_first_replay.py') and
         context['bindings']['original_plan_sha256'] == ORIGINAL_PLAN_SHA and
         context['bindings']['original_compile_receipt_sha256'] == COMPILE_RECEIPT_SHA and
         context['bindings']['original_object_sha256'] == OBJECT_SHA,
         'Exact current recovery guard and corrected wrapper, preserving the original plan and object')
    need(type(manifest['files']) is list and len(manifest['files']) ==
         len({r['path'] for r in manifest['files']}), 'Unique frozen recovery sources')
    for row in manifest['files']:
        checked(package / relative(row['path']), row['sha256'], row['bytes'])
    bound = compiled_acceptance(package, plan)
    need(context['bindings']['original_compile_acceptance_sha256'] == bound['sha256'],
         'Fresh independent boundary uses the actual original compiled-only acceptance')
    return package, plan, context

def original_guard():
    global _accepted_original_guard
    if _accepted_original_guard is None:
        path = checked(ORIGINAL / 'prepared_source/batch_binding.py', ORIGINAL_GUARD_SHA, 33084)
        spec = importlib.util.spec_from_file_location('p196_preserved_compact_original_binding', path)
        result = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(result)
        _accepted_original_guard = result
    return _accepted_original_guard

def authority():
    return original_guard().authority()

def extend_original_scope(inherited, index):
    return original_guard().extend_original_scope(inherited, index)

def check_official(*args):
    return original_guard().check_official(*args)

def require_official_authorization(index, stage_plan, wrapper):
    package, recovery, observed = recovery_authority()
    need(type(index) is int and index == 0 and wrapper == package / 'run_first_replay.py',
         'Only the isolated corrected Compact wrapper')
    original_wrapper = checked(GATE / 'run_first_replay.py', ORIGINAL_WRAPPER_SHA, 25879)
    checked(GATE / 'plan.json', ORIGINAL_PLAN_SHA, 431047)
    checked(GATE / 'batch_stage_authorization.json', ORIGINAL_AUTHORIZATION_SHA, 752)
    # Preserve every original authorization, accepted import, and compile-protection check.
    original_guard().require_official_authorization(index, stage_plan, original_wrapper)
    raw = original_wrapper.read_text()
    replacements = [
        ("plan['source_packet_subdirectory'] == 'reproduction/actual196_separator_followup_41ada/hosted_fixed_batch'",
         "plan['source_packet_subdirectory'] == 'reproduction/actual196_profile_compact_transition_separator_41ada/hosted_repair1_verification'"),
        ("path = ROOT / 'profile_compact_transition_separator/repair1_verification/prepared_source/batch_binding.py'",
         "path = ROOT / 'profile_compact_transition_separator/official_recovery1/prepared_source/recovery_binding.py'"),
        ("BATCH_BINDING_GUARD_SHA = '" + ORIGINAL_GUARD_SHA + "'",
         "BATCH_BINDING_GUARD_SHA = '" + sha(Path(__file__)) + "'"),
    ]
    for before, after in replacements:
        need(raw.count(before) == 1, 'Exactly one declared wrapper correction')
        raw = raw.replace(before, after)
    need(wrapper.read_text() == raw, 'Only the three independently reviewed literal corrections')
    exact(stage_plan, read(GATE / 'plan.json'), 'Original strict plan bytes remain authoritative')
    need(stage_plan['modules'][0]['module'] == MODULE and
         stage_plan['modules'][0]['source_sha256'] == SOURCE_SHA and
         stage_plan['modules'][0]['object_sha256'] == OBJECT_SHA and
         stage_plan['modules'][0]['compile_receipt_sha256'] == COMPILE_RECEIPT_SHA and
         len(stage_plan['accepted_module_pins']) == 84 and
         len(stage_plan['closures']['ProfileCompactTransitionSeparator']) == 85,
         'No new compile, import, target, or object in the recovery')
    return True
