"""Read-only intake for one genuinely accepted CanonicalConsumers module.

No compiler, checker, shell, network, staging, or trace synthesis occurs here.
The caller supplies the pinned a886 helper, pinned canonical source policy,
and the already validated legacy67 payload/control (91187280).  The donor's
repaired control/source are separately pinned by the intake configuration.
"""
from __future__ import annotations

from datetime import datetime
import hashlib
import json
import math
from pathlib import Path
import re


MODULE = 'P196.Direct196Nongrowth.ZeroOneZeroPairs.CanonicalConsumers'
CORE = 'P196.Direct196Nongrowth.ZeroOneZeroPairs.CompleteCore'
STATUS = 'STRICT_BUILD_OFFICIAL_SAME_OBJECT_REPLAY_10_IMPORTED_AUDITS_PASS'
CONTROLLER = '2b5b12baf370ee206465fcb3378e9ad1ef2830f56114402ffe87740dfb0a09f3'
LEGACY_CONTROL = '91187280a7aad431c1ac60de32aa1c1bc2af409b2dc5ab33710fe328a23c3ad2'
DEPENDENCIES = 'a0a2145f869bae04f0f2d7adad544e87a5d853d1d2c6c5b7a607a0f751bd0062'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'workers': 1}
IMPORTS = [
    'P196.Direct196History010.Canonical',
    CORE,
    'P196.Direct196Nongrowth.LocalGrammar',
    'P196.Drafts.Agent3TwoHistory.ActualWords',
    'P196.Foundations.Agent1PeriodicZeroNumeric',
]
ENDPOINTS = [
    'Direct196Nongrowth.ZeroOneZeroPairs.canonical_010_first_hit',
    'Direct196Nongrowth.ZeroOneZeroPairs.local_grammar_nonnine_adjacent',
    'Direct196Nongrowth.ZeroOneZeroPairs.actual196_010_nonnine_adjacent',
    'Direct196Nongrowth.ZeroOneZeroPairs.actual196_010_no_eight_eight',
    'Direct196Nongrowth.ZeroOneZeroPairs.CanonicalPadding.mirrored_reset_grammar',
    'Direct196Nongrowth.ZeroOneZeroPairs.CanonicalPadding.padded_target_local_grammar',
    'Direct196Nongrowth.ZeroOneZeroPairs.CanonicalPadding.local_pair_canonical_padding',
    'Direct196Nongrowth.ZeroOneZeroPairs.CanonicalPadding.canonical_padding_first_hit',
    'Direct196Nongrowth.ZeroOneZeroPairs.CanonicalPadding.local_pair_first_hit_three',
    'Direct196Nongrowth.ZeroOneZeroPairs.CanonicalPadding.allowed_pair_first_hit_three',
]
RELATIVE = {n: 'evidence/' + n for n in [
    'ACCEPTED.json', 'control.json', 'tools.json', 'source-review.json',
    'dependency-reuse.json', 'compile.json', 'compile.log', 'replay.json',
    'replay.log', 'audit.json', 'audit.log', 'grouping-map.json',
]}
RELATIVE.update({
    'ImportedAudit.lean': 'ImportedAudit.lean',
    'source': 'work/' + MODULE.replace('.', '/') + '.lean',
    'object': 'work/' + MODULE.replace('.', '/') + '.olean',
})
FATAL = re.compile(r'(?im)(?:^|\n)[^\n]*(?:\berror:|\bfatal error\b|\buncaught exception\b|\bpanic!|\bunsolved goals\b|\bsegmentation fault\b|\bstack overflow\b|\bsorryAx\b|declaration uses .sorry.)')


def _sha(data):
    return hashlib.sha256(data).hexdigest()


def _json(raw):
    def unique(pairs):
        value = {}
        for key, item in pairs:
            if key in value:
                raise ValueError('Duplicate JSON key: ' + key)
            value[key] = item
        return value
    return json.loads(raw, object_pairs_hook=unique)


def validate_canonical10(h, policy, pin, intake_root, legacy_payload, legacy_control):
    """Return (actual receipt, source/object payload entry, retained evidence).

    All pins must already be filled from the actual collector artifact.  In
    particular original_output_root is an independent configuration pin, never
    inferred from a claimed command/cwd in the receipt.  Missing/null pins are
    rejected before any filesystem read.  No acceptance is manufactured.
    """
    require = h.require
    require(isinstance(pin, dict), 'Canonical10 intake pin must be an object')
    require(pin.get('schema') == 'p196-canonical10-accepted-intake-v1', 'Canonical10 intake schema differs')
    require(pin.get('module') == MODULE and pin.get('status') == STATUS, 'Canonical10 fixed target/status differs')
    require(pin.get('imports') == IMPORTS and pin.get('endpoints') == ENDPOINTS, 'Canonical10 exact imports/endpoints differ')
    require('trace' in pin and pin['trace'] is None, 'Canonical10 must not acquire an invented trace')
    for field in ['controller_sha256', 'legacy_control_sha256', 'control_sha256',
                  'source_review_sha256', 'receipt_sha256', 'source_sha256',
                  'object_sha256', 'audit_sha256', 'grouping_sha256', 'dependencies_sha256']:
        value = pin.get(field)
        require(isinstance(value, str) and re.fullmatch(r'[0-9a-f]{64}', value) is not None,
                'Missing actual Canonical10 pin: ' + field)
    require(pin['controller_sha256'] == CONTROLLER and pin['legacy_control_sha256'] == LEGACY_CONTROL,
            'Canonical10 controller/legacy anchor differs')
    require(pin['dependencies_sha256'] == DEPENDENCIES, 'Canonical10 legacy67 manifest differs')
    original = pin.get('original_output_root')
    require(isinstance(original, str) and original and Path(original).is_absolute()
            and '..' not in Path(original).parts and str(Path(original)) == original,
            'Canonical10 original output root must be an actual separately pinned absolute path')
    require(isinstance(pin.get('files'), dict) and set(pin['files']) == set(RELATIVE),
            'Canonical10 exact required artifact file set differs')
    for name, relative in RELATIVE.items():
        entry = pin['files'][name]
        require(isinstance(entry, dict) and set(entry) == {'path', 'sha256', 'bytes'}
                and entry['path'] == relative, 'Canonical10 fixed artifact path differs: ' + name)
        require(isinstance(entry['sha256'], str) and re.fullmatch(r'[0-9a-f]{64}', entry['sha256']) is not None,
                'Missing actual Canonical10 file digest: ' + name)
        require(type(entry['bytes']) is int and entry['bytes'] >= 0,
                'Missing actual Canonical10 file length: ' + name)
        require(name.endswith('.log') or entry['bytes'] > 0, 'Empty required Canonical10 file: ' + name)
    top_bindings = {'ACCEPTED.json': 'receipt_sha256', 'control.json': 'control_sha256',
                    'source-review.json': 'source_review_sha256', 'source': 'source_sha256',
                    'object': 'object_sha256', 'ImportedAudit.lean': 'audit_sha256',
                    'grouping-map.json': 'grouping_sha256'}
    for name, field in top_bindings.items():
        require(pin['files'][name]['sha256'] == pin[field], 'Canonical10 top/file pin disagrees: ' + name)

    root = Path(intake_root).absolute()
    require(root.is_dir() and not any(p.is_symlink() for p in [root, *root.parents]),
            'Canonical10 intake root must be an ordinary restored directory')
    files = {}
    for name, relative in RELATIVE.items():
        entry = pin['files'][name]
        raw = h.exact(root / relative, entry['sha256'])
        require(len(raw) == entry['bytes'], 'Canonical10 actual artifact size differs: ' + name)
        files[name] = raw
    require(not (root / RELATIVE['source']).with_suffix('.trace').exists(),
            'Canonical10 target trace is not part of the accepted isolated gate')
    accepted = _json(files['ACCEPTED.json'])
    control = _json(files['control.json'])
    tools = _json(files['tools.json'])
    review = _json(files['source-review.json'])
    reuse = _json(files['dependency-reuse.json'])
    grouping = _json(files['grouping-map.json'])

    require(accepted['status'] == STATUS and accepted['module'] == control['module'] == MODULE,
            'Canonical10 actual completed acceptance is absent')
    for field in ['source_sha256', 'audit_sha256', 'grouping_sha256']:
        require(accepted[field] == control[field] == pin[field], 'Canonical10 accepted source control binding differs: ' + field)
    require(accepted['object_sha256'] == pin['object_sha256'], 'Canonical10 accepted object differs')
    require(control['imports'] == IMPORTS and accepted['endpoints'] == control['endpoints'] == ENDPOINTS,
            'Canonical10 accepted imports/endpoints differ')
    require(accepted['allowed_axioms'] == sorted(ALLOWED) and set(h.ALLOWED) == ALLOWED,
            'Canonical10 allowed-axiom policy differs')
    require(control['dependencies_sha256'] == legacy_control['dependencies_sha256'] == DEPENDENCIES,
            'Canonical10 accepted old import manifest differs')
    for field in ['toolchain', 'checker_commit', 'runtime', 'compiler_path', 'checker_path', 'limits', 'files']:
        require(control[field] == legacy_control[field], 'Canonical10 protected controller/runtime policy changed: ' + field)
    require(control['limits'] == LIMITS and control['files']['canonical_consumers_gate.py']['sha256'] == CONTROLLER,
            'Canonical10 accepted controller/limits differ')
    require(grouping['source_sha256'] == pin['source_sha256'] and grouping['module'] == MODULE
            and grouping['selected_endpoints'] == ENDPOINTS and grouping['external_imports'] == IMPORTS,
            'Canonical10 accepted grouping binding differs')
    h.validate_source(files['source'], policy, IMPORTS)
    h.validate_source(files['ImportedAudit.lean'], policy, [MODULE])
    audit_lines = [s.strip() for s in files['ImportedAudit.lean'].decode().splitlines() if s.strip()]
    require(audit_lines == ['import ' + MODULE] + ['#print axioms ' + name for name in ENDPOINTS],
            'Canonical10 exact imported audit statements differ')

    require(tools == accepted['tools'], 'Canonical10 tools receipt differs')
    require(tools['controller_sha256'] == CONTROLLER and tools['control_sha256'] == pin['control_sha256']
            and tools['source_review_sha256'] == pin['source_review_sha256'], 'Canonical10 controller/control/review hashes differ')
    require(tools['compiler'] == control['compiler_path'] and tools['checker'] == control['checker_path'],
            'Canonical10 actual compiler/checker paths differ')
    for name, value in legacy_control['runtime']['tool_receipt_pins'].items():
        require(tools[name] == value, 'Canonical10 exact runtime evidence differs: ' + name)
    require(tools['runtime_version_probe_invocations'] == 0, 'Canonical10 unexpected runtime probe')
    allocation = tools.get('allocation_reference')
    require(isinstance(allocation, str) and allocation, 'Canonical10 actual allocation reference missing')
    require(review['status'] == 'PASS_SOURCE_REVIEW' and review['control_sha256'] == pin['control_sha256']
            and review['runner_sha256'] == CONTROLLER and review['source_sha256'] == pin['source_sha256']
            and review['native_processes_launched'] == 0
            and isinstance(review['reviewer'], str) and review['reviewer'], 'Canonical10 independently reviewed packet differs')

    prior_root = Path(original)
    prior_work = prior_root / 'work'
    prior_source = prior_work / (MODULE.replace('.', '/') + '.lean')
    prior_object = prior_source.with_suffix('.olean')
    prior_audit = prior_root / 'ImportedAudit.lean'
    commands = {
        'compile': [tools['compiler'], '-DwarningAsError=true', '-DElab.async=false', '-j1', '-o', str(prior_object), str(prior_source)],
        'replay': [tools['checker'], '-v', MODULE],
        'audit': [tools['compiler'], '-DwarningAsError=true', '-DElab.async=false', '-j1', str(prior_audit)],
    }
    records = accepted['records']
    require(isinstance(records, list) and [r['stage'] for r in records] == ['compile', 'replay', 'audit'],
            'Canonical10 exact three completed phases missing')
    affinities = []
    previous_end = None
    for record in records:
        stage = record['stage']
        require(_json(files[stage + '.json']) == record, 'Canonical10 phase sidecar differs: ' + stage)
        require(record['status'] == 'PASS' and record['exit_code'] == 0 and record['termination_confirmed'] is True,
                'Canonical10 phase did not finish successfully: ' + stage)
        require(not any(name in record for name in ['exception', 'binding_error', 'fatal_log_pattern', 'replay_target_error']),
                'Canonical10 phase contains failure evidence: ' + stage)
        require(record['command'] == commands[stage] and record['cwd'] == record['LEAN_PATH'] == str(prior_work)
                and record['LEAN_SYSROOT'] == str(Path(tools['compiler']).parent.parent)
                and record['LEAN_NUM_THREADS'] == '1' and record['limits'] == LIMITS,
                'Canonical10 actual strict command/environment/limits differ: ' + stage)
        affinity = record['cpu_affinity']
        require(isinstance(affinity, list) and len(affinity) == 1 and type(affinity[0]) is int and affinity[0] >= 0,
                'Canonical10 phase must use exactly one CPU')
        affinities.append(affinity)
        require(record['allocation_reference'] == allocation and record['source_review_sha256'] == pin['source_review_sha256'],
                'Canonical10 phase review/allocation differs')
        require(record['source_sha256'] == pin['source_sha256'] and record['audit_source_sha256'] == pin['audit_sha256']
                and record['object_sha256'] == pin['object_sha256'] and record['object_bytes'] == len(files['object'])
                and record['dependency_reuse_sha256'] == _sha(files['dependency-reuse.json'])
                and record['log_sha256'] == _sha(files[stage + '.log']), 'Canonical10 actual phase byte binding differs: ' + stage)
        if stage == 'compile':
            require('input_object_sha256' not in record, 'Canonical10 strict compile did not start with a fresh object')
        else:
            require(record['input_object_sha256'] == records[0]['object_sha256'] == pin['object_sha256'],
                    'Canonical10 later phase does not consume the exact compiled object: ' + stage)
        require(type(record.get('pid')) is int and record['pid'] > 0, 'Canonical10 actual process receipt missing')
        stamps = []
        for field in ['started_utc', 'spawn_observed_utc', 'ended_utc']:
            value = record.get(field)
            require(isinstance(value, str) and value, 'Canonical10 completed UTC timestamp missing: ' + field)
            parsed = datetime.fromisoformat(value.replace('Z', '+00:00'))
            require(parsed.tzinfo is not None and parsed.utcoffset().total_seconds() == 0,
                    'Canonical10 timestamp must be UTC')
            stamps.append(parsed)
        require(stamps[0] <= stamps[1] <= stamps[2] and (previous_end is None or previous_end <= stamps[0]),
                'Canonical10 actual phase chronology differs')
        previous_end = stamps[2]
        require(type(record['seconds']) in (int, float) and math.isfinite(record['seconds']) and record['seconds'] >= 0,
                'Canonical10 elapsed-time receipt invalid')
        require(FATAL.search(files[stage + '.log'].decode(errors='replace')) is None,
                'Canonical10 fatal diagnostic remains in raw log: ' + stage)
    require(affinities[0] == affinities[1] == affinities[2], 'Canonical10 phase CPU affinity changed')
    require(files['replay.log'].decode().splitlines() == ['replaying ' + MODULE],
            'Canonical10 official replay did not target exactly the new module')
    parsed_axioms = h.parse_axioms(files['audit.log'].decode(), ENDPOINTS)
    require(parsed_axioms == accepted['endpoint_axioms'], 'Canonical10 actual ten imported audit results differ')
    for field, value in {'new_module_compiler_invocations': 1, 'new_module_replays': 1,
                         'imported_audit_invocations': 1, 'old_dependency_compiler_invocations': 0,
                         'old_dependency_replays': 0, 'native_processes_launched': 3}.items():
        require(type(accepted.get(field)) is int and accepted[field] == value, 'Canonical10 actual phase count differs: ' + field)

    require(reuse == accepted['dependency_reuse'] and reuse['status'] == 'EXACT_ACCEPTED_67_MODULE_CLOSURE_REUSED'
            and reuse['manifest_sha256'] == DEPENDENCIES and reuse['module_count'] == len(legacy_payload) == 67
            and set(reuse['modules']) == set(legacy_payload), 'Canonical10 exact legacy67 reuse receipt differs')
    for name, entry in legacy_payload.items():
        row = reuse['modules'][name]
        require(row['source_sha256'] == _sha(entry['source']) and row['object_sha256'] == _sha(entry['object'])
                and row['trace_sha256'] == (_sha(entry['trace']) if 'trace' in entry else None)
                and row['acceptance'] == entry['pin']['acceptance'], 'Canonical10 retained import identity differs: ' + name)
    require(reuse['core_receipt_sha256'] == legacy_control['accepted_core_receipt_sha256']
            and reuse['core_source_sha256'] == legacy_control['accepted_core_source_sha256']
            and reuse['core_object_sha256'] == legacy_control['accepted_core_object_sha256']
            and reuse['core_trace'] is None, 'Canonical10 accepted Core intake changed')
    for field in ['real_directories', 'ordinary_files_only', 'project_import_closure_complete']:
        require(reuse[field] is True, 'Canonical10 dependency staging contract differs: ' + field)
    for field in ['old_dependency_compiler_invocations', 'old_dependency_replays', 'old_proof_credit_reissued']:
        require(type(reuse[field]) is int and reuse[field] == 0, 'Canonical10 duplicate dependency work claimed: ' + field)

    ordinary_pins = {kind: {'storage': 'file', 'path': str(root / RELATIVE[kind]),
                            'sha256': pin[kind + '_sha256'], 'bytes': len(files[kind])}
                     for kind in ['source', 'object']}
    entry_pin = {'module': MODULE, 'imports': list(IMPORTS), 'files': ordinary_pins,
                 'acceptance': {'kind': 'canonical_consumers_isolated', 'receipt_sha256': pin['receipt_sha256'],
                                'controller_sha256': CONTROLLER, 'control_sha256': pin['control_sha256'],
                                'source_review_sha256': pin['source_review_sha256'],
                                'source_sha256': pin['source_sha256'], 'object_sha256': pin['object_sha256'],
                                'audit_sha256': pin['audit_sha256'], 'grouping_sha256': pin['grouping_sha256']}}
    payload_entry = {'source': files['source'], 'object': files['object'], 'files': ordinary_pins, 'pin': entry_pin}
    retained = {name: raw for name, raw in files.items() if name not in {'source', 'object'}}
    return accepted, payload_entry, retained
