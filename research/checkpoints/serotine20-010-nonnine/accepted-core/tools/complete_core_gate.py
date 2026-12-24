#!/usr/bin/env python3
"""One new CompleteCore gate: strict compile, same-object replay, 21 audits.

Uses only existing accepted dependencies. The four grouped owned bodies remain
new proof input; there is deliberately no prior owned-Basic acceptance premise.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
from types import SimpleNamespace

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/755d05633518')
RUNTIME = Path('/workspace/scratch/ffba608bf883/native_runtime')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


def inputs(args):
    directory = Path(__file__).absolute().parent
    raw = args.control.read_bytes()
    if sha(raw) != args.expected_control:
        raise ValueError('CompleteCore control hash mismatch')
    control = json.loads(raw)
    for name, pin in control['files'].items():
        path = directory / name
        if Path(name).name != name or path.is_symlink() or not path.is_file():
            raise ValueError('Expected ordinary pinned control asset: ' + name)
        data = path.read_bytes()
        if sha(data) != pin['sha256'] or len(data) != pin['bytes']:
            raise ValueError('Control asset hash/length mismatch: ' + name)
    h = load_module('complete_core_reviewed_gate_helpers', directory / 'successor_gate.py')
    policy = load_module('complete_core_canonical_source_policy', directory / 'lean_source.py')
    source = h.exact(args.source, control['source_sha256'])
    grouping_raw = h.exact(args.grouping, control['grouping_sha256'])
    grouping = json.loads(grouping_raw)
    audit = h.exact(args.audit, control['audit_sha256'])
    h.require(grouping['module'] == control['module'] and grouping['source_sha256'] == sha(source)
              and grouping['source_bytes'] == len(source), 'Grouping target identity mismatch')
    h.require(grouping['body_order'] == ['Basic', 'Profiles', 'Arithmetic', 'Padding']
              and len(grouping['bodies']) == 4, 'Exactly four owned uncompiled bodies required')
    h.require(grouping['selected_endpoints'] == control['endpoints'] and len(control['endpoints']) == 21
              and len(set(control['endpoints'])) == 21, 'Exactly 21 distinct pinned endpoints required')
    h.require(grouping['external_imports'] == control['imports'], 'Grouped import header mismatch')
    h.validate_source(source, policy, control['imports'])
    h.validate_source(audit, policy, [control['module']])
    h.require([line.strip() for line in audit.decode().splitlines() if line.strip()]
              == ['import ' + control['module']] + ['#print axioms ' + n for n in control['endpoints']],
              'Import-only 21-endpoint audit differs')
    header = source[:grouping['header_bytes']]
    h.require(sha(header) == grouping['header_sha256'], 'Exact grouped header bytes differ')
    originals = {}; pieces = [header]; position = len(header); endpoint_sequence = []
    for body, name in zip(grouping['bodies'], grouping['body_order']):
        pin = control['owned_sources'][name]
        h.require(body['original_module'] == pin['module'] and body['source_sha256'] == pin['sha256'],
                  'Owned body identity mismatch: ' + name)
        original = h.exact(Path(body['source_path']), pin['sha256'])
        h.require(len(original) == body['source_bytes'], 'Owned source length differs')
        start = body['source_body_byte_start']; end = body['source_body_byte_end']
        tail = original[start:end]
        h.require(end == len(original) and sha(tail) == body['body_sha256'] and len(tail) == body['body_bytes'],
                  'Original body slice/hash mismatch')
        h.require(body['complete_body_byte_start'] == position
                  and body['complete_body_byte_end'] == position + len(tail)
                  and source[position:position+len(tail)] == tail, 'Grouped body bytes differ')
        removed = b''.join(t['exact_line'].encode() for t in body['import_transformations'])
        h.require(removed == original[:start], 'Only exact leading import lines may be transformed')
        for change in body['import_transformations']:
            h.require(original[change['source_byte_start']:change['source_byte_end']] == change['exact_line'].encode(),
                      'Import transformation byte range differs')
            h.require(change['exact_line'].strip() == 'import ' + change['module'], 'Non-import transformation rejected')
            if change['action'] == 'removed_intragroup_import':
                h.require(change['module'] in [p['module'] for p in control['owned_sources'].values()],
                          'Removed import was not an owned grouped source')
            else:
                h.require(change['action'] == 'moved_to_deduplicated_header'
                          and change['module'] in control['imports'], 'External import transformation differs')
        originals[name + '.lean.txt'] = original
        pieces.append(tail); position += len(tail); endpoint_sequence.extend(body['selected_endpoints'])
    h.require(b''.join(pieces) == source and position == len(source), 'CompleteCore source is not exact body concatenation')
    h.require(endpoint_sequence == control['endpoints'], 'Body endpoint ordering differs')
    legacy_args = SimpleNamespace(target='Profiles', dependency_root=args.dependency_root,
                                  dependency_evidence=args.dependency_evidence)
    legacy, evidence = h.legacy_inputs(legacy_args, control, policy, {'legacy_modules': control['legacy_modules']})
    original_receipt = h.exact(args.original_receipt, control['original_receipt']['sha256'])
    h.validate_original(original_receipt, control, legacy)
    closure = set(); todo = list(control['imports'])
    while todo:
        name = todo.pop()
        if name in closure:
            continue
        h.require(name in legacy, 'Missing accepted project dependency: ' + name)
        closure.add(name)
        todo.extend(n for n in policy.imports(legacy[name]['source'].decode()) if n.startswith('P196.'))
    h.require(closure == set(legacy) and len(closure) == 6, 'Actual accepted import closure differs from six-module overlay')
    h.validate_runtime(args, control)
    return h, control, raw, source, audit, grouping_raw, originals, legacy, evidence, original_receipt


def prepare(args, data):
    h, control, control_raw, source, audit, grouping, originals, legacy, evidence, original_receipt = data
    work = args.output / 'work'; snapshots = {}; dependencies = {}
    def staged(path, content):
        h.install(path, content); snapshots[str(path)] = sha(content)
    for name, body in legacy.items():
        dependencies[name] = {'source_sha256': sha(body['source']), 'object_sha256': sha(body['object']),
                              'original_acceptance': body['pin']['acceptance']}
        for key, extension in [('source', '.lean'), ('object', '.olean'), ('trace', '.trace')]:
            if key in body:
                staged(work / (name.replace('.', '/') + extension), body[key])
                if key == 'trace':
                    dependencies[name]['trace_sha256'] = sha(body[key])
    source_path = work / (control['module'].replace('.', '/') + '.lean')
    audit_path = args.output / 'ImportedAudit.lean'
    staged(source_path, source); staged(audit_path, audit)
    staged(args.output / 'evidence/grouping-map.json', grouping)
    staged(args.output / 'evidence/control.json', control_raw)
    staged(args.output / 'evidence/original-full-92af-receipt.json', original_receipt)
    for name, content in originals.items():
        staged(args.output / 'evidence/owned-originals' / name, content)
    for name, content in evidence.items():
        staged(args.output / 'evidence/dependency-evidence' / name, content)
    reuse = {'status': 'EXACT_EXISTING_SIX_MODULE_DEPENDENCY_REUSE', 'dependencies': dependencies,
             'manifest_sha256': control['dependency_manifest_sha256'],
             'original_full_receipt': control['original_receipt'],
             'evidence_sha256': {name: sha(content) for name, content in evidence.items()},
             'project_import_closure_complete': True, 'real_directories': True,
             'owned_Basic_prior_acceptance_required': False,
             'owned_body_scope': 'All four owned bodies are new proof input inside CompleteCore.',
             'old_dependency_compiler_invocations': 0, 'old_dependency_replays': 0}
    h.save(args.output / 'evidence/dependency-reuse.json', reuse)
    snapshots[str(args.output / 'evidence/dependency-reuse.json')] = h.digest(args.output / 'evidence/dependency-reuse.json')
    return source_path, audit_path, snapshots, reuse


def execute(args, data, staged):
    h, control = data[:2]; source, audit, snapshots, reuse = staged
    compiler = str(args.compiler.absolute()); checker = str(args.checker.absolute())
    work = args.output / 'work'; obj = source.with_suffix('.olean')
    h.require(not obj.exists(), 'New grouped module object must not preexist')
    env = dict(os.environ, PATH=str(args.compiler.absolute().parent) + os.pathsep + os.environ.get('PATH', ''),
               LEAN_PATH=str(work), LEAN_NUM_THREADS='1')
    h.validate_runtime(args, control)
    process = subprocess.Popen([compiler, '--version'], text=True, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, preexec_fn=h.limits, start_new_session=True)
    h.NATIVE_PROCESSES += 1
    try:
        version = process.communicate(timeout=30)[0].strip()
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL); process.wait()
        raise RuntimeError('Compiler version probe timed out')
    h.require(process.returncode == 0 and 'version 4.19.0,' in version and 'commit 6caaee842e94' in version,
              'Pinned compiler version check failed')
    tools = {'compiler': compiler, 'compiler_sha256': h.digest(args.compiler), 'compiler_version': version,
             'checker': checker, 'checker_sha256': h.digest(args.checker), 'checker_commit': control['checker_commit'],
             'runtime_export_receipt_sha256': h.digest(args.runtime_receipt),
             'runtime_manifest_sha256': control['runtime']['manifest_sha256'],
             'runner_sha256': h.digest(__file__), 'helper_sha256': control['files']['successor_gate.py']['sha256'],
             'control_sha256': args.expected_control}
    h.save(args.output / 'evidence/tools.json', tools)
    records = [h.run_stage('compile', [compiler, '-DwarningAsError=true', '-j1', '-o', str(obj), str(source)],
                           work, args, env, source, obj, audit, snapshots)]
    h.require(obj.is_file(), 'Strict compile did not produce the expected new object')
    object_sha = h.digest(obj)
    records.append(h.run_stage('replay', [checker, '-v', control['module']], work, args, env, source, obj, audit, snapshots))
    records.append(h.run_stage('audit', [compiler, '-DwarningAsError=true', '-j1', str(audit)],
                               work, args, env, source, obj, audit, snapshots))
    parsed = h.parse_axioms((args.output / 'evidence/audit.log').read_text(), control['endpoints'])
    h.require(len(parsed) == 21 and h.digest(obj) == object_sha, 'Final same-object/21-endpoint binding failed')
    h.check_snapshots(snapshots); h.validate_runtime(args, control)
    result = {'status': 'STRICT_BUILD_OFFICIAL_SAME_OBJECT_REPLAY_21_IMPORTED_AUDITS_PASS',
              'module': control['module'], 'source_sha256': h.digest(source), 'object_sha256': object_sha,
              'audit_sha256': h.digest(audit), 'grouping_sha256': control['grouping_sha256'],
              'tools': tools, 'records': records, 'endpoints': control['endpoints'], 'endpoint_axioms': parsed,
              'allowed_axioms': sorted(h.ALLOWED), 'dependency_reuse': reuse,
              'new_module_compiler_invocations': 1, 'new_module_replays': 1, 'imported_audit_invocations': 1,
              'old_dependency_compiler_invocations': 0, 'old_dependency_replays': 0,
              'native_processes_launched': h.NATIVE_PROCESSES,
              'source_publication_status': control['source_publication_status'],
              'scope': 'Only the exact new CompleteCore module and 21 endpoints. Actual is excluded; no P196 verdict or repository-wide gate.'}
    h.save(args.output / 'evidence/ACCEPTED.json', result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--control', type=Path, default=Path(__file__).with_name('complete_core_control.json'))
    parser.add_argument('--expected-control', required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--prepare-only', action='store_true')
    parser.add_argument('--source', type=Path, default=ROOT/'work/P196/Direct196Nongrowth/ZeroOneZeroPairs/CompleteCore.lean')
    parser.add_argument('--grouping', type=Path, default=ROOT/'evidence/complete-core/grouping-map.json')
    parser.add_argument('--audit', type=Path, default=ROOT/'evidence/complete-core/ImportedAudit.lean.txt')
    parser.add_argument('--dependency-root', type=Path, default=ROOT/'profile_dependencies')
    parser.add_argument('--dependency-evidence', type=Path, default=ROOT/'evidence/profile_dependency_reuse')
    parser.add_argument('--original-receipt', type=Path, default=Path('/workspace/scratch/e2a3b61ec171/p196-followup/docs/audit/active_full_92af_verification.json'))
    parser.add_argument('--compiler', type=Path, default=RUNTIME/'runtime/toolchain/bin/lean')
    parser.add_argument('--checker', type=Path, default=RUNTIME/'runtime/checker/.lake/build/bin/lean4checker')
    parser.add_argument('--runtime-receipt', type=Path, default=RUNTIME/'export_evidence/export_receipt.json')
    args = parser.parse_args(); args.output = args.output.absolute(); writable = False; h = None
    try:
        if args.output.parent != Path('/tmp') or not args.output.name.startswith('p196-r20-'):
            raise ValueError('Fresh private /tmp/p196-r20-* output required')
        if any(p.is_symlink() for p in [args.output, *args.output.parents]):
            raise ValueError('Output symlink rejected')
        if args.output.exists() and (not args.output.is_dir() or any(args.output.iterdir())):
            raise ValueError('Output directory must be empty')
        args.output.mkdir(mode=0o700, exist_ok=True); args.output.chmod(0o700); writable = True
        data = inputs(args); h = data[0]; staged = prepare(args, data)
        if args.prepare_only:
            result = {'status': 'PREPARED_ONLY_NO_PROOF_EXECUTION', 'module': data[1]['module'],
                      'source_sha256': h.digest(staged[0]), 'audit_sha256': h.digest(staged[1]),
                      'grouping_sha256': data[1]['grouping_sha256'], 'dependency_reuse': staged[3],
                      'native_processes_launched': 0, 'compiler_invocations': 0, 'replay_invocations': 0,
                      'scope': 'Preparation only; no mathematical acceptance.'}
        else:
            result = execute(args, data, staged)
        h.save(args.output/'gate-result.json', result)
        print(json.dumps({'status': result['status'], 'output': str(args.output)}, sort_keys=True))
        return 0
    except Exception as error:
        result = {'status': 'FAIL', 'error': type(error).__name__ + ': ' + str(error),
                  'native_processes_launched': h.NATIVE_PROCESSES if h else 0,
                  'scope': 'Failure, pending, or incomplete execution gives no mathematical acceptance.'}
        if writable:
            (args.output/'gate-result.json').write_text(json.dumps(result, indent=2)+'\n')
        print(json.dumps(result, sort_keys=True), file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
