#!/usr/bin/env python3
"""Package exact research sources and available objects, including after a failed gate.

This exports evidence and recovery material; it does not verify Lean or promote
unselected cached objects to verified results. Missing/unfinished objects remain
explicit in manifest.json. Run from the repository root, for example:

python3 -B calculation/x07_adaptive_collision/package_dependency_artifact.py \
  --project X07AdaptiveZeros --report "$RUNNER_TEMP/x07.json" \
  --output "$RUNNER_TEMP/x07-dependency-closure"
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_sha256(path: Path) -> str:
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path.cwd())
    parser.add_argument('--project', default='X07AdaptiveZeros')
    parser.add_argument('--report', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    repo = args.repo.resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise SystemExit('Output directory must be empty; refusing to mix artifacts.')

    commit_result = subprocess.run(
        ['git', '-C', str(repo), 'rev-parse', 'HEAD'], capture_output=True, text=True)
    source_commit = commit_result.stdout.strip() if commit_result.returncode == 0 else None
    toolchain_path = repo / 'lean/lean-toolchain'
    toolchain_bytes = toolchain_path.read_bytes()
    toolchain = toolchain_bytes.decode().strip()

    registry_path = repo / 'lean/registry.d' / (args.project + '.json')
    if registry_path.exists():
        registry_bytes = registry_path.read_bytes()
        project = json.loads(registry_bytes)[args.project]
    else:
        registry_path = repo / 'lean/registry.json'
        registry_bytes = registry_path.read_bytes()
        project = json.loads(registry_bytes)['projects'][args.project]
    roots = sorted(set(project['modules']) | set(project.get('roots', [])))
    if not roots:
        raise SystemExit('Registered project has no modules or roots.')

    report: dict = {}
    report_sha256 = None
    report_error = None
    if args.report is not None and args.report.is_file():
        raw_report = args.report.read_bytes()
        report_sha256 = sha256_bytes(raw_report)
        (output / 'verification.json').write_bytes(raw_report)
        try:
            report = json.loads(raw_report)
            if not isinstance(report, dict):
                raise ValueError('Report is not a JSON object')
        except (ValueError, UnicodeError) as exc:
            report = {}
            report_error = str(exc)

    report_matches_commit = bool(source_commit and report.get('source_commit') == source_commit)
    report_matches_toolchain = report.get('toolchain') == toolchain if report else None
    if not report:
        gate_status = 'report_invalid' if report_error else 'report_missing'
    elif not report_matches_commit:
        gate_status = 'report_commit_mismatch'
    elif report_matches_toolchain is not True:
        gate_status = 'report_toolchain_mismatch'
    else:
        gate_status = report.get('status', 'status_missing')

    source_parser_path = repo / 'tools/lean_source.py'
    spec = importlib.util.spec_from_file_location('p196_artifact_source_parser', source_parser_path)
    assert spec is not None and spec.loader is not None
    source_parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(source_parser)

    source_hashes = report.get('source_modules_sha256', {})
    selected = set(report.get('requested_build_modules', []))
    replay = report.get('phases', {}).get('kernel_replay', {})
    accepted_keys = replay.get('accepted_module_keys', {})
    visited: set[str] = set()
    records: list[dict] = []
    missing_sources: list[str] = []
    missing_objects: list[str] = []

    def module_path(module: str) -> Path:
        parts = module.split('.')
        if not module.startswith('P196.') or any(
                not part or '/' in part or '\\' in part for part in parts):
            raise ValueError('Invalid P196 module name: ' + module)
        return Path(*parts)

    def copy_file(source: Path, relative: Path) -> dict:
        destination = output / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        digest = hashlib.sha256()
        size = 0
        with source.open('rb') as incoming, destination.open('wb') as outgoing:
            for chunk in iter(lambda: incoming.read(1024 * 1024), b''):
                outgoing.write(chunk)
                digest.update(chunk)
                size += len(chunk)
        return {'path': relative.as_posix(), 'sha256': digest.hexdigest(), 'bytes': size}

    def visit(module: str) -> None:
        if module in visited:
            return
        visited.add(module)
        relative = Path('lean') / module_path(module).with_suffix('.lean')
        source = repo / relative
        record = {'module': module, 'imports': [], 'files': [],
                  'selected_by_report': module in selected,
                  'source_sha256': None, 'olean_sha256': None,
                  'verification_status': 'source_missing',
                  'fresh_replay_status': 'not_claimed'}
        if not source.is_file():
            missing_sources.append(module)
            missing_objects.append(module)
            record['object_status'] = 'not_exported_source_missing'
            records.append(record)
            return

        source_record = copy_file(source, relative)
        record['source_sha256'] = source_record['sha256']
        record['files'].append(source_record)
        expected_hash = source_hashes.get(module)
        source_matches_report = (source_record['sha256'] == expected_hash
                                 if expected_hash is not None else None)
        record['source_matches_report'] = source_matches_report
        packaged_source = output / relative
        dependencies = [name for name in source_parser.imports(
            source_parser.strip(packaged_source.read_text())) if name.startswith('P196.')]
        record['imports'] = dependencies
        for dependency in dependencies:
            visit(dependency)

        object_stem = repo / 'lean/.lake/build/lib/lean' / module_path(module)
        object_path = object_stem.with_suffix('.olean')
        if not object_path.is_file():
            missing_objects.append(module)
            record['object_status'] = 'missing'
            record['verification_status'] = 'object_missing'
            records.append(record)
            return

        object_record = copy_file(object_path, relative.with_suffix('.olean'))
        record['files'].append(object_record)
        record['olean_sha256'] = object_record['sha256']
        record['object_status'] = 'present'
        trace_path = object_stem.with_suffix('.trace')
        if trace_path.is_file():
            record['files'].append(copy_file(trace_path, relative.with_suffix('.trace')))

        # Reproduce the unchanged verifier's acceptance-key formula from the
        # exact exported bytes. An acceptance is not automatically a fresh replay.
        key = hashlib.sha256(toolchain.encode())
        with (output / relative.with_suffix('.olean')).open('rb') as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                key.update(chunk)
        exported_trace = output / relative.with_suffix('.trace')
        if exported_trace.is_file():
            key.update(exported_trace.read_bytes())
        computed_key = key.hexdigest()
        record['computed_kernel_key'] = computed_key
        record['reported_kernel_key'] = accepted_keys.get(module)
        current_acceptance = bool(
            report_matches_commit and report_matches_toolchain
            and source_matches_report is True and module in selected
            and accepted_keys.get(module) == computed_key)
        record['current_gate_kernel_acceptance'] = current_acceptance
        if current_acceptance:
            record['verification_status'] = 'current_gate_kernel_acceptance_recorded'
            if (replay.get('status') == 'passed' and replay.get('accepted_unchanged_count') == 0
                    and replay.get('requested_replay_count') == replay.get('module_count')
                    and replay.get('incomplete_count') == 0):
                record['fresh_replay_status'] = 'current_gate_fresh_replay_passed'
            else:
                record['fresh_replay_status'] = 'not_individually_recorded'
        elif source_matches_report is False:
            record['verification_status'] = 'present_source_differs_from_report'
        elif not report_matches_commit or report_matches_toolchain is not True:
            record['verification_status'] = 'present_without_matching_current_gate'
        elif module not in selected:
            record['verification_status'] = 'present_unselected_cache_object'
        else:
            record['verification_status'] = 'present_selected_no_kernel_acceptance_recorded'
        records.append(record)

    for module in roots:
        visit(module)

    (output / 'lean').mkdir(exist_ok=True)
    (output / 'lean/lean-toolchain').write_bytes(toolchain_bytes)
    (output / 'project.registry.json').write_bytes(registry_bytes)
    manifest = {
        'schema': 1, 'project': args.project, 'source_commit': source_commit,
        'github_sha': os.environ.get('GITHUB_SHA'),
        'run_id': os.environ.get('GITHUB_RUN_ID'), 'run_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
        'toolchain': toolchain, 'toolchain_file_sha256': sha256_bytes(toolchain_bytes),
        'compiler_version_from_report': report.get('compiler_version'),
        'gate_status': gate_status, 'reported_gate_status': report.get('status'),
        'report_source_commit': report.get('source_commit'),
        'report_matches_checkout': report_matches_commit,
        'report_matches_toolchain': report_matches_toolchain,
        'report_sha256': report_sha256, 'report_parse_error': report_error,
        'verification_script_sha256': file_sha256(repo / 'tools/verify.py'),
        'source_parser_sha256': file_sha256(source_parser_path),
        'registry_file_sha256': sha256_bytes(registry_bytes),
        'roots': roots, 'module_count': len(records),
        'missing_sources': missing_sources, 'missing_objects': missing_objects,
        'source_closure_complete': not missing_sources,
        'object_closure_complete': not missing_sources and not missing_objects,
        'modules': records,
        'scope': ('Recovery material, not an additional verification result. Unselected cache objects '
                  'are not claimed verified or freshly replayed. A failed/incomplete gate remains so. '
                  'Reuse requires matching source bytes, toolchain and dependency closure.'),
    }
    write_json(output / 'manifest.json', manifest)
    print(json.dumps({
        'output': str(output), 'source_commit': source_commit, 'gate_status': gate_status,
        'modules': len(records), 'missing_sources': missing_sources, 'missing_objects': missing_objects,
        'exported_bytes': sum(p.stat().st_size for p in output.rglob('*') if p.is_file()),
    }, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
