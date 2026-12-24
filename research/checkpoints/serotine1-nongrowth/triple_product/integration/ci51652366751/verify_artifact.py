"""Offline verification of existing CI evidence. Never invokes Lean or a workflow."""

import argparse
import hashlib
import json
from pathlib import Path
import zipfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--archive', type=Path, default=Path('/tmp/p196-r1-ci-51652366751/original-artifact.zip'))
    p.add_argument('--extracted', type=Path, default=Path('/tmp/p196-r1-ci-51652366751/artifact'))
    p.add_argument('--intake', type=Path, default=Path('/workspace/scratch/07e75ec900ea/triple_product/intake.json'))
    p.add_argument('--output', type=Path, default=Path(__file__).with_name('independent_acceptance_review.json'))
    args = p.parse_args()
    archive_hash = sha(args.archive.read_bytes())
    assert archive_hash == '5c4010737920303137f7a4f8567670c246af5acffda39f008ec9db3cc7dc9e3c'
    assert sha(args.intake.read_bytes()) == '5871ac373c847abc5ea5d022ee6da23fb73954a42ff316661c470dc8cfc89a5e'
    intake = json.loads(args.intake.read_text())
    checkpoint = 'research/checkpoints/serotine1-nongrowth/triple_product/'
    source_commit = '43a57dce326e4b088564bf00740f4cee1aa8398e'
    base = 'c8cf42b01cf6f21ff19028106d30c2d104460b4f'
    allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
    module_bindings = {}
    dependency_bindings = {}

    with zipfile.ZipFile(args.archive) as z:
        names = z.namelist()
        assert len(names) == len(set(names)) == 152
        assert all(not n.startswith('/') and '..' not in Path(n).parts for n in names)
        assert z.testzip() is None
        binding_bytes = z.read('artifact-bindings.json')
        binding = json.loads(binding_bytes)
        assert binding['source_commit'] == source_commit
        assert binding['run_id'] == '51652366751' and binding['run_attempt'] == '1'
        assert set(names) == set(binding['files']) | {'artifact-bindings.json'}
        assert binding['missing'] == ['lean/lakefile.lean']
        assert 'lean/lakefile.lean' not in names and 'lean/lakefile.toml' in names
        for name, row in binding['files'].items():
            body = z.read(name)
            assert sha(body) == row['sha256'] and len(body) == row['bytes'], name
        extracted_names = {str(f.relative_to(args.extracted)) for f in args.extracted.rglob('*') if f.is_file()}
        assert extracted_names == set(names)
        for name in names:
            assert (args.extracted / name).read_bytes() == z.read(name), name

        candidate_bytes = z.read(checkpoint + 'canonical_candidate.zip')
        assert sha(candidate_bytes) == 'df89a3760d3088b4090e86a2777a63dea4f06b7005882037ec03e02b52085933'
        import io
        with zipfile.ZipFile(io.BytesIO(candidate_bytes)) as candidate:
            manifest_bytes = candidate.read('candidate-inputs.json')
            assert manifest_bytes == z.read(checkpoint + 'canonical_candidate_inputs.json')
            manifest = json.loads(manifest_bytes)
            for name, row in manifest['files'].items():
                body = z.read(name)
                assert body == candidate.read(name)
                assert sha(body) == row['sha256'] and len(body) == row['bytes']

        report_bytes = z.read('r1-direct196-verification.json')
        report = json.loads(report_bytes)
        log_bytes = z.read('r1-direct196-verification.log')
        log = log_bytes.decode()
        assert report['status'] == 'passed' and report['errors'] == []
        assert report['source_commit'] == source_commit and report['base'] == base
        assert report['mode'] == 'changed'
        assert report['toolchain'] == z.read('lean/lean-toolchain').decode().strip() == 'leanprover/lean4:v4.19.0'
        assert report['compiler_version'] == 'Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)'
        assert set(report['allowed_axioms']) == allowed_axioms
        modules = set(manifest['source_pins'])
        assert len(modules) == 11 and set(report['requested_build_modules']) == modules
        assert report['requested_audit_projects'] == ['Direct196Nongrowth']
        for phase in report['phases'].values():
            assert phase['status'] == 'passed' and not phase.get('errors', [])
        assert report['phases']['build']['returncode'] == 0
        assert report['phases']['build']['selected_module_count'] == 11
        replay = report['phases']['kernel_replay']
        assert replay['module_count'] == replay['requested_replay_count'] == 11
        assert replay['accepted_unchanged_count'] == replay['incomplete_count'] == 0
        assert replay['batch_size'] == report['kernel_replay_batch_size'] == 1
        assert set(replay['accepted_module_keys']) == modules
        ledger = json.loads(z.read('lean/.lake/kernel-replay-ok.json'))
        assert set(ledger) == modules

        for module, row in manifest['source_pins'].items():
            source = z.read(row['path'])
            stem = 'lean/.lake/build/lib/lean/' + module.replace('.', '/')
            obj, trace = z.read(stem + '.olean'), z.read(stem + '.trace')
            assert sha(source) == row['sha256'] == report['source_modules_sha256'][module]
            key = sha(report['toolchain'].encode() + obj + trace)
            assert key == replay['accepted_module_keys'][module] == ledger[module]
            module_bindings[module] = {
                'source_sha256': sha(source), 'source_bytes': len(source),
                'object_sha256': sha(obj), 'object_bytes': len(obj),
                'trace_sha256': sha(trace), 'trace_bytes': len(trace),
                'original_report_and_ledger_key': key,
            }

        registry = json.loads(z.read('lean/registry.d/Direct196Nongrowth.json'))['Direct196Nongrowth']
        endpoints = registry['endpoints']
        assert len(endpoints) == len(set(endpoints)) == 46
        assert set(registry['endpoint_modules']) == set(endpoints)
        assert set(registry['endpoint_modules'].values()) == modules
        audit = report['endpoint_audits']['Direct196Nongrowth']
        assert set(report['endpoint_audits']) == {'Direct196Nongrowth'}
        assert audit['requested'] == endpoints
        assert set(audit['observed_axioms']) == set(endpoints)
        assert report['phases']['axioms']['endpoint_entries_checked'] == 46
        for endpoint, axioms in audit['observed_axioms'].items():
            assert len(axioms) == len(set(axioms)) and set(axioms) <= allowed_axioms, endpoint

        original_reports = {}
        for name in ('receipts/upstream/active_full_92af_verification.json', 'receipts/r10/official-report.json'):
            receipt = intake['preserved_receipts'][name]
            raw = Path(receipt['preserved_path']).read_bytes()
            assert sha(raw) == receipt['sha256']
            original_reports[name] = json.loads(raw)
            assert original_reports[name]['status'] == 'passed'
        for module in manifest['upstream_existing_dependencies']:
            old = intake['modules'][module]
            relative = module.replace('.', '/')
            source = z.read('lean/' + relative + '.lean')
            stem = 'lean/.lake/build/lib/lean/' + relative
            obj, trace = z.read(stem + '.olean'), z.read(stem + '.trace')
            assert sha(source) == old['source_sha256'] == report['source_modules_sha256'][module]
            assert sha(obj) == old['object_sha256']
            key = sha(report['toolchain'].encode() + obj + trace)
            assert key == old['acceptance']['original_accepted_module_key']
            original_report_name = ('receipts/r10/official-report.json' if module.startswith('P196.Actual196NongrowthAdjacency.')
                                    else 'receipts/upstream/active_full_92af_verification.json')
            assert key == original_reports[original_report_name]['phases']['kernel_replay']['accepted_module_keys'][module]
            assert original_reports[original_report_name]['source_modules_sha256'][module] == sha(source)
            assert module not in ledger
            dependency_bindings[module] = {
                'source_sha256': sha(source), 'object_sha256': sha(obj),
                'trace_sha256': sha(trace), 'original_accepted_key': key,
                'existing_acceptance_report': original_report_name,
                'existing_report_sha256': intake['preserved_receipts'][original_report_name]['sha256'],
                'not_selected_for_new_replay': True, 'absent_from_new_selected_module_ledger': True,
            }
        assert len(dependency_bindings) == 6

        control_pins = {
            'tools/verify.py': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
            'tools/lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764',
            '.github/workflows/research-r1-direct196-verify.yml': '235b4010271dc141065682684ba35174825b895aa67877c234cf20f61dcc44bc',
            checkpoint + 'hosted_preflight.py': '1c0aaa9df00742fc42fb3e5725c04ff4e97304052a952c0cb7a972509f3aca60',
            checkpoint + 'collect_hosted_evidence.py': 'ad74f8ef214d9ef075e007a065b91babba3163d28c998b876309f9f87745a22d',
        }
        for name, digest in control_pins.items():
            assert sha(z.read(name)) == digest, name
        assert report['verification_script_sha256'] == control_pins['tools/verify.py']
        assert report['verification_support_sha256']['lean_source.py'] == control_pins['tools/lean_source.py']
        workflow = z.read('.github/workflows/research-r1-direct196-verify.yml').decode()
        command = 'timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT" --report-json "$RUNNER_TEMP/r1-direct196-verification.json" 2>&1 | tee "$RUNNER_TEMP/r1-direct196-verification.log"'
        assert command in workflow and 'BASE_COMMIT: ' + base in workflow
        assert '[changed] against ' + base + ': 11 new/changed Lean file(s), 0 removed module(s); building 11 module(s); auditing 1 project(s)' in log
        assert '[kernel replay] 11 module(s); 0 unchanged since lean4checker last accepted them; 11 to re-check' in log
        assert '[axioms] 46 endpoints checked' in log
        assert log.rstrip().endswith('ALL CHECKS PASSED (changed files only, against ' + base + ')')

        review = {
            'schema': 'p196-ci51652366751-independent-artifact-acceptance-review-v1',
            'verdict': 'PASS_EXACT_SOURCES_SAME_OBJECT_KERNEL_ACCEPTANCE_AND_46_IMPORTED_ENDPOINT_AUDITS',
            'reviewer': '/root/cap_obligation_audit',
            'source_commit': source_commit, 'base': base,
            'run_id': 51652366751, 'run_attempt': 1, 'artifact_id': 17794578786,
            'original_archive': {'path': str(args.archive), 'sha256': archive_hash, 'bytes': args.archive.stat().st_size, 'members': len(names)},
            'artifact_bindings_sha256': sha(binding_bytes),
            'bound_files_verified': len(binding['files']),
            'all_extracted_files_match_archive': True,
            'only_missing_file': 'lean/lakefile.lean (this repository uses the present lean/lakefile.toml)',
            'frozen_candidate_sha256': sha(candidate_bytes),
            'original_report_sha256': sha(report_bytes),
            'original_log_sha256': sha(log_bytes),
            'original_report_status': report['status'],
            'toolchain': report['toolchain'], 'compiler_version': report['compiler_version'],
            'original_native_gate': {'build_exit_code': 0, 'selected_modules': 11, 'fresh_kernel_replays': 11, 'incomplete_replays': 0, 'audited_projects': ['Direct196Nongrowth'], 'audited_distinct_endpoints': 46, 'errors': []},
            'command_from_original_copied_workflow': command,
            'command_provenance': 'Exact reviewed workflow bytes, original changed-scope verifier report, and original matching verifier log. No new command execution.',
            'canonical_control_pins': control_pins,
            'module_bindings': module_bindings,
            'endpoint_modules': registry['endpoint_modules'],
            'observed_endpoint_axioms': audit['observed_axioms'],
            'allowed_axioms': sorted(allowed_axioms),
            'inherited_dependency_bindings': dependency_bindings,
            'ledger_scope_note': 'The original CI ledger contains exactly the eleven freshly checked selected modules. The six imported dependencies retain their earlier exact A6/R10 source/object/trace acceptances; their absent entries are not manufactured or merged into the CI ledger.',
            'scope_limits': ['This is acceptance of the eleven modules at the immutable temporary-ref source commit, not main activation.', 'The global source-tree and combined-registry digests are retained in the original report, not independently reconstructed from this selected-module artifact.', 'No P196 resolution follows merely from this gate.'],
            'mismatches': [],
            'operations': {'native_compilations': 0, 'kernel_replays': 0, 'CI_or_ref_actions': 0, 'accepted_ledger_edits': 0},
            'audit_script_sha256': sha(Path(__file__).read_bytes()),
        }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(review, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'verdict': review['verdict'], 'output': str(args.output), 'review_sha256': sha(args.output.read_bytes()), 'verified_binding_files': review['bound_files_verified'], 'modules': 11, 'endpoints': 46, 'native_reruns': 0}, sort_keys=True))


if __name__ == '__main__':
    main()
