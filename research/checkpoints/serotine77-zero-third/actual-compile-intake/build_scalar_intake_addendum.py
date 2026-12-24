"""Read saved original artifacts; bind scalar stage status. No proof execution."""
from pathlib import Path
from zipfile import ZipFile
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenZeroThird'
ENDPOINT = 'P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn.zero_third_scalar_restriction'
SOURCE_SHA = '05cbacc0ed9817cfebde61362a2f9c45c19b0045f623722bea16bf02d3fcab9f'
AUDIT_SHA = '9128f81cd78fc34cc39862a589ba775ef1be3bd9e2675c3d8e70e25bfbf76078'
OBJECT_SHA = 'dd7dea4f58c61fff501ca66d41ba9e20da0780f4df4255cd76b884fd3fe2085f'
TRACE_SHA = '8de4a8a034a00da14034df1802bde7d4fe74afd6b14b054d4b33a57804758254'
LEDGER_SHA = 'a9871c297b77833c37093c3c28e8aea91b0bf7cce05bc55ebf7a0bce46a9b006'
ARCHIVES = {
    '51675677000': (8644050, '42f323ec5e3b214bd9fc9d45d608db6ff536ab22010bae53d71d6340f3bb018b'),
    '51676952996': (8685650, '6faca710a28c2306183c4054f872c636f33d655c32a2f7b9607e654435aba623'),
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def identity(raw):
    return {'bytes': len(raw), 'sha256': sha(raw),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def local_file(path):
    return {'path': str(path.relative_to(BASE)), **identity(path.read_bytes())}


def main():
    github = json.loads((BASE / 'github_identity.json').read_text())
    reviewed = []
    for run_id, archive_pin in ARCHIVES.items():
        here = BASE / run_id
        archive = (here / 'original_artifact.zip').read_bytes()
        assert (len(archive), sha(archive)) == archive_pin
        run = next(item for item in github['runs'] if str(item['run_id']) == run_id)
        assert len(run['jobs']) == 1 and run['jobs'][0]['conclusion'] == 'failure'
        with ZipFile(here / 'original_artifact.zip') as z:
            names = z.namelist()
            prefix = 'actual-files/research/checkpoints/serotine92-outer11-zero-third/'
            gate_name = prefix + 'gate.py'
            config_name = prefix + 'gate-config.json'
            gate_raw = z.read(gate_name)
            config_raw = z.read(config_name)
            gate = gate_raw.decode()
            config = json.loads(config_raw)
            source_member = 'actual-files/lean/P196/Actual196NongrowthAdjacency/OuterElevenZeroThird.lean'
            object_member = 'actual-files/lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/OuterElevenZeroThird.olean'
            trace_member = 'actual-files/lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/OuterElevenZeroThird.trace'
            source = z.read(source_member)
            obj = z.read(object_member)
            trace = z.read(trace_member)
            audit = z.read('original-audit-show-OuterElevenZeroThird.log')
            assert sha(source) == SOURCE_SHA and len(source) == 2051
            assert z.read('original-source-show-OuterElevenZeroThird.log') == source
            assert sha(audit) == AUDIT_SHA and len(audit) == 830
            assert sha(obj) == OBJECT_SHA and len(obj) == 1027800
            assert sha(trace) == TRACE_SHA and len(trace) == 775
            source_pin = config['sources'][MODULE]
            assert source_pin['source_sha256'] == SOURCE_SHA
            assert source_pin['original_source_blob'] == identity(source)['git_blob_sha1']
            assert source_pin['imported_audit']['sha256'] == AUDIT_SHA
            assert source_pin['imported_audit']['git_blob_sha1'] == identity(audit)['git_blob_sha1']
            ledger = z.read('actual-kernel-replay-ok.json')
            assert sha(ledger) == LEDGER_SHA
            assert MODULE not in json.loads(ledger)
            canonical_or_target_audit = [n for n in names if n.startswith((
                'canonical-verifier', 'verification.json',
                'target-imported-type-audit-OuterElevenZeroThird',
                'target-kernel-replay-OuterElevenZeroThird'))]
            assert canonical_or_target_audit == []
            # The actual saved function places canonical verification after all target builds.
            verify = (here / 'verify_function.py.txt').read_text()
            runner = (here / 'run_function.py.txt').read_text()
            assert verify in gate and runner in gate
            assert verify.index('target-build-') < verify.index('run("canonical-verifier"')
            assert 'if check and (code != 0 or timed):' in runner
            assert 'raise RuntimeError(name + " failed; original output preserved")' in runner
            assert 'def run(name, command, cwd=ROOT, timeout=1200, echo=True, check=True):' in runner
            failure = json.loads(z.read('failure-verify.json'))
            assert 'target-build-OuterElevenZeroThirdProjection failed' in failure['exception']
            publication = json.loads(z.read('publication-result.json'))
            assert publication['mathematical_acceptance'] is None
            receipt = json.loads(z.read('target-build-OuterElevenZeroThirdProjection.json'))
            caller_log = z.read('target-build-OuterElevenZeroThirdProjection.log')
            assert receipt['returncode'] == 1 and receipt['log_sha256'] == sha(caller_log)
            diagnostic_lines = [line for line in caller_log.decode().splitlines() if line.startswith('error:')]
            raw_files = {}
            for name in [
                'target-build-OuterElevenZeroThird.json', 'target-build-OuterElevenZeroThird.log',
                'target-build-OuterElevenZeroThirdProjection.json', 'target-build-OuterElevenZeroThirdProjection.log',
                'failure-verify.json', 'failure-verify.log', 'publication-result.json',
                'failure-publication.json', 'failure-publication.log', 'prebuilt-progress.json',
                'actual-kernel-replay-ok.json', 'poststate-verify.json',
                'original-source-show-OuterElevenZeroThird.log', 'original-audit-show-OuterElevenZeroThird.log',
            ]:
                if name in names:
                    raw = z.read(name)
                    assert (here / name).read_bytes() == raw
                    raw_files[name] = {'artifact_member': name, **local_file(here / name)}
            scalar_compile = None
            prebuilt = None
            if run_id == '51675677000':
                scalar_compile = json.loads(z.read('target-build-OuterElevenZeroThird.json'))
                scalar_log = z.read('target-build-OuterElevenZeroThird.log')
                assert scalar_compile['returncode'] == 0 and scalar_compile['timeout'] is False
                assert scalar_compile['command'] == ['lake', 'build', MODULE]
                assert scalar_compile['log_sha256'] == sha(scalar_log)
                assert 'Build completed successfully.' in scalar_log.decode()
                assert f"'{ENDPOINT}' depends on axioms: [propext, Quot.sound]" in ' '.join(scalar_log.decode().split())
                assert re.search(r'(?m)^(error|warning):', scalar_log.decode()) is None
                assert config['modules'][0] == MODULE
            else:
                prebuilt = json.loads(z.read('prebuilt-progress.json'))
                assert prebuilt['status'] == 'compiled-pending-replay'
                assert prebuilt['native_acceptance'] is False
                assert prebuilt['official_replay_and_endpoint_audit_required'] is True
                assert prebuilt['direct_rebuild_required'] is False
                assert config['direct_build_modules'] == ['P196.Actual196NongrowthAdjacency.OuterElevenZeroThirdProjection']
                assert 'target-build-OuterElevenZeroThird.json' not in names
            reviewed.append({
                'run_id': int(run_id), 'github_job': run['jobs'][0], 'github_artifacts': run['artifacts'],
                'downloaded_archive': {'path': str((here / 'original_artifact.zip').relative_to(BASE)),
                                       'bytes': len(archive), 'sha256': sha(archive)},
                'scalar_source': {'artifact_member': source_member, **identity(source)},
                'original_source_and_audit_binding': source_pin,
                'scalar_audit_input': {'artifact_member': 'original-audit-show-OuterElevenZeroThird.log', **identity(audit)},
                'scalar_object': {'artifact_member': object_member, **identity(obj), 'executed_by_reviewer': False},
                'scalar_trace': {'artifact_member': trace_member, **identity(trace)},
                'scalar_compile_receipt': scalar_compile,
                'scalar_prebuilt_reuse_receipt': prebuilt,
                'actual_gate': {'artifact_member': gate_name, **identity(gate_raw)},
                'actual_gate_config': {'artifact_member': config_name, **identity(config_raw)},
                'execution_order': {
                    'target_compilation_precedes_canonical_verifier': True,
                    'failed_target_build_raises_before_canonical_verifier': True,
                    'canonical_verifier_or_scalar_imported_audit_records': canonical_or_target_audit,
                    'scalar_present_in_official_replay_ledger': False,
                    'actual_replay_ledger_sha256': LEDGER_SHA,
                    'derived_function_extracts': [local_file(here / 'verify_function.py.txt'), local_file(here / 'run_function.py.txt')],
                },
                'caller_build_receipt': receipt,
                'caller_diagnostic_count': len(diagnostic_lines),
                'first_caller_diagnostic': diagnostic_lines[0],
                'verification_failure': failure,
                'publication_result': publication,
                'original_raw_evidence_files': raw_files,
            })
    report = {
        'schema': 'p196-r77-zero-third-scalar-stage-intake-v1',
        'reviewer': 'root77/bridge_review',
        'status': 'COMPILED_PENDING_OFFICIAL_SAME_OBJECT_REPLAY_AND_IMPORTED_AUDIT',
        'mathematical_acceptance': False,
        'p196': 'UNRESOLVED',
        'scope': 'Read-only intake of two actual failed owner92 runs. Original scalar source and audit unchanged. No physical caller repair or proof execution.',
        'module': MODULE, 'endpoint': ENDPOINT,
        'original_source_checkpoint': 'cf60f8e5d809758af7b77ae0d7acd2072129ac19',
        'stage_findings': {
            'original_source_identity': 'PASS',
            'original_full_type_audit_input_identity': 'PASS_INPUT_ONLY_NOT_EXECUTED',
            'scalar_compilation': 'PASS_IN_ORIGINAL_RUN_51675677000',
            'retry_scalar_object_reuse': 'PASS_BYTE_IDENTICAL_OBJECT_AND_TRACE',
            'official_same_object_scalar_replay': 'NOT_REACHED_IN_EITHER_ATTEMPT',
            'imported_scalar_full_type_and_axiom_audit': 'NOT_REACHED_IN_EITHER_ATTEMPT',
            'scalar_diagnostics': [],
            'compile_time_scalar_axioms': ['propext', 'Quot.sound'],
            'compile_time_axioms_are_not_a_substitute_for_imported_audit': True,
        },
        'failure_distinctions': {
            'original_attempt': 'Scalar compiled successfully; caller failed first at missing OuterElevenSupport namespace. Metadata publication also remained incomplete. Actual evidence was published.',
            'retry_attempt': 'Original scalar object reused unchanged. Caller failed at line 252:4: Support with fourth scalar Q U L 1 did not match Support with fourth scalar 0. Metadata publication passed; mathematical acceptance remained null.',
            'retry_caller_inferred_fourth_scalar': 'Q U L 1',
            'retry_caller_required_fourth_scalar': '0',
            'sorryAx_attribution': 'The failed caller axiom print includes sorryAx after elaboration failure. The scalar compile-time axiom print contains only propext and Quot.sound.',
            'dependency_replay_ledger': 'The unchanged seven-module ledger excludes the scalar; Lake dependency cache replay is not official scalar object replay.',
            'checker_setup': 'Successful checker build/setup did not execute the scalar replay: the target build loop failed first.',
        },
        'source_review_history': 'The original source-only review is preserved unchanged; this addendum records successful compilation while withholding native acceptance.',
        'review_actions': {'read_original_artifacts': True, 'hash_exact_saved_bytes': True,
                          'read_actual_gate_control_flow': True, 'compiler_or_checker_invocations': 0,
                          'object_execution': False, 'source_edits': False, 'remote_mutations': False},
        'github_identity': local_file(BASE / 'github_identity.json'),
        'attempts': reviewed,
    }
    output = BASE / 'scalar_stage_intake_addendum.json'
    output.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
    print(json.dumps({'output': str(output), **identity(output.read_bytes()), 'status': report['status']}, sort_keys=True))


if __name__ == '__main__':
    main()
