#!/usr/bin/env python3
"""Read only fixed owned evidence paths; never invoke a proof or restoration helper."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import stat

PACKAGE = 'reproduction/actual196_candidate110_split21_41ada/third_preimage_minimization_0001/explicit_private_recursion_repair_0001/hosted_first_compile'
ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'third_preimage_minimization_0001/explicit_private_recursion_repair_0001/first_compile'
STATE = D / 'hosted_first_compile'
STAGING = Path('/tmp/p196_third_preimage_minimization_0001_explicit_private_recursion_repair1_first_compile_staging/ThirdPreimageMinimization0001/attempt_0001')
ATTEMPT = D / 'compile_history/ThirdPreimageMinimization0001/attempt_0001'
GATE = D / 'official_gate'
OFFICIAL = GATE / 'transport_kernel_verification/ThirdPreimageMinimization0001/attempt_0001'
MAX_FILE_BYTES = 4 * 1024 * 1024
MAX_TOTAL_BYTES = 16 * 1024 * 1024
CHUNK_BYTES = 3072

def emit(value):
    print(json.dumps(value, sort_keys=True, separators=(',', ':')), flush=True)

def exact_regular_bytes(path, root, remaining):
    if not path.is_relative_to(root):
        return {'status': 'REFUSED_OUTSIDE_OWNED_ROOT'}, None
    for parent in [path, *path.parents]:
        if parent.is_symlink():
            return {'status': 'REFUSED_SYMLINK'}, None
    try:
        before = path.lstat()
    except FileNotFoundError:
        return {'status': 'ABSENT_FROM_THIS_EXECUTION'}, None
    if not stat.S_ISREG(before.st_mode):
        return {'status': 'REFUSED_NONREGULAR'}, None
    if before.st_size > MAX_FILE_BYTES or before.st_size > remaining:
        return {'status': 'RETAINED_IN_ARTIFACT_ONLY_SIZE_BOUND', 'bytes': before.st_size}, None
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
        with os.fdopen(fd, 'rb') as stream:
            opened = os.fstat(stream.fileno())
            if (opened.st_dev, opened.st_ino, opened.st_size) != (before.st_dev, before.st_ino, before.st_size):
                return {'status': 'REFUSED_FILE_CHANGED_BEFORE_READ'}, None
            raw = stream.read(before.st_size + 1)
            after = os.fstat(stream.fileno())
        current = path.lstat()
    except (OSError, ValueError) as error:
        return {'status': 'READ_ERROR_ORIGINAL_ARTIFACT_REMAINS', 'error_class': type(error).__name__}, None
    identity = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    if len(raw) != before.st_size or identity(before) != identity(after) or identity(before) != identity(current):
        return {'status': 'REFUSED_FILE_CHANGED_DURING_READ'}, None
    return {'status': 'EXACT_RAW_BYTES', 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}, raw

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--package', type=Path, required=True)
    args = parser.parse_args()
    workspace = Path(os.environ['GITHUB_WORKSPACE']).resolve()
    package = args.package.absolute()
    expected = workspace / PACKAGE
    if package != expected or package.is_symlink() or package.resolve() != expected:
        raise RuntimeError('Exact immutable checkout package required')
    selections = [
        ('coordinator_failure', package / 'execution_evidence/failure.json', workspace),
        ('restoration_driver_log', STATE / 'restoration_driver.log', ROOT),
        ('restoration_failure', STATE / 'restoration_failure.json', ROOT),
        ('restoration_started', STATE / 'restoration_started.json', ROOT),
        ('runtime_restoration_log', STATE / 'runtime_restoration.log', ROOT),
        ('runtime_layout_receipt', STATE / 'runtime_layout_receipt.json', ROOT),
        ('download_receipt', STATE / 'download_receipt.json', ROOT),
        ('restored_inputs', STATE / 'restored_inputs.json', ROOT),
        ('native_runtime_failed', D / 'hosted_runtime/NATIVE_RUNTIME_FAILED.json', ROOT),
        ('native_runtime_ready', D / 'hosted_runtime/NATIVE_RUNTIME_READY.json', ROOT),
        ('new_source_installation_log', STATE / 'new_source_installation.log', ROOT),
        ('compile_helper_log', STATE / 'compile_helper.log', ROOT),
        ('compiler_stage_log', STAGING / 'compiler.log', STAGING),
        ('compiler_workspace_log', ATTEMPT / 'compiler.log', ROOT),
        ('compiler_stage_started', STAGING / 'started.json', STAGING),
        ('compiler_stage_receipt', STAGING / 'receipt.json', STAGING),
        ('compiler_stage_mirrors', STAGING / 'mirrors.json', STAGING),
        ('compiler_workspace_receipt', ATTEMPT / 'receipt.json', ROOT),
        ('compile_invocation', STATE / 'compile_invocation.json', ROOT),
        ('installation_receipt', D / 'first_compile_installation.json', ROOT),
        ('compiler_stage_object', STAGING / 'module.olean', STAGING),
        ('compiler_stage_source_snapshot', STAGING / 'source.lean.snapshot', STAGING),
        ('compiled_only_report', STATE / 'compiled_only_report.json', ROOT),
        ('provider_context', package / 'execution_evidence/context.json', workspace),
        ('dependency_readback', package / 'execution_evidence/actual_dependencies.json', workspace),
        ('compile_completion', package / 'execution_evidence/compile_completion.json', workspace),
        ('official_wrapper_log', STATE / 'official_wrapper.log', ROOT),
        ('actual_object_binding', GATE / 'actual_object_binding.json', ROOT),
        ('official_invocation', GATE / 'invocation.json', ROOT),
        ('official_helper_receipt', OFFICIAL / 'receipt.json', ROOT),
        ('official_kernel_log', OFFICIAL / 'official_kernel_replay.log', ROOT),
        ('imported_axiom_log', OFFICIAL / 'imported_axiom_audit.log', ROOT),
        ('imported_axiom_source', OFFICIAL / 'AxiomAudit.lean', ROOT),
        ('separate_kernel_receipt', GATE / 'official_kernel_replay_receipt.json', ROOT),
        ('separate_axiom_receipt', GATE / 'imported_axiom_audit_receipt.json', ROOT),
        ('official_report', STATE / 'official_report.json', ROOT),
        ('completion', package / 'execution_evidence/completion.json', workspace),
    ]
    emit({'kind': 'OWNED_DIAGNOSTIC_BEGIN', 'schema': 'p196-third-preimage-minimization-0001-explicit-private-recursion-repair1-owned-original-compile-official-stdout-v1',
          'mode': 'READ_ONLY_ORIGINAL_EXISTING_FILES', 'files_planned': len(selections),
          'maximum_file_bytes': MAX_FILE_BYTES, 'maximum_total_bytes': MAX_TOTAL_BYTES,
          'chunk_bytes': CHUNK_BYTES, 'proof_calls': 0, 'restoration_calls': 0,
          'compiler_calls': 0, 'checker_calls': 0, 'controls': 0, 'queries': 0,
          'network_calls': 0, 'git_writes': 0,
          'no_stage_success_inferred_from_presence_or_absence': True})
    total = 0
    records = []
    for role, path, root in selections:
        metadata, raw = exact_regular_bytes(path, root, MAX_TOTAL_BYTES - total)
        header = {'role': role, 'path': str(path), **metadata}
        records.append(header)
        if raw is None:
            emit({'kind': 'OWNED_FILE_NOT_EXPORTED', **header})
            continue
        count = (len(raw) + CHUNK_BYTES - 1) // CHUNK_BYTES
        emit({'kind': 'OWNED_FILE_BEGIN', **header, 'chunks': count})
        for index, offset in enumerate(range(0, len(raw), CHUNK_BYTES)):
            emit({'kind': 'OWNED_FILE_CHUNK', 'role': role, 'index': index,
                  'data_base64': base64.b64encode(raw[offset:offset + CHUNK_BYTES]).decode('ascii')})
        emit({'kind': 'OWNED_FILE_END', **header, 'chunks': count})
        total += len(raw)
    emit({'kind': 'OWNED_DIAGNOSTIC_END', 'raw_bytes_exported': total,
          'files_exported': sum(r['status'] == 'EXACT_RAW_BYTES' for r in records),
          'file_records': records,
          'authoritative_full_bytes_remain_in_the_always_retained_original_artifact': True,
          'proof_status_not_inferred': True, 'compiler_calls': 0, 'checker_calls': 0,
          'restoration_calls': 0, 'controls': 0, 'queries': 0, 'git_writes': 0})

if __name__ == '__main__':
    main()
