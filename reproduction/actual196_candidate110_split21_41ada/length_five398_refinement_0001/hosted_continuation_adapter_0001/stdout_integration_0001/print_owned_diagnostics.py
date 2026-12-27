#!/usr/bin/env python3
"""Read only fixed owned evidence paths; never invoke a proof or restoration helper."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import stat

PACKAGE = "reproduction/actual196_candidate110_split21_41ada/length_five398_refinement_0001/hosted_continuation_adapter_0001/stdout_integration_0001"
STAGE = Path("/tmp/p196_length_five398_hosted_0001")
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
        ("wrapper_failure", package / "execution_evidence/failure.json", workspace, 16384),
        ("provider_context", package / "execution_evidence/context.json", workspace, 32768),
        ("provider_metadata_bundle", STAGE / "wrapper/provider_metadata_bundle.json", STAGE, 524288),
        ("Root_hosted_freeze", STAGE / "wrapper/Root_hosted_freeze.json", STAGE, 131072),
        ("baseline_locators", STAGE / "wrapper/baseline_locators.json", STAGE, 524288),
        ("runtime_admission", STAGE / "driver/admission.json", STAGE, 131072),
        ("driver_manifest", STAGE / "driver/compact_manifest.json", STAGE, 65536),
        ("driver_failure", STAGE / "driver/failure.json", STAGE, 16384),
        ("reconstruction_manifest", STAGE / "wrapper/reconstruction_manifest.json", STAGE, 131072),
        ("source_identity_receipt", STAGE / "wrapper/source_identity_receipt.json", STAGE, 131072),
        ("scope_entered", STAGE / "driver/scope_entered.json", STAGE, 16384),
        ("baseline_restored", STAGE / "driver/baseline_restored.json", STAGE, 16384),
        ("diagnostic_budget", STAGE / "driver/stdout/diagnostic_budget.json", STAGE, 65536),
        ("batch_01_transport_part_01", STAGE / "driver/stdout/batch_01_transport_part_01.raw", STAGE, 4194304),
        ("batch_01_transport_part_02", STAGE / "driver/stdout/batch_01_transport_part_02.raw", STAGE, 4194304),
        ("batch_01_descriptor", STAGE / "driver/stdout/batch_01_descriptor.json", STAGE, 524288),
        ("batch_02_transport_part_01", STAGE / "driver/stdout/batch_02_transport_part_01.raw", STAGE, 4194304),
        ("batch_02_transport_part_02", STAGE / "driver/stdout/batch_02_transport_part_02.raw", STAGE, 4194304),
        ("batch_02_descriptor", STAGE / "driver/stdout/batch_02_descriptor.json", STAGE, 524288),
        ("batch_03_transport_part_01", STAGE / "driver/stdout/batch_03_transport_part_01.raw", STAGE, 4194304),
        ("batch_03_transport_part_02", STAGE / "driver/stdout/batch_03_transport_part_02.raw", STAGE, 4194304),
        ("batch_03_descriptor", STAGE / "driver/stdout/batch_03_descriptor.json", STAGE, 524288),
        ("batch_04_transport_part_01", STAGE / "driver/stdout/batch_04_transport_part_01.raw", STAGE, 4194304),
        ("batch_04_transport_part_02", STAGE / "driver/stdout/batch_04_transport_part_02.raw", STAGE, 4194304),
        ("batch_04_descriptor", STAGE / "driver/stdout/batch_04_descriptor.json", STAGE, 524288),
        ("batch_05_transport_part_01", STAGE / "driver/stdout/batch_05_transport_part_01.raw", STAGE, 4194304),
        ("batch_05_transport_part_02", STAGE / "driver/stdout/batch_05_transport_part_02.raw", STAGE, 4194304),
        ("batch_05_descriptor", STAGE / "driver/stdout/batch_05_descriptor.json", STAGE, 524288),
        ("batch_06_transport_part_01", STAGE / "driver/stdout/batch_06_transport_part_01.raw", STAGE, 4194304),
        ("batch_06_transport_part_02", STAGE / "driver/stdout/batch_06_transport_part_02.raw", STAGE, 4194304),
        ("batch_06_descriptor", STAGE / "driver/stdout/batch_06_descriptor.json", STAGE, 524288),
        ("batch_07_transport_part_01", STAGE / "driver/stdout/batch_07_transport_part_01.raw", STAGE, 4194304),
        ("batch_07_transport_part_02", STAGE / "driver/stdout/batch_07_transport_part_02.raw", STAGE, 4194304),
        ("batch_07_descriptor", STAGE / "driver/stdout/batch_07_descriptor.json", STAGE, 524288),
        ("batch_08_transport_part_01", STAGE / "driver/stdout/batch_08_transport_part_01.raw", STAGE, 4194304),
        ("batch_08_transport_part_02", STAGE / "driver/stdout/batch_08_transport_part_02.raw", STAGE, 4194304),
        ("batch_08_descriptor", STAGE / "driver/stdout/batch_08_descriptor.json", STAGE, 524288),
    ]
    emit({'kind': 'OWNED_DIAGNOSTIC_BEGIN', 'schema': 'p196-length-five398-hosted-continuation-owned-stdout-v1',
          'mode': 'READ_ONLY_ORIGINAL_EXISTING_FILES', 'files_planned': len(selections),
          'maximum_file_bytes': MAX_FILE_BYTES, 'maximum_total_bytes': MAX_TOTAL_BYTES,
          'chunk_bytes': CHUNK_BYTES, 'proof_calls': 0, 'restoration_calls': 0,
          'compiler_calls': 0, 'checker_calls': 0, 'controls': 0, 'queries': 0,
          'network_calls': 0, 'git_writes': 0,
          'no_stage_success_inferred_from_presence_or_absence': True})
    total = 0
    records = []
    for role, path, root, role_cap in selections:
        metadata, raw = exact_regular_bytes(path, root, min(role_cap, MAX_TOTAL_BYTES - total))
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
