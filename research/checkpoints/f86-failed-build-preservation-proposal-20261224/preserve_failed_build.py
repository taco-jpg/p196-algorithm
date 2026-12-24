#!/usr/bin/env python3
"""Failure-only preservation of unaccepted P196 build products; never restore or verify."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import PurePosixPath
import re
import stat
import sys

# Same product extensions as the existing accepted-object exporter, without any
# acceptance, replay-key, ledger, source-restoration or import-cache code.
LIB_SUFFIXES = ('.olean', '.ilean', '.trace', '.hash', '.olean.hash',
                '.ilean.hash', '.olean.trace', '.ilean.trace')
IR_SUFFIXES = ('.c', '.c.hash', '.c.trace', '.trace')
FORBIDDEN = {'.git', '.ssh', '.aws', '.azure', '.config', '.env',
             'credentials', 'credentials.json', 'id_rsa', 'id_ed25519'}
MAX_ENTRIES = 100000
MAX_FILE_BYTES = 2 << 30
MAX_TOTAL_BYTES = 4 << 30
MAX_RECEIPT_BYTES = 4 << 20
RESERVE_BYTES = 64 << 20
BLOCK_BYTES = 1 << 20
DIR_FLAGS = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
READ_FLAGS = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC

class Refusal(RuntimeError):
    pass

def need(value, message):
    if not value:
        raise Refusal(message)

def parts(value, absolute=False):
    need(isinstance(value, str) and value != '', 'EMPTY_PATH')
    p = PurePosixPath(value)
    need(p.is_absolute() == absolute, 'WRONG_PATH_KIND')
    need(str(p) == value and '..' not in p.parts and '.' not in p.parts,
         'NONCANONICAL_PATH')
    result = p.parts[1:] if absolute else p.parts
    need(all(x not in FORBIDDEN and '\\' not in x and
             all(ord(c) >= 32 and ord(c) != 127 for c in x) for x in result),
         'FORBIDDEN_PATH_COMPONENT')
    return result

def open_absolute_directory(value):
    sequence = parts(value, absolute=True)
    fd = os.open('/', DIR_FLAGS)
    try:
        for name in sequence:
            child = os.open(name, DIR_FLAGS, dir_fd=fd)
            os.close(fd)
            fd = child
        return fd
    except BaseException:
        os.close(fd)
        raise

def open_directory(rootfd, sequence, create=False):
    fd = os.dup(rootfd)
    try:
        for name in sequence:
            if create:
                try:
                    os.mkdir(name, 0o700, dir_fd=fd)
                except FileExistsError:
                    pass
            child = os.open(name, DIR_FLAGS, dir_fd=fd)
            os.close(fd)
            fd = child
        return fd
    except BaseException:
        os.close(fd)
        raise

def signature(st):
    return (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns,
            st.st_ctime_ns, st.st_mode, st.st_nlink)

def regular(st):
    need(stat.S_ISREG(st.st_mode), 'NONREGULAR_FILE')
    need(st.st_nlink == 1, 'HARDLINK_REJECTED')
    need(not stat.S_IMODE(st.st_mode) & 0o7000, 'SPECIAL_MODE_REJECTED')

def open_file(rootfd, relative):
    sequence = parts(relative)
    parent = open_directory(rootfd, sequence[:-1])
    try:
        fd = os.open(sequence[-1], READ_FLAGS, dir_fd=parent)
        try:
            regular(os.fstat(fd))
        except BaseException:
            os.close(fd)
            raise
        return fd, parent, sequence[-1]
    except BaseException:
        os.close(parent)
        raise

def read_receipt(rootfd, relative):
    fd, parent, name = open_file(rootfd, relative)
    try:
        before = signature(os.fstat(fd))
        need(before[2] <= MAX_RECEIPT_BYTES, 'RECEIPT_TOO_LARGE')
        data = bytearray()
        while True:
            block = os.read(fd, BLOCK_BYTES)
            if not block:
                break
            data.extend(block)
            need(len(data) <= MAX_RECEIPT_BYTES, 'RECEIPT_GREW')
        need(signature(os.fstat(fd)) == before and
             signature(os.stat(name, dir_fd=parent, follow_symlinks=False)) == before,
             'UNSTABLE_RECEIPT')
        return bytes(data), before
    finally:
        os.close(fd)
        os.close(parent)

def receipt_schema(build, source):
    # Only the two known receipt schemas can be retained verbatim. Unexpected
    # fields are refused rather than copied as arbitrary metadata/credentials.
    need(set(build) == {'P196_resolved', 'elapsed_seconds', 'exit_code', 'log_bytes',
        'log_sha256', 'modules', 'official_replay_performed_by_this_helper',
        'source_commit', 'status'}, 'UNEXPECTED_BUILD_RECEIPT_FIELDS')
    need(set(source) == {'P196_resolved', 'base', 'base_source_preserved', 'bootstrap',
        'commit', 'main_read_or_merged_before_compile', 'parents', 'payload_paths',
        'publication_attempted', 'round', 'source_module_count', 'status', 'tree'},
        'UNEXPECTED_SOURCE_RECEIPT_FIELDS')
    need(type(build['elapsed_seconds']) in (float, int) and 0 <= build['elapsed_seconds'] < 1e12 and
         type(build['log_bytes']) is int and build['log_bytes'] >= 0 and
         isinstance(build['log_sha256'], str) and re.fullmatch(r'[0-9a-f]{64}', build['log_sha256']),
         'INVALID_BUILD_RECEIPT_SCALARS')
    need(all(isinstance(source[k], str) and re.fullmatch(r'[0-9a-f]{40}', source[k])
             for k in ['base', 'bootstrap', 'commit', 'tree']), 'INVALID_SOURCE_IDENTITIES')
    need(isinstance(source['parents'], list) and 0 < len(source['parents']) <= 8 and
         all(isinstance(p, str) and re.fullmatch(r'[0-9a-f]{40}', p) for p in source['parents']),
         'INVALID_SOURCE_PARENTS')
    need(all(type(source[k]) is int and source[k] >= 0 for k in
             ['payload_paths', 'round', 'source_module_count']) and source['round'] > 0,
         'INVALID_SOURCE_COUNTS')
    need(source['P196_resolved'] is False and source['base_source_preserved'] is True and
         source['main_read_or_merged_before_compile'] is False, 'UNEXPECTED_SOURCE_FLAGS')

def selected(relative):
    p = PurePosixPath(relative).parts
    if p[:2] == ('lib', 'lean'):
        tail, suffixes = p[2:], LIB_SUFFIXES
    elif p[:1] == ('ir',):
        tail, suffixes = p[1:], IR_SUFFIXES
    else:
        return False
    if not tail:
        return False
    for suffix in sorted(suffixes, key=len, reverse=True):
        if tail[-1].endswith(suffix):
            module = (*tail[:-1], tail[-1][:-len(suffix)])
            return bool(module and module[0] == 'P196' and
                all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', x) for x in module))
    return False

def inventory(rootfd):
    stamps, chosen, directories, excluded = {}, {}, {}, []
    def walk(fd, prefix):
        st = os.fstat(fd)
        need(not stat.S_IMODE(st.st_mode) & 0o7000, 'SPECIAL_DIRECTORY_MODE')
        stamps[prefix] = signature(st)
        directories[prefix] = stat.S_IMODE(st.st_mode)
        for name in sorted(os.listdir(fd)):
            relative = name if not prefix else prefix + '/' + name
            need(len(stamps) < MAX_ENTRIES and len(PurePosixPath(relative).parts) <= 128,
                 'INVENTORY_LIMIT')
            st = os.stat(name, dir_fd=fd, follow_symlinks=False)
            stamps[relative] = signature(st)
            if name in FORBIDDEN:
                excluded.append({'path': relative, 'reason': 'FORBIDDEN_NAME_NOT_READ'})
                continue
            parts(relative)
            need(not stat.S_ISLNK(st.st_mode), 'SYMLINK_REJECTED: ' + relative)
            if stat.S_ISDIR(st.st_mode):
                child = os.open(name, DIR_FLAGS, dir_fd=fd)
                try:
                    need(signature(os.fstat(child)) == signature(st), 'DIRECTORY_CHANGED')
                    walk(child, relative)
                finally:
                    os.close(child)
            else:
                regular(st)
                if selected(relative):
                    need(st.st_size <= MAX_FILE_BYTES, 'GENERATED_FILE_TOO_LARGE')
                    chosen[relative] = signature(st)
                else:
                    excluded.append({'path': relative, 'reason': 'NOT_RECOGNIZED_P196_PRODUCT'})
    walk(rootfd, '')
    return stamps, chosen, directories, excluded

def copy_stream(sourcefd, targetfd, limit):
    count = 0
    digest = hashlib.sha256()
    while True:
        block = os.read(sourcefd, BLOCK_BYTES)
        if not block:
            break
        count += len(block)
        need(count <= limit, 'SOURCE_GREW_DURING_COPY')
        digest.update(block)
        view = memoryview(block)
        while view:
            written = os.write(targetfd, view)
            need(written > 0, 'SHORT_WRITE')
            view = view[written:]
    return count, digest.hexdigest()

def hash_fd(fd, limit):
    os.lseek(fd, 0, os.SEEK_SET)
    count = 0
    digest = hashlib.sha256()
    while True:
        block = os.read(fd, BLOCK_BYTES)
        if not block:
            return count, digest.hexdigest()
        count += len(block)
        need(count <= limit, 'FILE_GREW_DURING_READBACK')
        digest.update(block)

def publish_new(parentfd, temporary, name):
    # Atomic no-overwrite publication inside the newly created private output.
    os.link(temporary, name, src_dir_fd=parentfd, dst_dir_fd=parentfd,
            follow_symlinks=False)
    os.unlink(temporary, dir_fd=parentfd)
    os.fsync(parentfd)

def write_bytes(rootfd, relative, data, mode=0o600):
    sequence = parts(relative)
    parent = open_directory(rootfd, sequence[:-1], create=True)
    temporary = '.' + sequence[-1] + '.partial'
    fd = None
    try:
        fd = os.open(temporary, os.O_RDWR | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                     0o600, dir_fd=parent)
        view = memoryview(data)
        while view:
            n = os.write(fd, view)
            need(n > 0, 'SHORT_METADATA_WRITE')
            view = view[n:]
        os.fchmod(fd, mode)
        os.fsync(fd)
        need(hash_fd(fd, len(data)) == (len(data), hashlib.sha256(data).hexdigest()),
             'METADATA_READBACK_MISMATCH')
        publish_new(parent, temporary, sequence[-1])
    finally:
        if fd is not None:
            os.close(fd)
        try:
            os.unlink(temporary, dir_fd=parent)
        except FileNotFoundError:
            pass
        os.close(parent)

def write_json(rootfd, name, value):
    write_bytes(rootfd, name, (json.dumps(value, indent=2, sort_keys=True) + '\n').encode())

def copy_one(source_root, target_root, relative, expected):
    sourcefd, source_parent, source_name = open_file(source_root, relative)
    target_parent = targetfd = None
    temporary = '.' + source_name + '.partial'
    try:
        target_parent = open_directory(target_root, ('build', *parts(relative)[:-1]), create=True)
        need(signature(os.fstat(sourcefd)) == expected, 'SOURCE_CHANGED_BEFORE_COPY')
        targetfd = os.open(temporary, os.O_RDWR | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                           0o600, dir_fd=target_parent)
        copied = copy_stream(sourcefd, targetfd, expected[2])
        need(copied[0] == expected[2], 'SOURCE_SHRANK_DURING_COPY')
        need(signature(os.fstat(sourcefd)) == expected, 'SOURCE_CHANGED_DURING_COPY')
        need(hash_fd(sourcefd, expected[2]) == copied, 'SOURCE_CONTENT_CHANGED')
        need(signature(os.fstat(sourcefd)) == expected and
             signature(os.stat(source_name, dir_fd=source_parent, follow_symlinks=False)) == expected,
             'SOURCE_CHANGED_DURING_READBACK')
        os.fchmod(targetfd, stat.S_IMODE(expected[5]))
        os.fsync(targetfd)
        need(hash_fd(targetfd, expected[2]) == copied, 'OUTPUT_READBACK_MISMATCH')
        publish_new(target_parent, temporary, source_name)
        return {'bytes': copied[0], 'sha256': copied[1], 'mode': format(stat.S_IMODE(expected[5]), '04o'),
                'source_path': 'lean/.lake/build/' + relative,
                'acceptance': 'UNACCEPTED_PARTIAL', 'object_source_binding_verified': False}
    finally:
        if targetfd is not None:
            os.close(targetfd)
        if target_parent is not None:
            try:
                os.unlink(temporary, dir_fd=target_parent)
            except FileNotFoundError:
                pass
            os.close(target_parent)
        os.close(sourcefd)
        os.close(source_parent)

def capture(args):
    need(args.step_outcome == 'failure', 'ONLY_FAILED_STEP_IS_ELIGIBLE')
    need(type(args.expected_modules) is int and 0 < args.expected_modules <= MAX_ENTRIES,
         'INVALID_EXPECTED_MODULE_COUNT')
    need(re.fullmatch(r'[0-9a-f]{40}', args.bootstrap) is not None, 'INVALID_BOOTSTRAP')
    need(re.fullmatch(r'[0-9]+', args.run_id) is not None and
         re.fullmatch(r'[1-9][0-9]*', args.run_attempt) is not None, 'INVALID_RUN_IDENTITY')
    need(PurePosixPath(args.build_receipt).name == 'full_build_receipt.json' and
         PurePosixPath(args.source_receipt).name == 'source_receipt.json', 'RECEIPT_NAME_MISMATCH')
    paths = [PurePosixPath(x) for x in [args.repository, args.receipts, args.output]]
    for value in [args.repository, args.receipts, args.output]:
        parts(value, absolute=True)
    need(all(not paths[2].is_relative_to(x) and not x.is_relative_to(paths[2])
             for x in paths[:2]), 'OUTPUT_SOURCE_OVERLAP')
    fds = []
    outfd = None
    files = {}
    try:
        repo = open_absolute_directory(args.repository); fds.append(repo)
        receipts = open_absolute_directory(args.receipts); fds.append(receipts)
        raw_build, sig_build = read_receipt(receipts, args.build_receipt)
        raw_source, sig_source = read_receipt(receipts, args.source_receipt)
        build, source = json.loads(raw_build), json.loads(raw_source)
        need(isinstance(build, dict) and isinstance(source, dict), 'RECEIPTS_MUST_BE_OBJECTS')
        receipt_schema(build, source)
        need(source.get('status') == 'FIXED_SOURCE_PREPARED_GATE_NOT_YET_RUN' and
             source.get('publication_attempted') is False, 'UNEXPECTED_SOURCE_RECEIPT_SCOPE')
        need(build.get('status') == 'ACTUAL_BUILD_FAILED' and
             type(build.get('exit_code')) is int and build['exit_code'] != 0,
             'NO_RECORDED_NONZERO_BUILD_EXIT')
        need(build.get('official_replay_performed_by_this_helper') is False and
             build.get('P196_resolved') is False, 'UNEXPECTED_BUILD_RECEIPT_SCOPE')
        need(re.fullmatch(r'[0-9a-f]{40}', build.get('source_commit', '')) is not None and
             source.get('commit') == build['source_commit'] and
             source.get('bootstrap') == args.bootstrap, 'SOURCE_RECEIPT_IDENTITY_MISMATCH')
        modules = build.get('modules')
        need(isinstance(modules, list) and all(isinstance(m, str) for m in modules) and
             len(modules) == args.expected_modules and len(set(modules)) == len(modules) and
             source.get('source_module_count') == len(modules), 'MODULE_RECEIPT_MISMATCH')
        need(all(re.fullmatch(r'P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+', m) for m in modules),
             'NON_P196_MODULE_IN_RECEIPT')
        out_parent = open_absolute_directory(str(paths[2].parent)); fds.append(out_parent)
        os.mkdir(paths[2].name, 0o700, dir_fd=out_parent)
        outfd = os.open(paths[2].name, DIR_FLAGS, dir_fd=out_parent); fds.append(outfd)
        write_json(outfd, 'INTENT.json', {'status': 'UNACCEPTED_PARTIAL_SNAPSHOT_INTENT',
            'run_id': args.run_id, 'run_attempt': args.run_attempt, 'bootstrap': args.bootstrap,
            'source_commit_reported_by_receipts': build['source_commit'],
            'step_outcome': args.step_outcome, 'build_exit_code': build['exit_code'],
            'object_source_binding_verified': False, 'restore_performed': False})
        build_root = open_directory(repo, ('lean', '.lake', 'build')); fds.append(build_root)
        before, selected_files, directory_modes, excluded = inventory(build_root)
        need(selected_files, 'NO_RECOGNIZED_BUILD_PRODUCTS')
        planned = sum(x[2] for x in selected_files.values()) + len(raw_build) + len(raw_source)
        need(planned <= MAX_TOTAL_BYTES, 'SNAPSHOT_BUDGET_EXCEEDED')
        free = os.fstatvfs(outfd)
        need(free.f_bavail * free.f_frsize >= planned + RESERVE_BYTES, 'INSUFFICIENT_OUTPUT_SPACE')
        for name, raw, sig in [('full_build_receipt.json', raw_build, sig_build),
                               ('source_receipt.json', raw_source, sig_source)]:
            write_bytes(outfd, 'receipts/' + name, raw, stat.S_IMODE(sig[5]))
            files['receipts/' + name] = {'sha256': hashlib.sha256(raw).hexdigest(),
                'bytes': len(raw), 'mode': format(stat.S_IMODE(sig[5]), '04o'),
                'role': 'RAW_CURRENT_FAILURE_OR_SOURCE_RECEIPT_NOT_ACCEPTANCE'}
        for relative, expected in sorted(selected_files.items()):
            files['build/' + relative] = copy_one(build_root, outfd, relative, expected)
        after, _, _, after_excluded = inventory(build_root)
        need(after == before and after_excluded == excluded, 'BUILD_TREE_CHANGED_DURING_CAPTURE')
        need(read_receipt(receipts, args.build_receipt) == (raw_build, sig_build) and
             read_receipt(receipts, args.source_receipt) == (raw_source, sig_source),
             'RECEIPTS_CHANGED_DURING_CAPTURE')
        for path, original in [(args.repository, repo), (args.receipts, receipts)]:
            current = open_absolute_directory(path)
            try:
                need(signature(os.fstat(current))[:2] == signature(os.fstat(original))[:2],
                     'INPUT_ROOT_REBOUND_DURING_CAPTURE')
            finally:
                os.close(current)
        current = open_directory(repo, ('lean', '.lake', 'build'))
        try:
            need(signature(os.fstat(current))[:2] == signature(os.fstat(build_root))[:2],
                 'BUILD_ROOT_REBOUND_DURING_CAPTURE')
        finally:
            os.close(current)
        used_dirs = {''}
        for relative in selected_files:
            p = PurePosixPath(relative).parent
            while str(p) != '.':
                used_dirs.add(str(p)); p = p.parent
        modes = {}
        for relative in sorted(used_dirs, key=lambda x: (x.count('/'), len(x)), reverse=True):
            fd = open_directory(outfd, ('build', *(() if relative == '' else parts(relative))))
            try:
                os.fchmod(fd, directory_modes[relative]); os.fsync(fd)
                modes['build' + ('/' + relative if relative else '')] = format(directory_modes[relative], '04o')
            finally:
                os.close(fd)
        manifest = {'schema': 'f86-unaccepted-partial-build-snapshot-v1',
            'status': 'UNACCEPTED_PARTIAL_BUILD_SNAPSHOT', 'capture_complete': True,
            'stable_copy_observed': True, 'atomic_filesystem_snapshot': False,
            'run_id': args.run_id, 'run_attempt': args.run_attempt, 'bootstrap': args.bootstrap,
            'source_commit_reported_by_receipts': build['source_commit'],
            'recorded_nonzero_build_exit': build['exit_code'], 'recorded_module_count': len(modules),
            'generated_root': 'lean/.lake/build', 'scope': 'RECOGNIZED_P196_LEAN_AND_GENERATED_C_PRODUCTS_ONLY',
            'files': files, 'directory_modes': modes, 'excluded': excluded,
            'object_source_binding_verified': False, 'kernel_acceptance_claimed': False,
            'official_replay_claimed': False, 'accepted_export': False,
            'restore_implementation_included': False, 'restore_performed': False,
            'environment_or_credentials_copied': False,
            'future_requirements': ['ordinary Lake rebuild against actual selected sources',
                                    'unchanged official kernel replay and axiom verification'],
            'stability_method': 'held no-follow file descriptors; two source content reads; output hash readback; unchanged inode/size/mode/mtime/ctime/link count; final source-tree inventory and receipt comparison',
            'running_writers_must_be_stopped_by_caller': True,
            'coherent_copy_does_not_prove_no_other_writer_exists': True}
        write_json(outfd, 'MANIFEST.json', manifest)
        return manifest
    except BaseException as exc:
        if outfd is not None:
            try:
                write_json(outfd, 'CAPTURE_FAILURE.json', {'status': 'UNACCEPTED_PARTIAL_CAPTURE_FAILED',
                    'capture_complete': False, 'stable_copy_observed': False,
                    'error_type': type(exc).__name__, 'error': str(exc),
                    'completed_copies': files, 'restore_performed': False,
                    'kernel_acceptance_claimed': False, 'original_gate_status_unchanged': True})
            except BaseException:
                pass
        raise
    finally:
        for fd in reversed(fds):
            os.close(fd)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ['repository', 'receipts', 'output', 'build-receipt', 'source-receipt',
                 'bootstrap', 'run-id', 'run-attempt', 'step-outcome']:
        p.add_argument('--' + name, required=True)
    p.add_argument('--expected-modules', type=int, default=172)
    args = p.parse_args()
    try:
        result = capture(args)
        print(json.dumps({'status': result['status'], 'files': len(result['files']),
                          'capture_complete': True, 'accepted': False}, sort_keys=True))
    except BaseException as exc:
        print(json.dumps({'status': 'UNACCEPTED_PARTIAL_CAPTURE_NOT_COMPLETED',
                          'error_type': type(exc).__name__, 'error': str(exc),
                          'accepted': False}, sort_keys=True), file=sys.stderr)
        return 1
    return 0

if __name__ == '__main__':
    raise SystemExit(main())
