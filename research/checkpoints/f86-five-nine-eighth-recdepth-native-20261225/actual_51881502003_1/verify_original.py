#!/usr/bin/env python3
"""Data-only validation of the once-acquired original run 51881502003.

Reads original ZIP/JSON/text and authenticated Git metadata. Does not import or
execute archived Python, Lean, controllers, helpers, models, or proof objects.
No network requests, subprocesses, extraction, native stages, or ref changes.
"""
import argparse
import base64
import collections
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile
import zlib

HEAD = '932bfeebcd8939dfa7973f74be897316a399f957'
RUN = 51881502003
JOB = 160401660311
ARTIFACT = 17886255453
GATE_ROOT = 'research/checkpoints/f86-five-nine-eighth-recdepth-native-20261225'
EVIDENCE_ROOT = GATE_ROOT + '/actual_51881502003_1'
BOOT = 'r64-five-nine-eighth-first-bootstrap/'
NATIVE = 'r64-five-nine-eighth-first-native/'
EXPORT = 'r64-five-nine-eighth-first-native-export-manifest.json'
MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport'
ENDPOINT = MODULE + '.actual196_0001000_eleven_five_nine_eighth_first_support'
SOURCE = NATIVE + 'lean/' + MODULE.replace('.', '/') + '.lean'
AUDIT = NATIVE + 'lean/Audits/OuterElevenFiveNineEighthFirstSupport.lean'
COMPILE = NATIVE + 'evidence/OuterElevenFiveNineEighthFirstSupport.compile.log'
RUN_PATH = NATIVE + 'evidence/run.json'
OBJECT = NATIVE + 'objects/' + MODULE.replace('.', '/') + '.olean'
OUTER_NAME = 'P196_FiveNine38_Recdepth_Original_51881502003.zip'
INNER_NAME = 'r64-five-nine-eighth-first-native-evidence.zip'
FIXED = {
    'outer': (20103242, '67e73c56555a30878c5219c05296d873de35539acbb5f34e11defff04b26b539'),
    'inner': (20444489, '414409fcf06d35702298594e95e4494f0073345aad3dae5b3d41b98699e8e688'),
    'joblog': (531320, '21a59353598ae4b1a22a94384254a34a8ba6f0560b42dc50b984e74697667bb1'),
    'source': (20268, 'ba22590275646b7b035ba2a0661e25d95cdbbf54b67587fe07cc80968aebe536'),
    'audit': (2197, 'e928f61062615c34828aefea07c810e5befb946ccde7be47a3e8bb0a1b270dc3'),
    'compile': (14226, 'c63bf251e6c0bf1257dc2789bdcf3c76744285983f2a8b523c36e9b7e3933dd8'),
    'run': (51265, '272a1fa955476cca8fd107778df82b47cef13633a1b2259fe346ff62714b9b68'),
    'export': (265538, '1fe61524c382b2fc37e96e9877a5e72a3a9974bd01813ffca52c2b27f73e704d')
}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORDS_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
CHECKS = []


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_object(kind, data):
    return hashlib.sha1(kind.encode() + b' ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def identity(data):
    return {'bytes': len(data), 'sha256': sha(data), 'git_blob_sha1': git_object('blob', data)}


def need(ok, name, detail=None):
    row = {'check': name, 'passed': bool(ok)}
    if detail is not None:
        row['detail'] = detail
    CHECKS.append(row)
    if not ok:
        raise ValueError(name + (': ' + str(detail) if detail is not None else ''))


def unique_pairs(items):
    result = {}
    for k, v in items:
        if k in result:
            raise ValueError('Duplicate JSON key: ' + k)
        result[k] = v
    return result


def parse(data):
    return json.loads(data, object_pairs_hook=unique_pairs)


def dump(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()


def safe_name(name):
    p = PurePosixPath(name)
    return (isinstance(name, str) and name and not p.is_absolute()
            and not any(x in ('', '.', '..') for x in name.split('/'))
            and '\\' not in name and '\0' not in name
            and 'TRANSFER_PRIVATE' not in name)


def check_identity(data, expected, name):
    n, h = expected
    need(len(data) == n, name + ':bytes')
    need(sha(data) == h, name + ':sha256')


def recursive_tree(rows):
    trie = {}
    for path, row in rows.items():
        node = trie
        parts = path.split('/')
        for piece in parts[:-1]:
            node = node.setdefault(piece, {})
        if parts[-1] in node:
            raise ValueError('Duplicate Git path: ' + path)
        node[parts[-1]] = (row['mode'], row['sha'])
    def visit(node):
        body = bytearray()
        for name, value in sorted(node.items(), key=lambda kv: (kv[0] + ('/' if isinstance(kv[1], dict) else '')).encode()):
            if isinstance(value, dict):
                mode, digest = '40000', visit(value)
            else:
                mode, digest = value
            body.extend(mode.encode() + b' ' + name.encode() + b'\0' + bytes.fromhex(digest))
        return git_object('tree', bytes(body))
    return visit(trie)


def strip_imports(text):
    # Lexical import inventory only; no Lean evaluation or proof checking.
    return [token for line in text.splitlines() if line.startswith('import ')
            for token in line[len('import '):].split()]


def binder_names(telescope):
    result, depth, start = [], 0, None
    for i, c in enumerate(telescope):
        if c == '(':
            if depth == 0:
                start = i + 1
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0:
                text = telescope[start:i]
                if ':' not in text:
                    raise ValueError('Malformed literal binder')
                result.append(text.split(':', 1)[0].strip())
    if depth:
        raise ValueError('Unbalanced literal telescope')
    return result


def main(root, out):
    out.mkdir(parents=True, exist_ok=True)
    authority = parse((out / 'authority.json').read_bytes())
    need(authority['parent_commit']['sha'] == HEAD, 'authenticated parent commit')
    need(authority['parent_commit']['tree']['sha'] == authority['parent_root']['sha'], 'parent tree exact')
    need([p['sha'] for p in authority['parent_commit']['parents']] ==
         ['5df806e40b18d92f681acd5c106d6075a24eb58d'], 'original activation has genuine review parent')
    need(authority['bootstrap_tree']['truncated'] is False, 'complete bootstrap Git tree')
    for tree_key, path, target in [('parent_root', 'research', 'research'),
                                    ('research', 'checkpoints', 'checkpoints')]:
        row = next(x for x in authority[tree_key]['tree'] if x['path'] == path)
        need(row['sha'] == authority[target]['sha'] and row['type'] == 'tree', 'authenticated hierarchy:' + path)
    packet_entry = next(x for x in authority['checkpoints']['tree'] if x['path'] == GATE_ROOT.split('/')[-1])
    need(packet_entry['sha'] == authority['bootstrap_tree']['sha'], 'actual packet subtree binding')
    raw_outer = (root / OUTER_NAME).read_bytes()
    raw_inner_local = (root / 'ORIGINAL_INNER.zip').read_bytes()
    raw_job = (root / 'ORIGINAL_JOB.log').read_bytes()
    check_identity(raw_outer, FIXED['outer'], 'outer original ZIP')
    check_identity(raw_inner_local, FIXED['inner'], 'inner original ZIP')
    check_identity(raw_job, FIXED['joblog'], 'original job log')
    with zipfile.ZipFile(io.BytesIO(raw_outer)) as z:
        need(z.namelist() == [INNER_NAME], 'outer has exactly original inner carrier')
        zi = z.getinfo(INNER_NAME)
        need(not zi.flag_bits & 1, 'outer member not encrypted')
        raw_inner = z.read(zi)
        need(raw_inner == raw_inner_local, 'outer and already materialized inner bytes identical')
        need(zlib.crc32(raw_inner) & 0xffffffff == zi.CRC, 'outer original member CRC')
    blobs, members, infos = {}, [], {}
    with zipfile.ZipFile(io.BytesIO(raw_inner)) as z:
        need(len(z.infolist()) == 1124, '1124 original inner members')
        need(len(set(z.namelist())) == 1124, 'original inner names unique')
        for zi in z.infolist():
            name = zi.filename
            need(safe_name(name), 'safe original member:' + name)
            need(not zi.is_dir() and not zi.flag_bits & 1, 'regular unencrypted member:' + name)
            mode = zi.external_attr >> 16
            need(stat.S_IFMT(mode) in (0, stat.S_IFREG), 'no archive symlink/device:' + name)
            need(zi.file_size <= 128 * 1024 * 1024, 'bounded original member:' + name)
            data = z.read(zi)  # zipfile validates the member CRC as well.
            need(len(data) == zi.file_size and zlib.crc32(data) & 0xffffffff == zi.CRC, 'member bytes/CRC:' + name)
            local = root / 'original' / name
            need(local.is_file() and not local.is_symlink(), 'existing local regular member:' + name)
            need(local.read_bytes() == data, 'existing local bytes equal original ZIP:' + name)
            blobs[name], infos[name] = data, zi
            members.append({'path': name, **identity(data), 'crc32': f'{zi.CRC:08x}',
                            'zip_mode': stat.S_IMODE(mode), 'zip_unix_type': stat.S_IFMT(mode),
                            'compressed_bytes': zi.compress_size, 'compression': zi.compress_type})
    need(sum(len(x) for x in blobs.values()) < 1024 * 1024 * 1024, 'bounded original total expanded bytes')
    need({p.relative_to(root / 'original').as_posix() for p in (root / 'original').rglob('*') if p.is_file()} == set(blobs),
         'complete materialized file inventory exactly original archive')
    for label, name in [('source', SOURCE), ('audit', AUDIT), ('compile', COMPILE), ('run', RUN_PATH), ('export', EXPORT)]:
        check_identity(blobs[name], FIXED[label], 'original ' + label)
    exported = parse(blobs[EXPORT])
    need(exported['schema'] == 'p196-r64-five-nine-eighth-first-evidence-export-v1', 'export schema')
    need(exported['job_status'] == 'failure', 'original export job failure')
    need(set(exported['members']) == set(blobs) - {EXPORT}, '1123 exact export payload paths')
    need(len(exported['members']) == 1123 and exported['omitted_regular_files'] == [], 'complete export no omitted regular payloads')
    for name, spec in exported['members'].items():
        need(set(spec) == {'bytes', 'sha256'}, 'exact export row schema:' + name)
        need(identity(blobs[name])['bytes'] == spec['bytes'] and sha(blobs[name]) == spec['sha256'], 'original export row bytes:' + name)
    for key in ['old_import_roots_exported', 'provider_cache_exported', 'runtime_binary_archive_exported']:
        need(exported[key] is False, 'export scope:' + key)
    need(exported['allowed_new_objects'] == [OBJECT] and OBJECT not in blobs, 'declared but absent failed new object')
    need(len(exported['preserved_input_objects']) == 2, 'only two declared historical bootstrap objects')
    need(all(p.startswith(BOOT) and p in blobs for p in exported['preserved_input_objects']), 'historical object copies actually retained')
    meta = parse((root / 'ORIGINAL_METADATA.json').read_bytes())
    run_meta = meta['original_run']
    need((run_meta['id'], run_meta['run_attempt'], run_meta['head_sha'], run_meta['status'], run_meta['conclusion']) ==
         (RUN, 1, HEAD, 'completed', 'failure'), 'original provider run exact identity and terminal failure')
    need(run_meta['head_branch'] == 'research/f86-five-nine-eighth-recdepth-native-20261225', 'original provider branch')
    need(run_meta['workflow_id'] == 468670325, 'original provider workflow')
    jobs = meta['original_jobs']['jobs']
    need(len(jobs) == 1 and jobs[0]['id'] == JOB and jobs[0]['run_id'] == RUN,
         'original job identity joined through exact run id to authenticated run/head')
    need('head_sha' not in jobs[0], 'provider job response has no standalone head_sha field; run/head join retained')
    need(jobs[0]['status'] == 'completed' and jobs[0]['conclusion'] == 'failure', 'original job failure')
    steps = {s['number']: s for s in jobs[0]['steps']}
    need(all(steps[n]['status'] == 'completed' and steps[n]['conclusion'] == 'success' for n in [3,4,6,7])
         and steps[5]['status'] == 'completed' and steps[5]['conclusion'] == 'failure',
         'provider steps: bootstrap/runtime/preservation/upload passed; native step failed')
    artifacts = meta['original_artifacts']['artifacts']
    need(len(artifacts) == 1, 'one recorded original artifact')
    ar = artifacts[0]
    need(ar['id'] == ARTIFACT and ar['size_in_bytes'] == len(raw_outer)
         and ar['digest'] == 'sha256:' + sha(raw_outer), 'provider original artifact byte binding')
    need(ar['workflow_run']['id'] == RUN and ar['workflow_run']['head_sha'] == HEAD, 'artifact belongs to original run/head')
    need(meta['original_log_requests'] == meta['original_artifact_requests'] == 1, 'root recorded one original request each')
    parts = sorted((root / 'log_parts').glob('*.json'))
    need(len(parts) == 11, 'eleven stored original job-log parts')
    part_strings = [parse(p.read_bytes()) for p in parts]
    need(all(isinstance(s, str) for s in part_strings), 'stored log parts are original strings')
    need(''.join(part_strings).encode() == raw_job, 'all stored original log parts rejoin exactly')
    library = parse((root / 'LIBRARY_RECEIPT.json').read_bytes())
    need(library['library_file_id'] == 'libfile_d9f290c381988191adc30d69607423a0'
         and library['current_version_number'] == 0 and library['file_name'] == OUTER_NAME
         and library['file_size_bytes'] == len(raw_outer), 'same already acquired Library carrier')
    observed_xattrs = {k: os.getxattr(root / OUTER_NAME, k).decode() for k in ['user.library-file-id', 'user.library-file-version']}
    need(observed_xattrs == {'user.library-file-id': library['library_file_id'], 'user.library-file-version': '0'}, 'actual Library xattrs observed')
    materialized = parse((root / 'MATERIALIZED_METADATA.json').read_bytes())
    need(materialized['original_run'] == RUN and materialized['original_job'] == JOB
         and materialized['inner_members'] == materialized['materialized_file_count'] == 1124,
         'root materialization record independently corroborated')
    # Actual full Git/body checks, without interpreting any archived executable.
    rows = {r['path']: r for r in authority['bootstrap_tree']['tree'] if r['type'] == 'blob'}
    need(len(rows) == 936, '936 actual bootstrap Git blobs')
    need(set(rows) == {n[len(BOOT):] for n in blobs if n.startswith(BOOT)}, 'all bootstrap originals actually exported')
    need(recursive_tree(rows) == authority['bootstrap_tree']['sha'], 'recomputed exact bootstrap subtree')
    body_rows = []
    for path, row in sorted(rows.items()):
        data = blobs[BOOT + path]
        need(row['mode'] == '100644' and row['size'] == len(data)
             and row['sha'] == git_object('blob', data), 'actual bootstrap Git byte/mode:' + path)
        need(stat.S_IMODE(infos[BOOT + path].external_attr >> 16) == 420, 'original bootstrap ZIP permission:' + path)
        body_rows.append({'path': path, 'mode': row['mode'], **identity(data)})
    pins = parse(blobs[BOOT + 'gate_pins.json'])
    need(pins['enabled'] is True and pins['activation_blockers'] == [], 'actual enabled reviewed activation')
    need(len(pins['files']) == 935 and set(pins['files']) == set(rows) - {'gate_pins.json'}, '935 exact operative pin paths')
    for path, h in pins['files'].items():
        need(sha(blobs[BOOT + path]) == h, 'operative pinned original bytes:' + path)
    review_bytes = blobs[BOOT + pins['control_review']['file']]
    prior_review = parse(review_bytes)
    need(set(pins['control_review']) == {'file', 'sha256'} and sha(review_bytes) == pins['control_review']['sha256'], 'exact genuine review descriptor')
    need(prior_review == authority['prior_review'], 'actual operative original equals genuine prior control review')
    need(prior_review['approved_immutable_input_sha256'] == {k: v for k, v in pins['files'].items() if k != 'INDEPENDENT_CONTROL_REVIEW.json'},
         'all934 immutable original approvals still exact at activation')
    for path, h in prior_review['approved_code_sha256'].items():
        need(sha(blobs[BOOT + path]) == h, 'unchanged approved original code:' + path)
    need(len(prior_review['approved_code_sha256']) == 7, 'seven genuine code approvals')
    workflow = blobs[BOOT + 'WORKFLOW.yml']
    need(sha(workflow) == prior_review['approved_workflow_sha256'], 'approved workflow exact')
    live_path = 'workflows/' + pins['proposed_workflow'].split('/')[-1]
    live = next(r for r in authority['github_tree']['tree'] if r['path'] == live_path)
    need(live['sha'] == git_object('blob', workflow) and live['size'] == len(workflow) and live['mode'] == '100644', 'live workflow actual Git bytes equal sealed workflow')
    need(b'timeout-minutes: 150' in workflow, 'original outer150 minute bound')
    need(pins['new_scope'] == {'accepted_inputs': 38, 'new_modules': 1, 'new_endpoints': 1, 'native_stages': 3}, 'exact38/1/1/3 scope')
    need(pins['limits'] == {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}, 'exact original process limits')
    claim = parse(blobs[BOOT + 'ACTUAL_NATIVE_CLAIM.json'])['task']
    need(claim['taskId'] == 'p196-r64-five-nine-eighth-first-native-38-1-1' and claim['agentNumber'] == 64
         and claim['owner'] == 'bowen' and claim['fence'] == pins['native_task_fence'] == 2
         and claim['updatedAt'] == 1798248291324 and claim['expiresAt'] == 1798249191324
         and claim['status'] == 'active' and claim['resultEventId'] is None, 'historical genuine original fence2 snapshot')
    preservation = parse(blobs[BOOT + 'ORIGINAL38_BASELINE_PRESERVATION.json'])
    baseline_rows = {r['path']: r for r in authority['prior_baseline_tree']['tree'] if r['type'] == 'blob'}
    need(len(baseline_rows) == len(preservation['files']) == 855, '855 complete historical baseline bodies')
    need(recursive_tree(baseline_rows) == authority['prior_baseline_tree']['sha'], 'actual historical855 subtree recomputed')
    need({r['path'] for r in preservation['files']} == set(baseline_rows), 'complete historical855 mapping')
    for row in preservation['files']:
        old = baseline_rows[row['path']]
        data = blobs[BOOT + row['current_preserved_path']]
        need(old['sha'] == row['git_blob_sha1'] == git_object('blob', data)
             and old['size'] == row['bytes'] == len(data) and old['mode'] == row['mode'] == '100644'
             and row['sha256'] == sha(data), 'full historical baseline preservation:' + row['path'])
    # Strict console transport of originals; no regeneration of missing output.
    frames = []
    for number, line in enumerate(raw_job.decode().splitlines(), 1):
        match = re.search(r'P196_EVIDENCE_JSON\s+(\{.*\})$', line)
        if match:
            frames.append((number, parse(match.group(1))))
    need(len(frames) == 25, 'exact25 original console frames')
    kinds = collections.Counter(f['kind'] for _, f in frames)
    need(kinds == {'file': 6, 'chunk': 18, 'complete': 1}, 'six files/eighteen chunks/completion census')
    file_rows = [f for _, f in frames if f['kind'] == 'file']
    complete = next(f for _, f in frames if f['kind'] == 'complete')
    need(len({f['path'] for f in file_rows}) == 6, 'projected paths unique')
    projection_rows = []
    for row in file_rows:
        path = row['path']
        chunks = [f for _, f in frames if f['kind'] == 'chunk' and f['path'] == path]
        need(len(chunks) == row['chunks'], 'projected chunk count:' + path)
        assembled = bytearray()
        for i, chunk in enumerate(chunks):
            data = base64.b64decode(chunk['base64'], validate=True)
            need(chunk['index'] == i and chunk['offset'] == len(assembled), 'original chunk order/offset:' + path + ':' + str(i))
            need(len(data) == chunk['bytes'] and sha(data) == chunk['sha256'], 'original chunk SHA/length:' + path + ':' + str(i))
            assembled.extend(data)
        data = bytes(assembled)
        need(data == blobs[path] and len(data) == row['bytes'] and sha(data) == row['sha256'], 'console full bytes equal sealed original:' + path)
        need(row['crc32'] == f'{zlib.crc32(data) & 0xffffffff:08x}' and row['original_zip_mode'] == stat.S_IMODE(infos[path].external_attr >> 16), 'console CRC/mode:' + path)
        projection_rows.append({'path': path, **identity(data), 'chunks': len(chunks), 'crc32': row['crc32'], 'original_zip_mode': row['original_zip_mode']})
    need([f['path'] for f in complete['files']] == [f['path'] for f in file_rows], 'completion file order exact')
    for expected, actual in zip(complete['files'], file_rows):
        need(all(actual[k] == v for k, v in expected.items()), 'completion exact file descriptor:' + actual['path'])
    need(complete['transport_complete'] is True and complete['all_expected_members_present'] is False
         and complete['recorded_job_status'] == 'failure' and complete['native_acceptance_claimed'] is False,
         'transport completed but proof failed without acceptance')
    missing = {r['path'] for r in complete['missing_files']}
    need(missing == {OBJECT, NATIVE + 'evidence/OuterElevenFiveNineEighthFirstSupport.official_replay.log',
                    NATIVE + 'evidence/OuterElevenFiveNineEighthFirstSupport.imported_audit.log'}, 'exact missing new object/replay/audit outputs')
    need(all(p not in blobs for p in missing) and all(x['reason'] == 'absent_from_preserved_original' for x in complete['missing_files']), 'absence corroborated by whole original archive')
    need(set(complete['expected_paths']) == {f['path'] for f in file_rows} | missing, 'nine expected paths fully accounted')
    need(complete['original_inner_archive']['sha256'] == sha(raw_inner) and complete['original_inner_archive']['bytes'] == len(raw_inner), 'projection sealed inner original binding')
    for key in ['native_proof_processes', 'extractor_network_requests', 'hosted_same_artifact_downloads', 'original_provider_acquisition_requests']:
        need(complete[key] == 0, 'projection did not execute/acquire:' + key)
    # Preserved receipt, all four restoration frames, original providers and nulls.
    run = parse(blobs[RUN_PATH])
    need(run['schema'] == 'p196-r64-five-nine-eighth-native-v1-receipt' and run['status'] == 'failed', 'native receipt explicit failure')
    need(run['source_commit'] == HEAD and run['pins_sha256'] == sha(blobs[BOOT + 'gate_pins.json']), 'actual native receipt bootstrap binding')
    need(run['scope'] == pins['new_scope'] and run['accepted_import_count'] == 38, 'actual receipt scope')
    need(run['runtime'] == pins['runtime'], 'actual runtime receipt descriptor equals genuine approved runtime')
    need(run['targets'] == [] and len(run['stages']) == 1 and run['native_processes_started'] == run['native_launch_attempts'] == 1, 'one failed compile only; no accepted targets')
    for field in ['old_source_compilations', 'old_replays', 'canonical_key_updates', 'old_seventh_source_compilations', 'old_seventh_replays',
                  'old_middle_source_compilations', 'old_middle_replays', 'old_five_nine_source_compilations', 'old_five_nine_replays', 'version_probes']:
        need(run[field] == 0, 'actual zero:' + field)
    need(run['canonical_activation'] is False and run['original_compiler_binary_sha256'] is None
         and run['original_full_std_inventory'] is None and run['original_unknown_runtime_fields_preserved'] is True, 'original unknown fields preserved without invented authority')
    levels = {38: '', 37: 'original37/', 36: 'original37/original36/', 35: 'original37/original36/original35/'}
    manifests, intakes, input_bindings, graphs = {}, {}, {}, {}
    for count, prefix in levels.items():
        manifest_bytes = blobs[BOOT + prefix + 'accepted_imports.json']
        manifest = manifests[count] = parse(manifest_bytes)
        intake_path = NATIVE + 'evidence/imports/' + prefix + 'intake.json'
        intake = intakes[count] = parse(blobs[intake_path])
        need(intake['status'] == 'passed' and intake['native_commands_run'] == 0, 'original input frame passed without proof:' + str(count))
        need(intake['manifest_sha256'] == sha(manifest_bytes), 'intake exact original manifest:' + str(count))
        rows_by_module = {r['module']: r for r in manifest['imports']}
        actual_by_module = {r['module']: r for r in intake['modules']}
        need(len(rows_by_module) == len(manifest['imports']) == count and len(actual_by_module) == len(intake['modules']) == count
             and set(rows_by_module) == set(actual_by_module), 'exact module set:' + str(count))
        snapshot = {m.replace('.', '/') + '.olean': r['object']['sha256'] for m, r in rows_by_module.items()}
        need(intake['object_snapshot'] == snapshot, 'complete original object snapshot:' + str(count))
        expected_run_snapshot = run['accepted_import_snapshot'] if count == 38 else run['original' + str(count) + '_import_snapshot']
        need(expected_run_snapshot == snapshot, 'receipt original objects exactly intake:' + str(count))
        bindings, graph = [], {}
        for module, wanted in rows_by_module.items():
            row = actual_by_module[module]
            for field, authority_field in [('original_acceptance', 'original_acceptance'), ('source_provider', 'source'), ('object_provider', 'object')]:
                need(row[field] == wanted[authority_field], 'preserved provider/acceptance:' + str(count) + ':' + module + ':' + field)
            need(row['imports'] == wanted['imports'], 'original import inventory:' + str(count) + ':' + module)
            for kind in ['source', 'object']:
                need(row[kind + '_sha256'] == wanted[kind]['sha256'] and row[kind + '_bytes'] == wanted[kind]['bytes'], 'original input identity:' + str(count) + ':' + module + ':' + kind)
            path = row['source_path'].removeprefix('/home/runner/work/_temp/')
            need(row['source_path'].startswith('/home/runner/work/_temp/') and path in blobs, 'original source actually retained:' + str(count) + ':' + module)
            need(len(blobs[path]) == row['source_bytes'] and sha(blobs[path]) == row['source_sha256'], 'original source bytes:' + str(count) + ':' + module)
            need(stat.S_IMODE(infos[path].external_attr >> 16) == 292, 'original source current readonly mode:' + str(count) + ':' + module)
            actual_imports = strip_imports(blobs[path].decode())
            need(actual_imports == row['imports'], 'actual retained source imports:' + str(count) + ':' + module)
            graph[module] = actual_imports
            need({x for x in actual_imports if x.startswith('P196.')}.issubset(rows_by_module), 'actual accepted closure closed:' + str(count) + ':' + module)
            need(all(x.startswith('P196.') or x == 'Std' for x in actual_imports), 'only original declared Std external import:' + str(count) + ':' + module)
            if count == 38:
                obj = module.replace('.', '/') + '.olean'
                need(run['accepted_import_links'][obj] == {'target': row['object_path'], 'object_sha256': row['object_sha256']}, 'actual readonly link identity:' + module)
            bindings.append({'module': module, 'source_archive_member': path, 'source': identity(blobs[path]),
                             'current_original_zip_mode': stat.S_IMODE(infos[path].external_attr >> 16),
                             'object_identity': {'bytes': row['object_bytes'], 'sha256': row['object_sha256']},
                             'original_acceptance': row['original_acceptance'], 'source_provider': row['source_provider'], 'object_provider': row['object_provider']})
        input_bindings[str(count)] = {'manifest': identity(manifest_bytes), 'intake': identity(blobs[intake_path]),
                                     'modules': bindings, 'object_snapshot': snapshot, 'source_graph': graph}
        graphs[count] = graph
    for count in [36, 37, 38]:
        smaller = {r['module']: r for r in manifests[count - 1]['imports']}
        larger = {r['module']: r for r in manifests[count]['imports']}
        need(all(larger[m] == r for m, r in smaller.items()), 'complete original rows unchanged:' + str(count - 1) + '->' + str(count))
        need(len(set(larger) - set(smaller)) == 1, 'exact accepted one-object extension:' + str(count))
        parent_intake = NATIVE + 'evidence/imports/' + levels[count - 1] + 'intake.json'
        need(intakes[count]['original' + str(count - 1) + '_intake_sha256'] == sha(blobs[parent_intake]), 'nested intake byte link:' + str(count))
        need(intakes[count]['original_trace_key_fields_preserved'] is True and intakes[count]['canonical_key_updates'] == 0, 'no new original keys:' + str(count))
    for count, name in [(36, 'middle'), (37, 'five_nine'), (38, 'seventh')]:
        need(intakes[count][name + '_current_mode'] == 292, 'actual read-only current mode:' + name)
        need(intakes[count][name + '_compilations'] == intakes[count][name + '_replays'] == 0, 'no accepted component execution:' + name)
    need(intakes[36]['middle_original_modes'] is None and intakes[37]['five_nine_original_modes'] is None, 'unknown historical original modes remain null')
    need(intakes[38]['seventh_original_modes'] == {'source': 420, 'object': 420}, 'known seventh original0644 separate from current0444')
    receipts = intakes[35]['receipts']
    need(len(receipts) == 22, '22 restored original authority receipts')
    for receipt in receipts:
        path = receipt['path'].removeprefix('/home/runner/work/_temp/')
        need(path in blobs and len(blobs[path]) == receipt['bytes'] and sha(blobs[path]) == receipt['sha256'], 'original trace/authority receipt bytes:' + path)
        target = manifests[35]
        for part in receipt['manifest_pointer'].split('/')[1:]:
            target = target[int(part)] if isinstance(target, list) else target[part.replace('~1', '/').replace('~0', '~')]
        need(target == receipt['provider'], 'literal original provider pointer:' + receipt['manifest_pointer'])
    need(intakes[35]['records'] == [] and intakes[35]['context_conflicts'] == [], 'original35 records/conflicts preserved empty')
    # Recompute the exact declared runtime inventory representation; do not load binaries.
    runtime_bytes = blobs[BOOT + 'runtime_manifest.json']
    need(sha(runtime_bytes) == RUNTIME_SHA, 'runtime manifest original bytes')
    runtime_manifest = parse(runtime_bytes)
    expected_runtime = {row['path']: row for row in runtime_manifest['files']}
    need(len(expected_runtime) == 5145 and collections.Counter(r['type'] for r in expected_runtime.values()) == {'file':4672, 'directory':461, 'symlink':12}, 'complete original runtime declared counts')
    need(sha(json.dumps(expected_runtime, sort_keys=True, separators=(',', ':')).encode()) == RUNTIME_RECORDS_SHA, 'independently recomputed original runtime representation SHA')
    need(all('mode' not in row for row in expected_runtime.values() if row['type'] == 'symlink'), 'twelve original symlink modes remain unknown')
    def check_runtime(state, label):
        need(state['status'] == 'passed' and state['manifest_sha256'] == RUNTIME_SHA
             and state['declared_records'] == 5145 and state['actual_entries'] == 5151
             and state['declared_regular_files'] == 4672, 'original full runtime guard:' + label)
        need(state['expected_records_sha256'] == state['actual_records_sha256'] == RUNTIME_RECORDS_SHA,
             'runtime pre/post exact representation:' + label)
        need(state['missing'] == state['extra'] == state['changed'] == [], 'runtime no missing/extra/changed:' + label)
        parents = state['hydrator_parent_directories']
        need(set(parents) == {'runtime/checker','runtime/system-libraries','runtime/system-libraries/usr',
                             'runtime/system-libraries/usr/lib','runtime/system-libraries/usr/lib/x86_64-linux-gnu','runtime/toolchain'}, 'six actual runtime parent directories:' + label)
        need(all(row == {'path': path, 'type':'directory','mode':493} for path,row in parents.items()), 'runtime actual parent modes:' + label)
    stage = run['stages'][0]
    for label, state in [('before',run['runtime_inventory_before_native']), ('stage',stage['postcheck']['runtime']),
                         ('latest',run['latest_postcheck']['runtime']), ('failure',run['failure_runtime_postcheck'])]:
        check_runtime(state, label)
    for label, state in [('stage',stage['postcheck']), ('latest',run['latest_postcheck'])]:
        need(state['status'] == 'passed' and state['accepted_import_count'] == state['actual_link_count'] == 38
             and state['new_object_hashes'] == {} and state['failures'] == [] and state['mode_failures'] == [], 'complete input/link guard:' + label)
        for name, count in [('restored_objects',38),('original35_objects',35),('original36_objects',36),('original37_objects',37)]:
            need(state[name] == {'status':'passed','count':count}, 'all restoration root preservation:' + label + ':' + name)
    need(run['failure_postcheck']['status'] == 'passed' and run['failure_postcheck']['accepted_import_count'] == 38
         and run['failure_postcheck']['actual_link_count'] == 38 and run['failure_postcheck']['new_object_hashes'] == {}
         and run['failure_postcheck']['failures'] == [], 'exception-path input/link verification')
    for field in ['failure_import_modes','failure_original35_modes','failure_original36_modes','failure_original37_modes']:
        need(run[field] == {'status':'passed'}, 'failure path current modes:' + field)
    expected_command = ['/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean', '-j1','-s65536',
                        '-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','-o',
                        '/home/runner/work/_temp/' + OBJECT, MODULE.replace('.', '/') + '.lean']
    need(stage['module'] == MODULE and stage['stage'] == 'compile' and stage['command'] == expected_command
         and stage['cwd'] == '/home/runner/work/_temp/' + NATIVE + 'lean', 'exact failed original compile command/cwd')
    need(stage['status'] == 'failed' and stage['returncode'] == 1 and stage['seconds'] == 3.6269612549999692
         and stage['log_sha256'] == sha(blobs[COMPILE]), 'exact failed compile receipt')
    need(run['failure'] == 'Actual stage failure: OuterElevenFiveNineEighthFirstSupport.compile', 'failed native status propagated')
    # Full original type and failed diagnostics: static source/audit only, not an audit run.
    target = pins['targets'][0]
    need(len(pins['targets']) == 1 and target['module'] == MODULE and target['endpoints'] == [ENDPOINT], 'exact single declared module and endpoint')
    need(blobs[BOOT + target['source_file']] == blobs[SOURCE] and blobs[BOOT + target['audit_file']] == blobs[AUDIT], 'original staged source/audit equal approved bootstrap')
    source = blobs[SOURCE].decode()
    audit = blobs[AUDIT].decode()
    source_auth = pins['source_authorities']['EighthFirstSupport']
    source_review_data = blobs[BOOT + source_auth['review']['file']]
    need(identity(source_review_data)['sha256'] == source_auth['review']['sha256'] and len(source_review_data) == source_auth['review']['bytes'], 'genuine diagnostic source review exact bytes')
    source_review = parse(source_review_data)
    need(source_auth['source_commit'] == '0c9f9417e78e473966f052bcfeff9d3faeb0c668'
         and source_auth['review_commit'] == 'c41cb39d67297f12bbfd4144d2ec1cc808e60f36', 'current diagnostic source authority, not historical old source')
    need(source_review['full_audit_text'] == audit, 'complete literal audit matches genuine source approval')
    start = source.index('theorem actual196_0001000_eleven_five_nine_eighth_first_support')
    header = source[start:source.index(' := by', start)]
    tel = header[header.index('('):header.index(') :\n') + 1]
    names = binder_names(tel)
    expected_names = ['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree','hFifth','hSixth']
    need(names == expected_names and len(names) == 19 and len([x for x in names if x.startswith('h')]) == 16, 'original complete nineteen binders/sixteen premises')
    audit_tel = audit[audit.index('example') + len('example'):audit.index(') :\n') + 1]
    need(tel.strip() == audit_tel.strip(), 'literal source/audit complete telescope equal')
    need(source_review['literal_full_type'].strip() in header or header.strip().endswith(source_review['literal_full_type'].strip()), 'complete original source type matches genuine literal review')
    need(source_review['literal_expanded_audit_type'].strip() in audit, 'full expanded predicate audit remains exact')
    need('set_option maxRecDepth 1024' in source and 'set_option maxRecDepth 100000' not in source, 'actual one-option recursion diagnostic source')
    need(strip_imports(source) == target['source_imports'] and strip_imports(audit) == target['audit_imports'], 'actual source/audit imports exact')
    graph = dict(graphs[38]); graph[MODULE] = target['source_imports']
    need(run['source_graph'] == graph and len(graph) == 39, 'actual39-node source graph equals restored source texts')
    log = blobs[COMPILE].decode()
    error_matches = list(re.finditer(r'(?m)^P196/Actual196NongrowthAdjacency/OuterElevenFiveNineEighthFirstSupport\.lean:(\d+):(\d+): error: ([^\n]*)', log))
    errors = []
    for i,m in enumerate(error_matches):
        end = error_matches[i+1].start() if i+1 < len(error_matches) else len(log)
        errors.append({'line':int(m.group(1)), 'column':int(m.group(2)), 'first_line':m.group(3), 'exact_text':log[m.start():end]})
    counts = collections.Counter(e['line'] for e in errors)
    need(set(counts) == {78,100,110,165,203} and counts[165] == 1, 'concrete original diagnostics at exact five source sites')
    need(all('maximum recursion depth has been reached' in e['exact_text'] for e in errors if e['line'] != 165), 'four exact recursion failure sites')
    mismatch = next(e for e in errors if e['line'] == 165)
    need('1 = (x % 10 + (x + a) % 10 + b) / 10' in mismatch['exact_text'] and '1 = (9 + b) / 10' in mismatch['exact_text'], 'literal original hB application type mismatch')
    axiom_match = re.search(re.escape("'" + ENDPOINT + "' depends on axioms:") + r'\s*\[([^\]]*)\]', log)
    actual_recovery_axioms = [v.strip() for v in axiom_match.group(1).split(',')] if axiom_match else []
    need(actual_recovery_axioms == ['propext', 'sorryAx', 'Classical.choice', 'Quot.sound'], 'compiler recovery axioms explicitly rejected')
    need(not re.search(r'\b(sorry|admit|axiom|native_decide)\b', source), 'original source contains no explicit admission/native_decide')
    # No inspection of actual host compiler or accepted binaries is performed.
    checksum = {'schema':1, 'status':'PASS_ORIGINAL_FAILURE_CUSTODY_DATA_ONLY', 'checks':len(CHECKS),
                'passed':len(CHECKS), 'failed':[], 'check_rows':CHECKS}
    diagnostics = {'schema':1, 'compile_command':stage['command'], 'cwd':stage['cwd'],
                   'returncode':1, 'seconds':stage['seconds'], 'compile_log':identity(blobs[COMPILE]),
                   'error_entries':len(errors), 'error_counts_by_source_line':dict(sorted(counts.items())),
                   'errors':errors, 'recovery_axioms':['propext','sorryAx','Classical.choice','Quot.sound'],
                   'native_acceptance':False, 'reason':'Failed source with compiler-recovery sorryAx; no new object, replay, or imported audit.'}
    summary = {'schema':1, 'status':'FAILED_ORIGINAL_COMPILE_NO_ACCEPTANCE', 'original_run':RUN, 'original_job':JOB,
               'attempt':1, 'head':HEAD, 'artifact_id':ARTIFACT, 'scope':pins['new_scope'],
               'outer':identity(raw_outer), 'inner':identity(raw_inner), 'joblog':identity(raw_job),
               'archive_members':len(members), 'export_payloads':len(exported['members']), 'bootstrap_files':936,
               'historical_baseline_files':855, 'operative_pins':935, 'approved_immutable_inputs':934,
               'console_frames':25,'console_files':6,'console_chunks':18,'expected_projection_paths':9,
               'missing_new_outputs':sorted(missing), 'stage':stage, 'targets':[], 'accepted_new_objects':[],
               'source':identity(blobs[SOURCE]),'audit':identity(blobs[AUDIT]),'run_receipt':identity(blobs[RUN_PATH]),
               'public_binders':19,'public_premises':16,'endpoint':ENDPOINT,
               'error_entries':len(errors),'error_counts_by_source_line':dict(sorted(counts.items())),
               'recovery_sorryAx_rejected':True,'all_four_original_input_guards_passed':True,
               'runtime_declared':5145,'runtime_total_entries':5151,'runtime_records_sha256':RUNTIME_RECORDS_SHA,
               'old_proof_compilations':0,'old_replays':0,'canonical_key_updates':0,
               'original_fence_snapshot':claim,'historical_snapshot_is_current_live_lease':False,
               'library_file_id':library['library_file_id'],'library_version':0,'observed_library_xattrs':observed_xattrs,
               'root_original_job_log_requests':1,'root_original_artifact_requests':1,
               'reviewer_original_requests':0,'reviewer_native_processes':0,'reviewer_model_execution':0,
               'data_checks':len(CHECKS), 'qualifications':[
                   'The reviewer previously independently reviewed these controls, but did not author the original mathematical source or perform the original provider collection.',
                   'Custody is verification of the authenticated original data, not a repeated native run or new mathematical source approval.',
                   'The old accepted object roots and runtime binaries were intentionally not exported. Their original full before/after guards and exact source/provider/trace records are checked without claiming a new local binary audit.',
                   'The two declared historical bootstrap object copies remain original historical evidence and are not new native outputs.',
                   'The original fence2 issuance remains exact. The parent later reported a same-owner fence3 after expiry; that bookkeeping is not another native run.',
                   'The full original imported audit text is preserved, but imported-audit execution did not occur after the compile failure.',
                   'TRANSFER_PRIVATE.json is not opened, included, or published; no original provider endpoint is called.'
               ]}
    derived = {
        'OUTCOME.json': summary,
        'EXACT_DIAGNOSTICS.json': diagnostics,
        'ARCHIVE_INVENTORY.json': {'schema':1,'outer':identity(raw_outer),'inner':identity(raw_inner),'members':members},
        'BOOTSTRAP_BINDINGS.json': {'schema':1,'head':HEAD,'subtree':authority['bootstrap_tree']['sha'],'files':body_rows,'historical_baseline':preservation},
        'INPUT_PRESERVATION.json': {'schema':1,'interpretation':'Original source/receipt verification; no accepted proof reexecution or fresh provider acquisition. Original modes/nulls are preserved verbatim.','roots':input_bindings,
                                    'runtime_manifest':identity(runtime_bytes),'runtime_records_sha256':RUNTIME_RECORDS_SHA,
                                    'runtime_record_counts':{'files':4672,'directories':461,'symlinks_without_mode':12,'hydrator_parents':6}},
        'PROJECTION_BINDINGS.json': {'schema':1,'frames':25,'chunks':18,'files':projection_rows,'completion':complete,
                                     'chunk_records':[{k:v for k,v in f.items() if k!='base64'} for _,f in frames if f['kind']=='chunk']},
        'FULL_TYPE_BINDING.json': {'schema':1,'source_header':header,'source_full_type':source_review['literal_full_type'],
                                  'full_expanded_audit_type':source_review['literal_expanded_audit_type'],'full_audit_text':audit,
                                  'binder_names':names,'endpoint':ENDPOINT,'source':identity(blobs[SOURCE]),'audit':identity(blobs[AUDIT]),
                                  'actual_source_authority':source_auth,'native_imported_audit_executed':False},
        'VERIFICATION_RESULTS.json': checksum
    }
    packet = out / 'packet'
    packet.mkdir(exist_ok=True)
    for name, value in derived.items():
        (packet/name).write_bytes(dump(value))
    # Exact original bytes selected for durable public evidence. Full ZIP remains
    # in its already saved Library object; the full body inventory binds the rest.
    selected = [SOURCE,AUDIT,COMPILE,RUN_PATH,EXPORT,'r64-five-nine-eighth-first-bootstrap.log',
                'r64-five-nine-eighth-first-native-controller.log',
                'r64-five-nine-eighth-first-runtime-bootstrap-status.json',
                'r64-five-nine-eighth-first-runtime-hydration.json',
                'r64-five-nine-eighth-first-runtime-hydration.log',
                'runtime-evidence/export_receipt.json','runtime-evidence/job_outcomes.json']
    selected += [NATIVE+'evidence/imports/'+prefix+'intake.json' for prefix in levels.values()]
    for name in selected:
        target_path = packet/'original'/name
        target_path.parent.mkdir(parents=True,exist_ok=True)
        target_path.write_bytes(blobs[name])
    for name in ['ORIGINAL_METADATA.json','MATERIALIZED_METADATA.json','LIBRARY_RECEIPT.json','ORIGINAL_JOB.log']:
        (packet/name).write_bytes((root/name).read_bytes())
    development_history = []
    for path in sorted(out.glob('verifier_attempt_*.json')):
        original = path.read_bytes()
        record = parse(original)
        development_history.append({'local_file':path.name, **identity(original), 'status':record['status'],
                                    'error':record['error'], 'completed_checks':record['completed_checks']})
    (packet/'VERIFIER_DEVELOPMENT_HISTORY.json').write_bytes(dump({'schema':1,
        'qualification':'Unpublished data-verifier schema assumptions were corrected against actual provider job fields, external Std graph edges, and multiline axiom rendering. No original body was changed or native proof rerun.',
        'incomplete_attempts':development_history,'final_script':identity(Path(__file__).read_bytes())}))
    (packet/'AUTHENTICATED_GIT_METADATA.json').write_bytes((out/'authority.json').read_bytes())
    (packet/'verify_original.py').write_bytes(Path(__file__).read_bytes())
    review = {'schema':1,'status':'PASS_INDEPENDENT_ORIGINAL_FAILURE_CUSTODY',
              'reviewer':'/root/uniform_gluing','original_parent':HEAD,'evidence_root':EVIDENCE_ROOT,
              'original_result':'FAILED_COMPILE; no accepted endpoint/object/replay/audit',
              'independence':summary['qualifications'][:2], 'verification':{'checks':len(CHECKS),'failed':[],
              'archive_members':1124,'export_payloads':1123,'actual_git_bootstrap_files':936,'historical_original_files':855,
              'input_roots':[38,37,36,35],'runtime_declared_records':5145,'runtime_actual_entries':5151,
              'full_telescope_binders':19,'premises':16,'console_frames':25,'chunks':18,'full_console_files':6},
              'original_runtime_and_input_preservation': 'All original stage, latest, and failure-path guards are passed and joined to their exact pinned provider/source/runtime representations. This review does not recreate unexported binaries.',
              'diagnostic_summary':{'source_lines':dict(sorted(counts.items())),'errors':len(errors),
                  'recursion_sites':[78,100,110,203],'application_mismatch_site':165,'sorryAx_rejected':True},
              'exact_failed_command':expected_command,'root_acquisitions':{'joblog':1,'artifact':1},
              'reviewer_actions':{'original_requests':0,'archived_code_execution':0,'native_processes':0,'model_execution':0,'ref_mutation':0},
              'qualifications':summary['qualifications'], 'blocking_custody_findings':[]}
    (packet/'INDEPENDENT_CUSTODY_REVIEW.json').write_bytes(dump(review))
    record = {p.relative_to(packet).as_posix(): {'mode':'100644', **identity(p.read_bytes())}
              for p in sorted(packet.rglob('*')) if p.is_file()}
    (packet/'EVIDENCE_MANIFEST.json').write_bytes(dump({'schema':1,'parent':HEAD,'evidence_root':EVIDENCE_ROOT,
        'files':record,'omitted_from_self_manifest':['EVIDENCE_MANIFEST.json'],
        'all_selected_original_bytes_exact':True,'full_zip_preserved_in_library':library['library_file_id']}))
    print(json.dumps({'status':'PASS','checks':len(CHECKS),'files':len(record)+1,'error_counts':dict(sorted(counts.items())),
                      'packet':str(packet),'outcome':identity((packet/'OUTCOME.json').read_bytes()),
                      'review':identity((packet/'INDEPENDENT_CUSTODY_REVIEW.json').read_bytes())}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--original', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        main(args.original, args.output)
    except Exception as error:
        attempt = {'schema':1,'status':'VERIFIER_INCOMPLETE_NO_CUSTODY_APPROVAL','error':repr(error),
                   'completed_checks':len(CHECKS),'checks':CHECKS}
        args.output.mkdir(parents=True,exist_ok=True)
        h = sha(dump(attempt))[:16]
        (args.output/('verifier_attempt_'+h+'.json')).write_bytes(dump(attempt))
        raise
