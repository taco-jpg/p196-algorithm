#!/usr/bin/env python3
"""Restore the exact accepted Pattern19502Reuse object; never invoke a proof tool."""
import hashlib
import json
import os
from pathlib import Path

MODULE = 'P196.FoldedDFAMonitor.Native22Refutation.Pattern19502Reuse'
SOURCE = '13c3fe0d4b75dd956e996a3eaea15307d991f77922052e39e9e22d9abf12567d'
OBJECT = '3b5a25545989ad3c871deda85475c57dcd3ed0b06d83265fa1c215cb2db51f2f'
COMPILE = 'cf7a4897abead99977d9c64db41074c7ca13ee60fc645f34c338e44b88a9812e'
OFFICIAL = '07a72289cf877591cff9fa33fb4e7b8499e50ab3a7f4337a041676cfa3b16af6'
PRIMARY = '1afb04f56f59e7a7303431967e4fe6525ab144aadd3995d1d242a55c6aef7b6e'
READBACK = '6712e2d09ba14983243917671972f4df05830d965ba07fc87880476c286821a1'
ENDPOINTS = ['Agent104.DFASafety.Native22Refutation.Pattern19502Reuse.' + x
             for x in ['donor_formula_binding', 'formula_unsat', 'signed_instance']]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def load(path, expected):
    need(path.is_file() and not path.is_symlink() and digest(path) == expected,
         'Exact accepted receipt differs: ' + str(path))
    return json.loads(path.read_text())


def copy_exact(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        need(target.is_file() and not target.is_symlink() and
             digest(target) == digest(source) and target.stat().st_size == source.stat().st_size,
             'Existing accepted input differs: ' + str(target))
        return
    with source.open('rb') as inp, target.open('xb') as out:
        while block := inp.read(1024 * 1024):
            out.write(block)
        out.flush()
        os.fsync(out.fileno())
    need(digest(target) == digest(source), 'Restored accepted bytes differ')


def restore(package, plan, base):
    root = package / 'accepted/pattern19502'
    pins = plan['accepted_pattern']
    need(pins['module'] == MODULE and pins['source_sha256'] == SOURCE and
         pins['object_sha256'] == OBJECT and pins['official_receipt_sha256'] == OFFICIAL and
         pins['original_run_id'] == 51680451827 and pins['original_artifact_id'] == 17806721867,
         'Accepted pattern provenance differs')
    for row in pins['files']:
        rel = Path(row['path'])
        need(not rel.is_absolute() and '..' not in rel.parts, 'Relative accepted path required')
        f = root / rel
        need(f.is_file() and not f.is_symlink() and f.stat().st_size == row['bytes'] and
             digest(f) == row['sha256'], 'Accepted pattern payload differs: ' + str(rel))
    compiled = load(root / 'compile/receipt.json', COMPILE)
    official = load(root / 'official/receipt.json', OFFICIAL)
    primary = load(root / 'primary_receipt.json', PRIMARY)
    readback = load(root / 'readback.json', READBACK)
    source, obj = root / 'source.lean', root / 'module.olean'
    need(digest(source) == SOURCE and digest(obj) == OBJECT and obj.stat().st_size == 68848,
         'Accepted pattern source/object mismatch')
    need(compiled['status'] == 'COMPILER_SUCCESS' and compiled['returncode'] == 0 and
         compiled['module'] == MODULE and compiled['source_sha256'] == SOURCE and
         compiled['object_sha256'] == OBJECT and compiled['object_bytes'] == 68848 and
         digest(root / 'compile/compiler.log') == compiled['compiler_log_sha256'] and
         digest(root / 'compile/source.lean.snapshot') == SOURCE,
         'Original accepted compilation does not match')
    need(official['status'] == 'PASS' and official['module'] == MODULE and
         official['endpoints'] == ENDPOINTS and official['source_recompile'] is False and
         official['before'] == official['after'] == pins['accepted_closure'] and
         len(official['before']) == 11 and official['checker_sha256'] == plan['checker_sha256'] and
         official['compiler_sha256'] == plan['compiler_sha256'],
         'Original accepted replay closure differs')
    need([s['stage'] for s in official['steps']] ==
         ['official_kernel_replay', 'imported_axiom_audit'], 'Original accepted stages differ')
    for step in official['steps']:
        need(step['returncode'] == 0 and
             digest(root / 'official' / (step['stage'] + '.log')) == step['log_sha256'],
             'Original accepted stage/log differs')
    need(primary['status'] == 'PASS_TWO_NEW_MODULES_EIGHT_ENDPOINTS_ONE_ORIGINAL_BINDING' and
         primary['github_run_id'] == '51680451827' and primary['github_run_attempt'] == 1 and
         primary['source_commit'] == 'cdd8168ce5fec7ae9a865b5e715e8097fae4d13e' and
         readback['status'] == 'PASS_ORIGINAL_TWO_MODULE_EIGHT_ENDPOINT_ACCEPTANCE' and
         readback['artifact_id'] == 17806721867 and readback['primary_receipt_sha256'] == PRIMARY,
         'Original accepted run binding differs')
    rows = [r for r in primary['completed_modules'] if r['module'] == MODULE]
    need(len(rows) == 1 and rows[0]['source_sha256'] == SOURCE and
         rows[0]['object_sha256'] == OBJECT and rows[0]['compile_receipt_sha256'] == COMPILE and
         rows[0]['official_receipt_sha256'] == OFFICIAL and
         rows[0]['status'] == 'COMPILE_OFFICIAL_REPLAY_AXIOM_PASS' and
         rows[0]['endpoints'] == ENDPOINTS, 'Original completed row differs')
    for module, row in pins['accepted_closure'].items():
        need(plan['accepted_imports'][module] == row, 'Accepted closure plan mismatch')
        if module != MODULE:
            stem = base.joinpath(*module.split('.'))
            need(digest(stem.with_suffix('.lean')) == row['source'] and
                 digest(stem.with_suffix('.olean')) == row['object'],
                 'A pre-existing accepted donor import differs: ' + module)
    target = base.joinpath(*MODULE.split('.'))
    copy_exact(source, target.with_suffix('.lean'))
    copy_exact(obj, target.with_suffix('.olean'))
    return {'status': 'READY_EXACT_ACCEPTED_PATTERN_NO_PROOF', 'module': MODULE,
            'source_sha256': SOURCE, 'object_sha256': OBJECT,
            'original_compile_receipt_sha256': COMPILE,
            'original_official_receipt_sha256': OFFICIAL,
            'original_primary_receipt_sha256': PRIMARY,
            'original_run_id': 51680451827, 'original_artifact_id': 17806721867,
            'accepted_closure_modules': 11, 'proof_calls': 0,
            'old_import_builds': 0, 'old_official_replays': 0}
