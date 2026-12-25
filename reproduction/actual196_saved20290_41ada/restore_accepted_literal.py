#!/usr/bin/env python3
"""Restore the exact accepted SavedRup20279Literal object; never invoke a proof tool."""
import hashlib
import json
import os
from pathlib import Path

MODULE = 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20279Literal'
SOURCE = '600749ab0c285e19bffe7a3d1528c881d2199301f9734102a9ca77088ea0ffd6'
OBJECT = '4209711952d24cf7df37283d2e10ac39ea2f6e234f785bdf3aaa6080ad1241e4'
COMPILE = '09640824614533da7a6e81fdb43fc81c39002baa191791e725cef127b87ce8fe'
OFFICIAL = '19de3918b9ab8ae3c1ed48030c0c4ce5d99b583f34cc18bfd9c08312a34c94ae'
PRIMARY = 'a5e49f6cbc538b78c5ce1030e802ca17dd512f546ac9be1a1321cf618493c253'
READBACK = '7901347863dd1d4d02dc150ccb15d1bf71e977ce6bf7d7c55c749999b7a2c948'
ENDPOINTS = ['Agent104.DFASafety.Native22Refutation.SavedRup20279Literal.' + x
             for x in ['literal_unsat']]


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
    root = package / 'accepted/saved20279_literal'
    pins = plan['accepted_literal']
    need(pins['module'] == MODULE and pins['source_sha256'] == SOURCE and
         pins['object_sha256'] == OBJECT and pins['official_receipt_sha256'] == OFFICIAL and
         pins['original_run_id'] == 51698913118 and pins['original_artifact_id'] == 17814016772,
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
    need(digest(source) == SOURCE and digest(obj) == OBJECT and obj.stat().st_size == 1902328,
         'Accepted pattern source/object mismatch')
    need(compiled['status'] == 'COMPILER_SUCCESS' and compiled['returncode'] == 0 and
         compiled['module'] == MODULE and compiled['source_sha256'] == SOURCE and
         compiled['object_sha256'] == OBJECT and compiled['object_bytes'] == 1902328 and
         digest(root / 'compile/compiler.log') == compiled['compiler_log_sha256'] and
         digest(root / 'compile/source.lean.snapshot') == SOURCE,
         'Original accepted compilation does not match')
    need(official['status'] == 'PASS' and official['module'] == MODULE and
         official['endpoints'] == ENDPOINTS and official['source_recompile'] is False and
         official['before'] == official['after'] == pins['accepted_closure'] and
         len(official['before']) == 1 and official['checker_sha256'] == plan['checker_sha256'] and
         official['compiler_sha256'] == plan['compiler_sha256'],
         'Original accepted replay closure differs')
    need([s['stage'] for s in official['steps']] ==
         ['official_kernel_replay', 'imported_axiom_audit'], 'Original accepted stages differ')
    for step in official['steps']:
        need(step['returncode'] == 0 and
             digest(root / 'official' / (step['stage'] + '.log')) == step['log_sha256'],
             'Original accepted stage/log differs')
    need(primary['status'] == 'PASS_TWO_NEW_MODULES_SIX_ENDPOINTS_ONE_ORIGINAL_BINDING' and
         primary['github_run_id'] == '51698913118' and primary['github_run_attempt'] == 1 and
         primary['source_commit'] == '0548a90b22ea99bde36e4ecdd73e741159989786' and
         readback['status'] == 'PASS_ORIGINAL_TWO_MODULE_SIX_ENDPOINT_ACCEPTANCE' and
         readback['artifact_id'] == 17814016772 and readback['primary_receipt_sha256'] == PRIMARY,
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
    return {'status': 'READY_EXACT_ACCEPTED_LITERAL_NO_PROOF', 'module': MODULE,
            'source_sha256': SOURCE, 'object_sha256': OBJECT,
            'original_compile_receipt_sha256': COMPILE,
            'original_official_receipt_sha256': OFFICIAL,
            'original_primary_receipt_sha256': PRIMARY,
            'original_run_id': 51698913118, 'original_artifact_id': 17814016772,
            'accepted_closure_modules': 1, 'proof_calls': 0,
            'old_import_builds': 0, 'old_official_replays': 0}
