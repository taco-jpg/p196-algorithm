#!/usr/bin/env python3
"""Metadata-only correction and source freeze; no target program is loaded."""
from pathlib import Path
import hashlib
import json
import shutil

ROOT = Path('/tmp/p196_numeric_completeness_batch_41ada')
SOURCE = ROOT / 'inert_packet_0001'
OUT = ROOT / 'inert_packet_0002'

def identity(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + '\n')

assert not OUT.exists()
shutil.copytree(SOURCE, OUT)
history = OUT / 'history/author_renderer_caption_0001'
history.mkdir()
for name in ['binding/render_bound_batch.js', 'derivations/binding__render_bound_batch.js.json',
             'source_preparation.json', 'plan.unbound.json', 'source_manifest.json']:
    target = history / name
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(SOURCE / name, target)
shutil.copyfile(ROOT / 'authoring_execution_0001.json', history / 'authoring_execution_0001.json')

path = OUT / 'binding/render_bound_batch.js'
old = path.read_text()
before = 'stages:3,endpoints:11,old_import_compiles:0,old_proof_replays:0,'
after = 'stages:2,endpoints:4,old_import_compiles:0,old_proof_replays:0,'
assert old.count(before) == 1
position = old.index(before)
new = old.replace(before, after)
assert new[:position] + before + new[position + len(after):] == old
path.write_text(new)
delta = {'old': before, 'new': after, 'count': 1, 'positions': [position],
         'result_positions': [position], 'before_sha256': identity(old)['sha256'],
         'after_sha256': identity(new)['sha256']}
dpath = OUT / 'derivations/binding__render_bound_batch.js.json'
d = json.loads(dpath.read_text())
d['operations'].append(delta)
d['operation_count'] += 1
d['replacement_count'] += 1
d['output'] = identity(new)
inverse = new
for edit in reversed(d['operations']):
    for at in reversed(edit['result_positions']):
        assert inverse[at:at + len(edit['new'])] == edit['new']
        inverse = inverse[:at] + edit['old'] + inverse[at + len(edit['new']):]
assert inverse == (OUT / d['parent_path']).read_text()
write(dpath, d)
write(OUT / 'derivations/author_renderer_caption_correction.json', {
    'schema': 'p196-author-only-renderer-result-count-correction-v1',
    'status': 'SOURCE_ONLY_CORRECTED_BEFORE_REVIEW_OR_EXECUTION',
    'original_packet': 'history/author_renderer_caption_0001',
    'finding': 'The inert renderer return caption retained parent counts 3/11; all stage guards already used 2/4.',
    'operations': [delta], 'exact_inverse': True, 'subject_calls': 0,
    'renderer_calls': 0, 'compiler_calls': 0, 'checker_calls': 0,
    'no_target_outcome_claimed': True})
prep_path = OUT / 'source_preparation.json'
prep = json.loads(prep_path.read_text())
for row in prep['derivations']:
    if row['output_path'] == 'binding/render_bound_batch.js':
        row['operation_count'] += 1
        row['replacement_count'] += 1
prep['author_renderer_caption_correction'] = 'derivations/author_renderer_caption_correction.json'
write(prep_path, prep)
shutil.copyfile(Path(__file__), OUT / 'authoring/finalize_inert_source_0001.py')
plan_path = OUT / 'plan.unbound.json'
plan = json.loads(plan_path.read_text())
plan['renderer_sha256'] = identity(new)['sha256']
plan['frozen_source_files'] = [
    {'path': str(p.relative_to(OUT)), **identity(p.read_bytes())}
    for p in sorted(OUT.rglob('*')) if p.is_file()
    and str(p.relative_to(OUT)) not in {'plan.unbound.json', 'source_manifest.json'}]
write(plan_path, plan)
manifest = json.loads((OUT / 'source_manifest.json').read_text())
manifest['files'] = [
    {'path': str(p.relative_to(OUT)), **identity(p.read_bytes())}
    for p in sorted(OUT.rglob('*')) if p.is_file()
    and str(p.relative_to(OUT)) != 'source_manifest.json']
write(OUT / 'source_manifest.json', manifest)
print(json.dumps({'status': 'INERT_SOURCE_CAPTION_CORRECTION_FROZEN',
                  'files': len(manifest['files']) + 1,
                  'plan': identity(plan_path.read_bytes()),
                  'manifest': identity((OUT / 'source_manifest.json').read_bytes()),
                  'subject_calls': 0, 'renderer_calls': 0, 'proof_calls': 0}))
