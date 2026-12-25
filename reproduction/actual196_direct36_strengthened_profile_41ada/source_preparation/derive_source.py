#!/usr/bin/env python3
"""Reproduce only nine frozen source-overlay files; do not import or execute them."""
import argparse
import hashlib
import json
from pathlib import Path

DERIVATION_SHA256 = '3918fe3df0159f9001ee696dd5c907e988ec9830e1d1a2800c8e701cd78d89b3'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def safe(root, relative):
    p = Path(relative)
    need(not p.is_absolute() and p.parts and '..' not in p.parts
         and p.as_posix() == relative, 'Canonical relative source path required')
    result = root / p
    need(result.resolve().is_relative_to(root.resolve()), 'Source path escaped owned root')
    return result


def checked(root, relative, pin, size=None):
    p = safe(root, relative)
    need(p.is_file() and not p.is_symlink(), 'Exact regular source file required')
    raw = p.read_bytes()
    need(sha(raw) == pin and (size is None or len(raw) == size), 'Frozen source bytes differ')
    return raw


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--packet', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    packet = args.packet.resolve()
    out = args.output.absolute()
    need(not out.exists() and not out.is_symlink(), 'Fresh overlay destination only')
    raw = checked(packet, 'source_derivation.json', DERIVATION_SHA256)
    d = json.loads(raw)
    need(d['status'] == 'UNBOUND_SOURCE_ONLY' and d['native_queries'] == 0,
         'Only the frozen unbound source delta may be reproduced')
    products = {}
    for lane in ('prefix', 'records', 'driver'):
        row = d['deltas'][lane]
        text = checked(packet, row['parent_path'], row['parent_sha256'], row['parent_bytes']).decode()
        for edit in row['edits']:
            need(text.count(edit['before']) == edit['occurrences'], 'Exact forward source occurrence count')
            text = text.replace(edit['before'], edit['after'])
        back = text
        for edit in reversed(row['edits']):
            need(back.count(edit['after']) == edit['occurrences'], 'Exact inverse source occurrence count')
            back = back.replace(edit['after'], edit['before'])
        need(sha(back.encode()) == row['parent_sha256'], 'Exact source inverse failed')
        products[row['output_path']] = text.encode()
    row = d['binding']
    original = checked(packet, row['parent_path'], row['parent_sha256'], row['parent_bytes'])
    obj = json.loads(original)
    for key, edit in row['changed'].items():
        need(obj[key] == edit['before'], 'Original structural predecessor differs')
        obj[key] = edit['after']
    for key, value in row['added'].items():
        need(key not in obj, 'Added binding key already existed')
        obj[key] = value
    binding = (json.dumps(obj, indent=2) + '\n').encode()
    inverse = json.loads(binding)
    for key, edit in row['changed'].items():
        inverse[key] = edit['before']
    for key in row['added']:
        del inverse[key]
    need((json.dumps(inverse, indent=2) + '\n').encode() == original, 'Exact binding inverse failed')
    products[row['output_path']] = binding
    for row in d['added_sources']:
        products[row['output_path']] = checked(packet, row['input_path'], row['sha256'], row['bytes'])
    pins = {row['output_path']: (row['output_sha256'], row['output_bytes'])
            for row in d['deltas'].values()}
    pins[d['binding']['output_path']] = (d['binding']['output_sha256'], d['binding']['output_bytes'])
    pins.update({row['output_path']: (row['sha256'], row['bytes']) for row in d['added_sources']})
    need(len(products) == len(pins) == 9, 'Exactly nine overlay files')
    for relative, content in products.items():
        need((sha(content), len(content)) == pins[relative], 'Generated source pin differs')
    out.mkdir(parents=True)
    for relative, content in products.items():
        p = safe(out, relative)
        p.parent.mkdir(parents=True, exist_ok=True)
        with p.open('xb') as stream:
            stream.write(content)
    print(json.dumps({'status':'EXACT_FROZEN_OVERLAY_REPRODUCED_SOURCE_ONLY',
        'files':9,'native_queries':0,'adapter_emissions':0,'proof_calls':0,'controls':0}))


if __name__ == '__main__':
    main()
