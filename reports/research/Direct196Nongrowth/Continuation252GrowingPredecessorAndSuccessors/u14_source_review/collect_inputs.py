#!/usr/bin/env python3
"""Read-only input collection for the independent paired-U14 source review.

This reads the two complete frozen packets and exact existing source context.
It never imports a source builder, executes Lean, reads object bytes, or calls a
provider. The compressed JSON retains every original UTF-8 input body.
"""
import argparse
import base64
import hashlib
import json
import zlib
from pathlib import Path


def pin(b):
    if isinstance(b, str):
        b = b.encode('utf-8')
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('workspace')
    ap.add_argument('output')
    args = ap.parse_args()
    root = Path(args.workspace)
    relative = {
        'generic_packet': 'research_cache/paired_fourteen_successor/generic/SOURCE_PACKET.json',
        'actual_packet': 'research_cache/paired_fourteen_successor/actual/SOURCE_PACKET.json',
        'admission250': 'research_cache/paired_fourteen_successor_review/admission250.json',
        'foundation': 'research_cache/actual_mirrored_paired_exit_native/attempt1/work/P196/Foundations/LychrelDigitSums.lean',
        'paired_first_exit': 'research_cache/actual_mirrored_paired_exit_native/attempt1/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedFirstExit.lean',
    }
    data = {'schema': 'p196-paired-u14-independent-review-inputs-v1', 'inputs': {}}
    for key, path in relative.items():
        raw = (root / path).read_bytes()
        text = raw.decode('utf-8')
        assert text.encode('utf-8') == raw
        data['inputs'][key] = {'origin_path': path, **pin(raw), 'content': text}
    raw = (json.dumps(data, ensure_ascii=False, indent=2) + '\n').encode('utf-8')
    envelope = {'schema': 'p196-complete-utf8-inputs-zlib-base64-v1', 'uncompressed': pin(raw),
                'encoding': 'zlib-base64', 'data': base64.b64encode(zlib.compress(raw, 9)).decode('ascii'),
                'qualification': 'Complete original input bodies, not excerpts. No binary or native acquisition.'}
    out = (json.dumps(envelope, ensure_ascii=False, indent=2) + '\n').encode('utf-8')
    dest = Path(args.output)
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(out)
    assert zlib.decompress(base64.b64decode(json.loads(dest.read_bytes())['data'])) == raw
    print(json.dumps({'raw_inputs': pin(raw), 'compressed_inputs': pin(out),
                      'input_count': len(data['inputs'])}, sort_keys=True))


if __name__ == '__main__':
    main()
