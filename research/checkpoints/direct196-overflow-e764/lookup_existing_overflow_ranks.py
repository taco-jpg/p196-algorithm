"""Read already-published rank trees; do not regenerate any transition graph."""
import hashlib
import itertools
import json
import re
from pathlib import Path

repo = Path('/workspace/scratch/3543b220ba5b/repo')
families = [
    ('F4', 4, 'Agent124FourDigit', 'A124F4'),
    ('F5', 5, 'Agent124FourDigit', 'A124F5'),
    ('K5', 5, 'Agent124PrefixFiveSix', 'A124K5'),
    ('K6', 6, 'Agent124PrefixFiveSix', 'A124K6'),
    ('620', 6, 'Agent124Prefix620', 'A124Prefix620'),
]
result = {'status': 'READBACK_ONLY_NOT_A_NEW_PROOF', 'families': []}
for name, k, directory, prefix in families:
    root = repo / 'lean/P196' / directory
    files = sorted(root.glob(prefix + 'Data*.lean')) + [root / (prefix + 'Tree.lean')]
    table = {}
    pins = []
    for file in files:
        raw = file.read_bytes()
        pins.append({'path': str(file.relative_to(repo)), 'bytes': len(raw),
                     'sha256': hashlib.sha256(raw).hexdigest(),
                     'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()})
        for code, rank in re.findall(r'\.node\s+(\d+)\s+(\d+)', raw.decode()):
            code, rank = int(code), int(rank)
            assert code not in table or table[code] == rank
            table[code] = rank
    words = []
    for tail in itertools.product((0, 11), repeat=k-1):
        word = (11,) + tail
        code = 1
        for x in word:
            code = 19 * code + x
        words.append({'word': word, 'code': code, 'rank': table.get(code),
                      'remaining_three_prefix': word[:3] in ((11, 0, 11), (11, 11, 0))})
    item = {'name': name, 'width': k, 'node_count': len(table), 'source_files': pins,
            'words': words, 'covered_count': sum(w['rank'] is not None for w in words),
            'new_remaining_covered': [w for w in words if w['remaining_three_prefix'] and w['rank'] is not None]}
    result['families'].append(item)
    print(json.dumps({a: b for a, b in item.items() if a not in ('source_files', 'words')}))
Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2) + '\n')
