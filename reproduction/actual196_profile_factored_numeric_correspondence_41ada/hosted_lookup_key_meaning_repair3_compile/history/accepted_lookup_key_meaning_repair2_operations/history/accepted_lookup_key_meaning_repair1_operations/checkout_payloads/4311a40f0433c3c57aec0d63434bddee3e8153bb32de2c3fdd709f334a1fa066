import ast, hashlib, json
from pathlib import Path
ROOT = Path('/workspace/scratch/41adaf5a294f/loop_cut_source_preparation_0001')
assert ROOT.is_dir() and not ROOT.is_symlink()
payload_raw = (ROOT / 'payload.json').read_bytes()
assert hashlib.sha256(payload_raw).hexdigest() == '5323d33fea3cde3d64b52de8abfdbf9a20b88f3ec76b051db1ae14ecf5ea748f'
DATA = json.loads(payload_raw)
records = []
parsed = {}
for name, raw in DATA['files'].items():
    blob = raw.encode('utf-8')
    pin = DATA['pins'][name]
    assert len(blob) == pin['bytes'] and hashlib.sha256(blob).hexdigest() == pin['sha256']
    path = ROOT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(blob)
    parsed[name] = ast.parse(raw, filename=name)
    records.append({'path': name, 'sha256': pin['sha256'], 'bytes': len(blob), 'syntax': 'PASS'})
unchanged = {}
for name, wanted in DATA['unchanged'].items():
    left = {n.name: n for n in parsed['parent/' + name].body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
    right = {n.name: n for n in parsed['new/' + name].body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
    for key in wanted:
        assert ast.dump(left[key], include_attributes=False) == ast.dump(right[key], include_attributes=False), (name, key)
    unchanged[name] = wanted
report = {'schema': 'p196-loop-cut-owned-source-syntax-readback-v1', 'status': 'SOURCE_SYNTAX_AND_UNCHANGED_HELPERS_PASS',
          'files': records, 'unchanged_definitions': unchanged,
          'unchanged_definition_count': sum(map(len, unchanged.values())), 'source_module_executions': 0,
          'restoration_calls': 0, 'target_installations': 0, 'compiler_calls': 0, 'checker_calls': 0, 'proof_calls': 0}
raw = (json.dumps(report, indent=2) + '\n').encode()
with (ROOT / 'source_syntax_readback.json').open('xb') as stream:
    stream.write(raw)
print(json.dumps({'status': report['status'], 'files': len(records), 'unchanged_definitions': report['unchanged_definition_count'],
                  'receipt_sha256': hashlib.sha256(raw).hexdigest(), 'receipt_bytes': len(raw), 'root': str(ROOT)}))
