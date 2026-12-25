"""Independent text/hash/AST review. Does not import the intake or read archives."""
from pathlib import Path
import ast
import collections
import hashlib
import json
import re

BASE = Path('/workspace/scratch/ffba608bf883/p196-runtime/accepted501-preparation')
FROZEN = BASE / 'frozen'
OUT = Path(__file__).parent
counts = collections.Counter()
check_stream = hashlib.sha256()

def check(group, label, condition):
    if not condition:
        raise AssertionError((group, label))
    counts[group] += 1
    check_stream.update(json.dumps([group, label], separators=(',', ':')).encode() + b'\n')

def read(path):
    return json.loads(path.read_text())

def pin(path):
    raw = path.read_bytes()
    raw.decode('utf-8')
    return {
        'bytes': len(raw),
        'sha256': hashlib.sha256(raw).hexdigest(),
        'git_blob_sha': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
    }

binding = read(BASE / 'frozen_binding.json')
manifest = read(FROZEN / 'control_manifest.json')
config = read(FROZEN / 'cohort_binding.json')
current = read(BASE / 'actual_metadata/current_metadata_pins.json')
prior = read(BASE / 'actual_metadata/prior_history_pins.json')
observed = {}
for row in binding['files']:
    rel = row['relative_path']
    path = FROZEN / rel
    check('safe_path', rel, not Path(rel).is_absolute() and '..' not in Path(rel).parts and not path.is_symlink())
    actual = pin(path)
    check('frozen_pin', rel, all(actual[k] == row[k] for k in actual))
    check('unique_path', rel, rel not in observed)
    observed[rel] = actual
check('inventory', 'exact_actual_file_set', set(observed) == {str(p.relative_to(FROZEN)) for p in FROZEN.rglob('*') if p.is_file()})
check('inventory', 'count', len(observed) == binding['file_count'] == 1004)
check('inventory', 'bytes', sum(r['bytes'] for r in observed.values()) == binding['total_bytes'] == 97097982)
check('inventory', 'metadata_only', not any(Path(p).suffix in ('.olean', '.ilean', '.pyc') or '__pycache__' in Path(p).parts for p in observed))
check('inventory', 'manifest_count', len(manifest['files']) == 1003)
check('inventory', 'manifest_set', {r['relative_path'] for r in manifest['files']} == set(observed) - {'control_manifest.json'})
for row in manifest['files']:
    check('manifest_pin', row['relative_path'], all(observed[row['relative_path']][k] == row[k] for k in ('bytes', 'sha256', 'git_blob_sha')))
check('main_pin', 'adapter', observed['intake_reuse501.py']['sha256'] == '96e1953200d5fcb5492d6cdf3359487f82c53fd04d59d8a84422e7472e4ae5e4')
check('main_pin', 'config', observed['cohort_binding.json']['sha256'] == '8ecf35c34687d7245721ef24967d88febbcf58457c9eb8efa84ad310abc43a94')
check('main_pin', 'original35', observed['original_completion35_bindings.json']['sha256'] == 'd09bdad80832015b913fd8dea0dc1172ee7bd391f2a50cc8146eb9e2b8f613fb')
check('main_pin', 'accepted501', observed['accepted501_core.json']['sha256'] == '794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77')
check('main_pin', 'manifest', observed['control_manifest.json']['sha256'] == '2947659188bd4b2dec85dc6d9962784fec1b8138c656907c642052ce75718678')
check('main_pin', 'handoff', observed['handoff.json']['sha256'] == '6664a8b86269b838bab144bdba17a30ffdb88d01be246d8b4e0310a097f2de2c')
check('counts', 'prior_controls', len(config['prior488_files']) == 932)
for rel, expected in config['prior488_files'].items():
    got = observed['prior488/' + rel]
    check('prior_control', rel, {k: got[k] for k in ('bytes', 'sha256')} == expected == current['published_intake/' + rel])
check('history', 'all_5995_exact', config['prior_history_members'] == prior and len(prior) == 5995)
check('counts', 'current_aliases', len(config['cohort']['files']) == 686)
for alias, expected in config['cohort']['files'].items():
    check('alias', alias, {k: expected[k] for k in ('bytes', 'sha256')} == current[expected['member']])
check('counts', 'supplemental', len(config['supplemental_git_files']) == 20)
for rel, expected in config['supplemental_git_files'].items():
    check('supplemental', rel, {k: observed[rel][k] for k in ('bytes', 'sha256')} == expected)

old_text = (FROZEN / 'prior488/intake_reuse488.py').read_text()
new_text = (FROZEN / 'intake_reuse501.py').read_text()
old_ast, new_ast = ast.parse(old_text), ast.parse(new_text)
old_funcs = {n.name: n for n in old_ast.body if isinstance(n, ast.FunctionDef)}
new_funcs = {n.name: n for n in new_ast.body if isinstance(n, ast.FunctionDef)}
mapping = {'501': '488', '488': '486', 'completion35': 'completion34', 'Completion35': 'Completion34',
           'original35': 'original34', 'Original35': 'Original34', 'ORIGINAL35': 'ORIGINAL34', 'activation35': 'activation34'}
pattern = re.compile('|'.join(map(re.escape, mapping)))

def normalize_string(text):
    pins = []
    def save(match):
        pins.append(match[0])
        return '__PRESERVED_HASH_' + str(len(pins) - 1) + '__'
    text = re.sub(r'\b(?:[0-9a-f]{64}|[0-9a-f]{40})\b', save, text)
    text = pattern.sub(lambda m: mapping[m[0]], text)
    return re.sub(r'__PRESERVED_HASH_(\d+)__', lambda m: pins[int(m[1])], text)

class Normalize(ast.NodeTransformer):
    def generic_visit(self, node):
        node = super().generic_visit(node)
        for field, value in ast.iter_fields(node):
            if isinstance(value, str):
                setattr(node, field, normalize_string(value))
            elif isinstance(node, ast.Constant) and field == 'value' and type(value) is int and value in (501, 488):
                setattr(node, field, {501: 488, 488: 486}[value])
        return node

protected = ['bootstrap_pin', 'json_pin', 'history', 'file_pin', 'copy_prior_history', 'verify_prior_history',
             'verify_prior488_intake', 'check_context', 'evidence_pins', 'prepare', 'read_intake', 'main']
identity = {}
for name in protected:
    norm = Normalize().visit(ast.parse(ast.get_source_segment(new_text, new_funcs[name]))).body[0]
    old_name = normalize_string(name)
    identity[name] = ast.dump(norm, include_attributes=False) == ast.dump(old_funcs[old_name], include_attributes=False)
    check('protected_ast', name, identity[name])

def constants(tree):
    return {n.targets[0].id: n.value.value for n in tree.body if isinstance(n, ast.Assign)
            and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and isinstance(n.value, ast.Constant)}
oc, nc = constants(old_ast), constants(new_ast)
for key in ('PARSER_RELATIVE', 'BUILDER_RELATIVE'):
    check('helper_path', key, nc[key] == 'prior488/' + oc[key] and nc[key] in observed)
for key, expected in [('CONFIG_SHA', observed['cohort_binding.json']['sha256']),
                      ('ORIGINAL_BINDINGS_SHA', observed['original_completion35_bindings.json']['sha256']),
                      ('CORE501_SHA', observed['accepted501_core.json']['sha256'])]:
    check('constant', key, nc[key] == expected)

out = {
    'schema': 'p196-exact501-independent-frozen-input-review/v1',
    'status': 'PASS_TEXT_HASH_AND_AST_ONLY',
    'file_count': len(observed), 'utf8_bytes': binding['total_bytes'],
    'checks': sum(counts.values()), 'check_groups': dict(counts),
    'check_stream_sha256': check_stream.hexdigest(),
    'binding_sha256': pin(BASE / 'frozen_binding.json')['sha256'],
    'pins': binding['pins'], 'manifest': binding['manifest'], 'handoff': binding['handoff'],
    'protected_function_normalized_AST_identity': identity,
    'normalization': 'Reverse cohort/count identifiers only, preserving complete 40/64-character hash literals; no function executed.',
    'prior_control_files': 932, 'prior_history_pins': 5995, 'current_aliases': 686, 'supplemental_files': 20,
    'adapter_imports': 0, 'adapter_function_calls': 0, 'archive_reads': 0, 'object_reads': 0,
    'compiler_calls': 0, 'checker_calls': 0, 'accepted_proof_replays': 0,
}
target = OUT / 'input_pin_validation.json'
assert not target.exists()
target.write_text(json.dumps(out, indent=2, sort_keys=True) + '\n')
print(json.dumps({'status': out['status'], 'checks': out['checks'], 'sha256': pin(target)['sha256'],
                  'files': out['file_count'], 'utf8_bytes': out['utf8_bytes'], 'protected_functions': len(identity)}, indent=2))
