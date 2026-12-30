import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path('tools').resolve()))
from lean_source import imports
from research_catalog import OBSOLETE_OUTPUTS, OUTPUTS

receipt_path = Path('docs/history/repository/affine-module-relocations.tsv')
ledger_path = Path('docs/audit/preservation_changes.json')
imports_line = re.compile(r'^[ \t]*(?:public[ \t]+)?import[ \t]+[^\r\n]*', re.MULTILINE)
module_path = 'lean/P196/'
immutable = re.compile(r'https://github\.com/taco-jpg/p196-algorithm/(?:blob|tree)/[0-9a-f]{7,40}/[^\s<>\x60\])]+')
reason = 'Group affine run models by subject while preserving theorem bodies and existing project identities.'


def git(*args):
    return subprocess.check_output(['git', *args])


def module(path):
    return path.removeprefix('lean/').removesuffix('.lean').replace('/', '.')


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def blob_id(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


with receipt_path.open(newline='') as handle:
    moves = list(csv.DictReader(handle, delimiter='\t'))
assert len(moves) == 37
paths = {}
module_map = {}
tokens = {}
previous_layout = {
    'Agent105AffineComponents': 'AffineReturns/Components',
    'Agent105NormalizeReview': 'AffineReturns/Normalization',
    'Agent105UniformIntegerReturn': 'AffineReturns/Uniform/Integer',
    'Agent105UniformSafeReturn': 'AffineReturns/Uniform/Safe',
}
current_ledger = json.loads(ledger_path.read_bytes())
active_moves = []
for row in moves:
    before = row['old_path']
    if not Path(before).is_file():
        located = {
            entry['current_prefix'] + before[len(entry['original_prefix']):]
            for entry in current_ledger['path_mappings']
            if before.startswith(entry['original_prefix'])
            and Path(entry['current_prefix'] + before[len(entry['original_prefix']):]).is_file()
        }
        assert len(located) <= 1, (before, located)
        if located:
            before, = located
            row['old_path'] = before
    if not Path(before).is_file():
        parent, leaf = before.removeprefix(module_path).rsplit('/', 1)
        if parent in previous_layout:
            before = module_path + previous_layout[parent] + '/' + leaf.removeprefix('Agent105')
            row['old_path'] = before
    after = row['new_path'].replace('Dynamics/AffineRuns/', 'AffineReturnDynamics/RunModels/')
    assert before.startswith(module_path) and after.startswith(module_path)
    assert before.endswith('.lean') and after.endswith('.lean')
    assert before not in paths and after not in paths.values()
    if not Path(before).is_file() and row['old_path'].startswith(module_path+'Drafts/'):
        print('Draft already reorganized outside the pinned source path:', row['old_path'])
        continue
    assert Path(before).is_file() and not Path(after).exists(), (before, after)
    active_moves.append(row)
    details = git('ls-tree', 'HEAD', '--', before).split()
    row['new_path'] = after
    row['git_mode'] = details[0].decode()
    row['git_blob'] = details[2].decode()
    paths[before] = after
    module_map[module(before)] = module(after)
    for prefix in ('', 'lean/', module_path):
        tokens[before.removeprefix(prefix)] = after.removeprefix(prefix)
        old_dir = before.rsplit('/', 1)[0].removeprefix(prefix) + '/'
        new_dir = after.rsplit('/', 1)[0].removeprefix(prefix) + '/'
        assert tokens.get(old_dir, new_dir) == new_dir
        tokens[old_dir] = new_dir

assert 31 <= len(active_moves) <= 37
moves = active_moves

module_expression = re.compile(
    r'(?<![\w.])(?:' + '|'.join(map(re.escape, sorted(module_map, key=len, reverse=True))) + r')(?![\w.])'
)
path_expression = re.compile('|'.join(map(re.escape, sorted(tokens, key=len, reverse=True))))


def replace_modules(text):
    return module_expression.sub(lambda m: module_map[m[0]], text)


def replace_document_paths(text):
    replacement = []
    pos = 0
    for url in immutable.finditer(text):
        replacement.append(path_expression.sub(lambda m: tokens[m[0]], text[pos:url.start()]))
        replacement.append(url[0])
        pos = url.end()
    replacement.append(path_expression.sub(lambda m: tokens[m[0]], text[pos:]))
    return ''.join(replacement)


arguments = ['git', 'grep', '-l', '-z', '-I', '-F']
for label in sorted(set(tokens) | set(module_map)):
    arguments += ['-e', label]
scan = subprocess.run(arguments + ['--'], stdout=subprocess.PIPE, check=False)
assert scan.returncode in (0, 1)
matched = set(scan.stdout.decode().split('\0')) - {''}
exceptions = Path('docs/audit/documentation_language_exceptions.json')
frozen = {item['path'] for item in json.loads(exceptions.read_text())['exceptions']}
generated = set(OUTPUTS) | set(OBSOLETE_OUTPUTS)
pending = {}

for name in sorted(matched | paths.keys()):
    file = Path(name)
    if name in frozen or name in generated:
        continue
    if name.startswith(module_path) and file.suffix == '.lean':
        before = file.read_text()
        after = imports_line.sub(lambda line: replace_modules(line[0]), before)
        assert imports(after) == [module_map.get(item, item) for item in imports(before)], name
        assert imports_line.sub('', after) == imports_line.sub('', before), name
    elif name == 'lean/registry.json' or name.startswith('lean/registry.d/'):
        before = file.read_text()
        after = replace_modules(before)
        prior, later = json.loads(before), json.loads(after)
        if name == 'lean/registry.json':
            prior, later = prior['projects'], later['projects']
        assert prior.keys() == later.keys()
        for project in prior:
            for key in prior[project]:
                if key in ('roots', 'modules'):
                    assert later[project][key] == [module_map.get(item, item) for item in prior[project][key]], project
                if key == 'endpoints':
                    assert later[project][key] == prior[project][key], project
    elif ((name in ('README.md', 'lean/README.md') or name.startswith(('docs/', 'reports/', 'results/', 'calculation/')))
          and file.suffix in ('.md', '.markdown')
          and not name.startswith(('docs/audit/', 'docs/catalog/', 'docs/history/', 'reports/research/'))):
        before = file.read_text()
        after = replace_document_paths(before)
    elif name.startswith(('tools/', '.github/', 'calculation/')) and file.suffix in ('.py','.sh','.yml','.yaml','.toml','.cpp','.c','.h'):
        before = file.read_text()
        after = replace_document_paths(before)
    else:
        continue
    if before != after:
        assert file.read_bytes() == before.encode(), name
        pending[name] = after.encode()

guide = 'lean/README.md'
guide_text = pending.get(guide, Path(guide).read_bytes()).decode().rstrip()
nav = """
## Affine run models

- [Literal run definitions](P196/AffineReturnDynamics/RunModels/Scalars/Definitions.lean)
- [Sharp boundary examples](P196/AffineReturnDynamics/RunModels/Boundaries/SharpCutoffs.lean)
- [Parameter intervals](P196/AffineReturnDynamics/RunModels/ParameterSets/IntervalAlgebra.lean)
- [Uniform safe returns](P196/AffineReturnDynamics/RunModels/SafeReturns/UniformReturns.lean)

The [relocation receipt](../docs/history/repository/affine-module-relocations.tsv) identifies the exact preceding source paths and Git blobs.
"""
assert '\n## Affine run models\n' not in guide_text
pending[guide] = (guide_text + '\n' + nav).encode()

with Path('docs/audit/original-tree.tsv').open(newline='') as handle:
    baseline = {row['original_path']: row for row in csv.DictReader(handle, delimiter='\t')}
ledger = json.loads(ledger_path.read_bytes())
recorded_changes = {row['path']: row for row in ledger['changes']}
mappings = ledger['path_mappings']
orig_to_mapping = {row['original_prefix']:row for row in mappings}
assert len(orig_to_mapping) == len(mappings)

for current in sorted(paths.keys() | pending.keys()):
    candidates = {current} if current in baseline else set()
    for row in mappings:
        target = row['current_prefix']
        if current.startswith(target):
            original = row['original_prefix'] + current[len(target):]
            if original in baseline:
                candidates.add(original)
    assert len(candidates) <= 1, (current, candidates)
    if not candidates:
        continue
    original, = candidates
    raw = Path(current).read_bytes()
    destination = paths.get(current, current)
    existing = recorded_changes.get(original)
    if existing is not None:
        assert existing['current_path'] == current and existing['current_sha256'] == digest(raw), current
    elif current in pending:
        assert baseline[original]['git_blob_sha1'] == blob_id(raw), current
        existing = {'path': original, 'original_git_blob': baseline[original]['git_blob_sha1'], 'reason': reason}
        ledger['changes'].append(existing)
    if existing is not None:
        existing['current_path'] = destination
        existing['current_sha256'] = digest(pending.get(current, raw))
    if current != destination:
        path_record = orig_to_mapping.get(original)
        if path_record is None:
            assert not any(original.startswith(named) for named in orig_to_mapping), original
            mappings.append({'original_prefix': original, 'current_prefix': destination, 'reason': reason})
        else:
            path_record['current_prefix'] = destination
            path_record['reason'] += ' ' + reason

for original, moved in paths.items():
    dest = Path(moved)
    dest.parent.mkdir(parents=True, exist_ok=True)
    Path(original).rename(dest)
for file, content in pending.items():
    Path(paths.get(file, file)).write_bytes(content)
ledger_path.write_text(json.dumps(ledger, ensure_ascii=False, indent=2) + '\n')
with receipt_path.open('w', newline='') as handle:
    output = csv.DictWriter(handle, fieldnames=['old_path','new_path','git_mode','git_blob'], delimiter='\t', lineterminator='\n')
    output.writeheader()
    output.writerows(moves)
git('add','-A','--',*sorted(set(paths) | set(paths.values()) | {paths.get(p,p) for p in pending} | {str(ledger_path),str(receipt_path)}))
print(f'Relocated {len(paths)} modules and updated {len(pending)} known consumers.')
