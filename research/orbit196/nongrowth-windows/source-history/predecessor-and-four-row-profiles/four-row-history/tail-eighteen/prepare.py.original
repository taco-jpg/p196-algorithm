from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
base = root.parent / 'four-history-tail-nine-native'
module = 'P196.Direct196Nongrowth.FourHistoryTailEighteenContinuation'
source = root / 'sources' / Path(module.replace('.', '/') + '.lean')

def meta(path):
    path = Path(path)
    size = path.stat().st_size
    sha256 = hashlib.sha256()
    git_blob = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    with path.open('rb') as stream:
        while chunk := stream.read(1024 * 1024):
            sha256.update(chunk)
            git_blob.update(chunk)
    return {'path': str(path), 'bytes': size,
            'sha256': sha256.hexdigest(), 'git_blob': git_blob.hexdigest()}

original_plan = json.loads((base / 'PLAN.json').read_text())
closure = original_plan['accepted_closure']
for provider in closure:
    for kind in ('source', 'object'):
        actual = meta(provider[kind]['path'])
        for field in ('bytes', 'sha256', 'git_blob'):
            assert actual[field] == provider[kind][field], (provider['module'], kind, field)
    imports = re.findall(r'^import (.+)$', Path(provider['source']['path']).read_text(), re.M)
    imports = [name for line in imports for name in line.split()]
    if 'imports' in provider:
        assert imports == provider['imports'], provider['module']
    provider['imports'] = imports
    for kind, directory, suffix in (('object', 'objects', '.olean'),):
        destination = root / directory / Path(provider['module'].replace('.', '/') + suffix)
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.is_symlink():
            assert destination.resolve() == Path(provider[kind]['path']).resolve()
        else:
            assert not destination.exists()
            destination.symlink_to(provider[kind]['path'])
modules = {entry['module'] for entry in closure}
assert all(name == 'Std' or name in modules for entry in closure for name in entry['imports'])
for directory in ('logs', 'original', 'audit'):
    (root / directory).mkdir(exist_ok=True)
(root / 'objects/P196/Direct196Nongrowth').mkdir(parents=True, exist_ok=True)

text = source.read_text()
def body(name):
    start = text.index('def ' + name + ' ')
    start = text.index(':=', start) + 2
    end = text.index('\n\n', start)
    return text[start:end].strip()

def expand_profile(name, substitutions):
    value = body(name)
    value = re.sub(r'\b(r|q|p|R|Q|P)\b',
                   lambda match: substitutions.get(match.group(), match.group()), value)
    for row in ('r', 'q', 'p'):
        expression = substitutions.get(row, row)
        value = value.replace('wordPrefix ' + expression + ' 5',
                              '[' + ','.join(expression + ' ' + str(i) for i in range(5)) + ']')
    return '(' + value + ')'

def public_header(name):
    start = text.index('theorem ' + name + '\n')
    end = text.index(' := by', start)
    return text[start:end].replace('theorem ' + name, 'example', 1)

raw_name = 'raw_tail_eighteen_sixth_profile'
canonical_name = 'canonical_o100209_tail_eighteen_sixth_profile'
raw = public_header(raw_name)
raw = raw.replace('QPSixth q p Q P', expand_profile('QPSixth', {}))
raw = raw.replace('RSixth r q R', expand_profile('RSixth', {}))
raw += ' := by\n  exact ' + raw_name + ' r q p R Q P hr hq hp hR hQ hP hRProfile hQProfile hQFour hPBackFive hMapRQ hMapQP\n'

canonical = public_header(canonical_name)
substitutions = {'r': '(columnSum r R)', 'q': '(columnSum q Q)', 'p': '(columnSum p P)'}
canonical = canonical.replace('QPSixth (columnSum q Q) (columnSum p P) Q P',
                              expand_profile('QPSixth', substitutions))
canonical = canonical.replace('RSixth (columnSum r R) (columnSum q Q) R',
                              expand_profile('RSixth', substitutions))
for row, width in [('q', 'Q'), ('p', 'P')]:
    canonical = canonical.replace('wordPrefix (columnSum ' + row + ' ' + width + ') 6',
        '[' + ','.join('columnSum ' + row + ' ' + width + ' ' + str(i) for i in range(6)) + ']')
canonical += ' := by\n  exact ' + canonical_name + ' n t hn ht r q p o R Q P O hr hq hp ho hO hWord hQGrowth hQTail\n'
def external_profile(name, path, substitutions):
    provider_text = Path(path).read_text()
    start = provider_text.index('def ' + name + ' ')
    start = provider_text.index(':=', start) + 2
    end = provider_text.index('\n\n', start)
    value = provider_text[start:end].strip()
    return '(' + re.sub(r'\b(' + '|'.join(substitutions) + r')\b',
                         lambda match: substitutions[match.group()], value) + ')'

r_provider = root.parent / 'q18r-native/sources/P196/Direct196Nongrowth/QEighteenOneNineZeroRParents.lean'
q_provider = root.parent / 'p9-survivors-native/sources/P196/Direct196Nongrowth/PNineTenTenNineQSurvivors.lean'
raw = raw.replace('RProfile r R 18', external_profile('RProfile', r_provider,
    {'r': 'r', 'N': 'R', 'w': '18'}))
raw = raw.replace('GrowingSurvivorProfile q Q 9', external_profile('GrowingSurvivorProfile', q_provider,
    {'q': 'q', 'N': 'Q', 'z': '9'}))
canonical = canonical.replace('RProfile (columnSum r R) R 18', external_profile('RProfile', r_provider,
    {'r': '(columnSum r R)', 'N': 'R', 'w': '18'}))
canonical = canonical.replace('GrowingSurvivorProfile (columnSum q Q) Q 9',
    external_profile('GrowingSurvivorProfile', q_provider,
        {'q': '(columnSum q Q)', 'N': 'Q', 'z': '9'}))
audit = root / 'audit/ImportedAudit.lean'
audit.write_text('import ' + module + '\n'
    'open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap\n'
    'open SevenColumnProjection P196.Direct196Nongrowth.PNineTenTenNineQSurvivors\n'
    'open P196.Direct196Nongrowth.QEighteenOneNineZeroRParents\n'
    'open ' + module + '\n'
    'set_option autoImplicit false\nset_option Elab.async false\n' + raw + '\n' + canonical + '\n'
    '#print axioms ' + raw_name + '\n#print axioms ' + canonical_name + '\n')
original = root / 'original/FourHistoryTailEighteenContinuation.lean'
if not original.exists():
    original.write_bytes(source.read_bytes())
plan = {'schema': 'p196-four-history-tail-eighteen-first-native-v1',
    'module': module, 'source': meta(source), 'audit': meta(audit),
    'accepted_closure': closure, 'runtime': original_plan['runtime'],
    'dependency_execution': 0, 'source_verification_status': 'UNCOMPILED',
    'environment': {'LEAN_PATH': str(root / 'objects'), 'LEAN_SYSROOT': '/tmp/lean-4.19.0-linux'},
    'bounds': {'address_space_bytes': 8*1024**3, 'wall_seconds_per_stage': 1200, 'threads': 1},
    'endpoints': [{'name': module + '.' + raw_name, 'arguments': 18},
                  {'name': module + '.' + canonical_name, 'arguments': 20}],
    'new_inverse_or_rank_enumeration': 0, 'source_changes': 0,
    'ownership': 'root531, p196-531-o100209-sixth-column-two-arm-continuation/f1'}
for key in ('compiler', 'official_checker'):
    actual = meta(plan['runtime'][key]['path'])
    for field in ('bytes', 'sha256', 'git_blob'):
        assert actual[field] == plan['runtime'][key][field], (key, field)
(root / 'PLAN.json').write_text(json.dumps(plan, indent=2) + '\n')
print(json.dumps({'source': plan['source'], 'audit': plan['audit'],
                  'accepted_providers': len(closure), 'provider_executions': 0}, indent=2))
