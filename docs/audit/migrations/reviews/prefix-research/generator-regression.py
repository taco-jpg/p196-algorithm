from pathlib import Path
import hashlib, importlib.util, json, os, re, subprocess, sys

ROOT = Path('/workspace/scratch/0e60c83795ff/p196-algorithm')
EVIDENCE = Path(__file__).resolve().parent
BASE = '4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1'
MAP_PATH = ROOT.parent / 'lean-path-map.json'
PATH_MAP = json.loads(MAP_PATH.read_text())
MODULE_MAP = {p[5:-5].replace('/', '.'): q[5:-5].replace('/', '.') for p, q in PATH_MAP.items() if p.endswith('.lean')}
PYTHON = sys.executable
COMMANDS = []
CHECKS = []

def sha(data):
    return hashlib.sha256(data).hexdigest()

def baseline(path):
    return subprocess.check_output(['git', 'show', BASE + ':' + path], cwd=ROOT)

def imported(data, mapping=MODULE_MAP):
    return re.sub(rb'^import ([A-Za-z0-9_.]+)$', lambda m: b'import ' + mapping.get(m[1].decode(), m[1].decode()).encode(), data, flags=re.M)

def without_imports(data):
    return re.sub(rb'^import [^\n]+\n', b'', data, flags=re.M)

def run(label, command):
    result = subprocess.run(command, cwd='/', capture_output=True, text=True, env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'})
    (EVIDENCE / (label + '.stdout')).write_text(result.stdout)
    (EVIDENCE / (label + '.stderr')).write_text(result.stderr)
    COMMANDS.append({'label': label, 'command': command, 'cwd': '/', 'exit_code': result.returncode, 'stdout': label + '.stdout', 'stderr': label + '.stderr'})
    assert result.returncode == 0, (label, result.stdout, result.stderr)

def compare(label, old_bytes, actual_path, old_path, new_path, mapping=MODULE_MAP):
    actual = actual_path.read_bytes()
    expected = imported(old_bytes, mapping)
    assert actual == expected, (label, old_path, new_path, sha(actual), sha(expected))
    assert without_imports(actual) == without_imports(old_bytes), (label, 'proof/provenance content changed', old_path)
    CHECKS.append({'case': label, 'old_path': old_path, 'new_path': new_path, 'baseline_sha256': sha(old_bytes), 'generated_sha256': sha(actual), 'expected_transformed_sha256': sha(expected), 'equal_after_exact_import_remap': True, 'all_nonimport_bytes_identical': True})

old_forward = EVIDENCE / 'original_gen_lean_walks.py'
old_delay = EVIDENCE / 'original_gen_lean.py'
old_forward.write_bytes(baseline('sprint/agent-01/gen_lean_walks.py'))
old_delay.write_bytes(baseline('sprint/agent-05/tools/gen_lean.py'))
new_forward = ROOT / 'research/prefixes/forward-core/gen_lean_walks.py'
new_delay = ROOT / 'research/prefixes/delay-witnesses/tools/gen_lean.py'
for path in [new_forward, new_delay]:
    compile(path.read_bytes(), str(path), 'exec')

# Recover every saved walk from the registered baseline source. Reconstruct
# the ignored TSV target fields using the existing literal reference step.
spec = importlib.util.spec_from_file_location('forward_reference', ROOT / 'research/prefixes/forward-core/ref.py')
ref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ref)
start_source = baseline('lean/P196/Sprint/Agent01/W8Start.lean').decode()
start_text = re.search(r'def start8 : List Nat := \[([^\]]+)\]', start_source)[1]
start = [int(x) for x in start_text.split(',')]
walks = []
for i in range(16):
    data = baseline(f'lean/P196/Sprint/Agent01/W8Data{i:03d}.lean').decode()
    for prefix_text, bits_text in re.findall(r'\(\[([0-9,]+)\], \[([0-9,]*)\]\)', data):
        prefix = prefix_text.replace(',', '')
        bits = bits_text.replace(',', '')
        target = list(start)
        for bit in bits:
            target = ref.forward_prefix(target, int(bit))
        assert len(target) == 8 and target[0] >= 1 and all(x <= 9 for x in target)
        assert ''.join(map(str, target[:4])) == prefix
        walks.append((prefix, bits, target))
assert len(walks) == 3145 and len({x[0] for x in walks}) == 3145
walk_file = EVIDENCE / 'recovered_walks8.tsv'
walk_file.write_text(''.join(f'{p}\t{len(bits)}\t{",".join(map(str, target))}\t{bits}\n' for p, bits, target in walks))
old_out = EVIDENCE / 'forward8-original'
new_out = EVIDENCE / 'forward8-relocated'
run('forward8-original', [PYTHON, '-B', str(old_forward), '8', str(walk_file), start_text, '25', '8', str(old_out)])
run('forward8-relocated', [PYTHON, '-B', str(new_forward), '8', str(walk_file), start_text, '25', '8', str(new_out)])
expected_files = []
for name in ['W8Start.lean', *[f'W8Data{i:03d}.lean' for i in range(16)], 'W8Final.lean']:
    old_path = 'lean/P196/Sprint/Agent01/' + name
    original = baseline(old_path)
    assert (old_out / name).read_bytes() == original, ('baseline forward regeneration mismatch', name)
    new_path = PATH_MAP[old_path]
    relative = new_path.split('WidthEightForward/', 1)[1]
    expected_files.append(relative)
    compare('forward8-full', original, new_out / relative, old_path, new_path)
assert sorted(str(p.relative_to(new_out)) for p in new_out.rglob('*.lean')) == sorted(expected_files)
print('PASS forward width8: 3145 valid retained walks; 18 exact regenerated modules')

# Regenerate all saved delay data at original parameters and compare against
# the exact historical Lean sources after only the authoritative import map.
delay_dir = ROOT / 'research/prefixes/delay-witnesses/data'
for mod, table, threshold, chunk, title, count in [
    ('Over100', 'max_delay_P4.tsv', '100', '20', 'Four-digit prefixes with a realized delay above 100', 23),
    ('Sharp', 'sharp_P4.tsv', '-1', '300', 'Certified four-digit ancestry bounds attained by real seeds', 6),
]:
    old_dir = EVIDENCE / (mod + '-original'); old_dir.mkdir(exist_ok=True)
    new_dir = EVIDENCE / (mod + '-relocated')
    args = [str(delay_dir / table), threshold]
    trailing = [mod, '--chunk-size', chunk, '--title', title]
    run(mod + '-original', [PYTHON, '-B', str(old_delay), *args, str(old_dir), *trailing])
    run(mod + '-relocated', [PYTHON, '-B', str(new_delay), *args, str(new_dir), *trailing])
    expected_files = []
    for name in [*[f'{mod}C{i:02d}.lean' for i in range(count)], mod + '.lean']:
        old_path = 'lean/P196/Sprint/Agent05/' + name
        original = baseline(old_path)
        assert (old_dir / name).read_bytes() == original, ('baseline delay regeneration mismatch', name)
        new_path = PATH_MAP[old_path]
        relative = new_path.split('DelayBounds/', 1)[1]
        expected_files.append(relative)
        compare(mod + '-full', original, new_dir / relative, old_path, new_path)
    assert sorted(str(p.relative_to(new_dir)) for p in new_dir.rglob('*.lean')) == sorted(expected_files)
    print(f'PASS {mod}: {count + 1} exact regenerated modules')

# A different width keeps all original emitted declarations; only the source
# family and chunk locations differ. Project an existing valid width8 walk
# through the existing reference function, using its actual inward carry.
prefix, bits8, target8 = walks[0]
state8 = list(start)
bits7 = []
state7 = state8[:7]
for bit in bits8:
    inward = ref.high_digits(state8[7:], int(bit))[0]
    bits7.append(str(inward))
    state7 = ref.forward_prefix(state7, inward)
    state8 = ref.forward_prefix(state8, int(bit))
    assert state7 == state8[:7]
assert ''.join(map(str, state7[:4])) == prefix
walk7 = EVIDENCE / 'projected_walk7.tsv'
walk7.write_text(f'{prefix}\t{len(bits7)}\t{",".join(map(str,state7))}\t{"".join(bits7)}\n')
old7 = EVIDENCE / 'forward7-original'; new7 = EVIDENCE / 'forward7-relocated'
for label, generator, out in [('forward7-original', old_forward, old7), ('forward7-relocated', new_forward, new7)]:
    run(label, [PYTHON, '-B', str(generator), '7', str(walk7), ','.join(map(str,start[:7])), '1', '1', str(out)])
generic_forward_map = {**MODULE_MAP, 'P196.Sprint.Agent01.W7Start': 'P196.Obstructions.PrefixMethods.Width7Forward.W7Start', 'P196.Sprint.Agent01.W7Data000': 'P196.Obstructions.PrefixMethods.Width7Forward.WitnessData.Part000'}
for old_name, new_name in [('W7Start.lean','W7Start.lean'),('W7Data000.lean','WitnessData/Part000.lean'),('W7Final.lean','W7Final.lean')]:
    compare('forward7-generic', (old7/old_name).read_bytes(), new7/new_name, old_name, new_name, generic_forward_map)
print('PASS generic forward width7: valid saved-walk projection; 3 equivalent modules')

# A new delay module retains old namespaces and all proofs while using its
# documented sibling witness directory.
small_table = EVIDENCE/'generic_delay.tsv'
rows = (delay_dir/'sharp_P4.tsv').read_text().splitlines()
small_table.write_text('\n'.join(rows[:3])+'\n')
old_custom = EVIDENCE/'custom-original'; old_custom.mkdir(exist_ok=True)
new_custom = EVIDENCE/'custom-relocated'
for label, generator, out in [('custom-original',old_delay,old_custom),('custom-relocated',new_delay,new_custom)]:
    run(label,[PYTHON,'-B',str(generator),str(small_table),'-1',str(out),'Custom','--chunk-size','1'])
generic_delay_map={**MODULE_MAP,**{f'P196.Sprint.Agent05.CustomC{i:02d}':f'P196.Obstructions.PrefixMethods.DelayBounds.CustomWitnesses.Part{i:02d}' for i in range(2)}}
for old_name,new_name in [('CustomC00.lean','CustomWitnesses/Part00.lean'),('CustomC01.lean','CustomWitnesses/Part01.lean'),('Custom.lean','Custom.lean')]:
    compare('delay-custom-generic',(old_custom/old_name).read_bytes(),new_custom/new_name,old_name,new_name,generic_delay_map)
print('PASS generic delay module: 3 equivalent modules')

result={
    'status':'passed', 'baseline_commit':BASE,
    'path_map':str(MAP_PATH), 'path_map_sha256':sha(MAP_PATH.read_bytes()),
    'generator_sha256':{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in [new_forward,new_delay]},
    'forward_retained_walks':len(walks), 'canonical_generated_modules':49,
    'generic_generated_modules':6, 'commands':COMMANDS,'comparisons':CHECKS,
    'lean_executed':False,
    'scope':'Generator relocation and exact output preservation, not a new Lean compilation or acceptance receipt.'
}
(EVIDENCE/'results.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS 49 canonical and 6 generic module comparisons; proof/provenance bytes unchanged')
