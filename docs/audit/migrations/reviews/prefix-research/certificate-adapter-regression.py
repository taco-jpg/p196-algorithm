#!/usr/bin/env python3
"""Retained-source fixture checks; never invokes a rank generator or Lean."""
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
from unittest import mock

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/0e60c83795ff/p196-algorithm')
VERIFY = Path(__file__).resolve().parent
SRC = ROOT / 'research/prefixes/forward-invariant-census/src'
BASE = '47d9057dc02ac0b07aa08ad4a562e0fe93115c2f'
WORK = Path(tempfile.mkdtemp(prefix='forward-invariant-fixture-', dir=VERIFY))
CHECKS, COMMANDS = [], []


def check(name, result, **details):
    CHECKS.append({'name': name, 'passed': bool(result), **details})


def digest(data):
    return hashlib.sha256(data).hexdigest()


def original(path):
    return subprocess.check_output(['git', 'show', BASE + ':' + path], cwd=ROOT)


def module(path):
    return '.'.join(PurePosixPath(path).with_suffix('').parts[1:])


def imports(data, mapping):
    # Fixture oracle: these retained sources use one import per line.
    return re.sub(rb'(?m)^import ([A-Za-z0-9_.]+)$',
                  lambda m: b'import ' + mapping[m.group(1).decode()].encode(), data)


def run(arguments, expected=0):
    result = subprocess.run(arguments, cwd='/', capture_output=True, text=True, timeout=120)
    COMMANDS.append({'command': list(map(str, arguments)), 'returncode': result.returncode,
                     'stdout': result.stdout, 'stderr': result.stderr})
    check('command return code', result.returncode == expected,
          command_index=len(COMMANDS)-1, expected=expected, actual=result.returncode)
    return result


def main():
    input_path = VERIFY.parent / 'lean-path-map.json'
    paths = json.loads(input_path.read_text())
    old_branch = 'lean/P196/Sprint/Agent02/A124S2K8Branch.lean'
    corrected_branch = 'lean/P196/Prefixes/Decimal196/Prefix2342/WidthEightCertificate/Branch.lean'
    supplied_branch = paths[old_branch]
    paths[old_branch] = corrected_branch
    manifest = WORK / 'physical_migration.json'
    manifest.write_text(json.dumps({'schema_version': 1, 'base_commit': BASE,
        'scope': 'Regression fixture with the explicitly assigned S2K8 Branch correction.',
        'moves': [{'old_path': old, 'new_path': new} for old, new in paths.items()]}, indent=2) + '\n')
    relocated_modules = {module(old): module(new) for old, new in paths.items()}
    output_root = WORK / 'installed/lean'
    helper = SRC / 'install_generated_certificate.py'
    spec = importlib.util.spec_from_file_location('certificate_adapter', helper)
    adapter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    cert_counts = {}
    for tag, prefixes, namespace in [('S2K8', '2342', 'CertK8'), ('S2K8B', '9149,6676', 'CertK8B')]:
        expression = re.compile(r'A124' + tag + r'(?:AllRows|Branch|Data[0-9]+|Entries[0-9]*|Rows[0-9]+|Tree)\.lean')
        selected = {PurePosixPath(old).name: old for old in paths
                    if old.startswith('lean/P196/Sprint/Agent02/') and expression.fullmatch(PurePosixPath(old).name)}
        aliases = {module(old): PurePosixPath(old).stem for old in selected.values()}
        aliases.update({f'P196.Agent117P2641.{name}': name for name in adapter.FRAMEWORK})
        staged = WORK / tag
        staged.mkdir()
        expected_raw = {}
        expected_outputs = {}
        for name, old in selected.items():
            retained = original(old)
            raw = imports(retained, aliases)
            raw = raw.replace(('Sprint.Agent02.' + namespace).encode(), ('Agent124.Cert' + tag).encode())
            raw = raw.replace(adapter.RETAINED_BANNER.encode(), adapter.OLD_BANNER.encode())
            expected_raw[name] = raw
            expected_outputs[name] = imports(retained, relocated_modules)
            (staged / name).write_bytes(raw)
        # Reconstruct only the retained entry list, then exercise the actual splitter
        # before any module relocation. No width-eight search is run.
        entry_names = sorted(name for name in selected if re.fullmatch(r'A124' + tag + r'Entries[0-9]*\.lean', name))
        entry_pattern = re.compile(rb'(?:/-- [^\n]*-/\n)?def entries[0-9]+ : List \(List Nat \xc3\x97 Nat\) :=\n  \[(.*)\]\n')
        first = expected_raw[entry_names[0]]
        first_match = entry_pattern.search(first)
        items = [entry_pattern.search(expected_raw[name]).group(1) for name in entry_names]
        unsplit = first[:first_match.start()] + b'def entries00 : List (List Nat \xc3\x97 Nat) :=\n  [' + b', '.join(items) + b']\n' + first[first_match.end():]
        (staged / entry_names[0]).write_bytes(unsplit)
        for name in entry_names[1:]:
            (staged / name).unlink()
        run([sys.executable, '-I', str(SRC / 'split_entries.py'), str(staged / entry_names[0])])
        check(tag + ' original split correspondence', all((staged / name).read_bytes() == raw for name, raw in expected_raw.items()), entry_count=len(entry_names))
        args = ['--repository', str(ROOT), '--migration-map', str(manifest), '--output-root', str(output_root),
                '--width', '8', '--prefixes', prefixes, '--tag', tag, '--namespace', namespace]
        run([sys.executable, '-I', str(helper), 'preflight', *args])
        run([sys.executable, '-I', str(helper), 'install', '--generated', str(staged), *args])
        failures = []
        for name, old in selected.items():
            destination = output_root.joinpath(*PurePosixPath(paths[old]).parts[1:])
            if destination.read_bytes() != expected_outputs[name]:
                failures.append(name)
        check(tag + ' all installed bytes equal retained source with import-only relocation', not failures,
              module_count=len(selected), different=failures)
        cert_counts[tag] = len(selected)
        if tag == 'S2K8':
            before = {p.relative_to(output_root).as_posix(): digest(p.read_bytes()) for p in output_root.rglob('*.lean')}
            extra = staged / 'Unmapped.lean'
            extra.write_text('-- Deliberately unmapped regression fixture.\n')
            run([sys.executable, '-I', str(helper), 'install', '--generated', str(staged), *args], expected=2)
            extra.unlink()
            after = {p.relative_to(output_root).as_posix(): digest(p.read_bytes()) for p in output_root.rglob('*.lean')}
            check('unmapped generated file leaves all destinations unchanged', before == after)
            probe = staged / sorted(selected)[-1]
            prior = probe.read_bytes()
            probe.write_bytes(b'import Unmapped.Dependency\n' + prior)
            run([sys.executable, '-I', str(helper), 'install', '--generated', str(staged), *args], expected=2)
            probe.write_bytes(prior)
            after = {p.relative_to(output_root).as_posix(): digest(p.read_bytes()) for p in output_root.rglob('*.lean')}
            check('unmapped generated import leaves all destinations unchanged', before == after)
    bad_data = json.loads(manifest.read_text())
    for item in bad_data['moves']:
        if item['old_path'] == old_branch:
            item['new_path'] = 'lean/P196/Prefixes/Decimal196/Prefixes9149And6676/WidthEightCertificate/ranch.lean'
    bad_manifest = WORK / 'known_bad_map.json'
    bad_manifest.write_text(json.dumps(bad_data))
    rejected_root = WORK / 'rejected/lean'
    run([sys.executable, '-I', str(helper), 'preflight', '--repository', str(ROOT), '--migration-map', str(bad_manifest), '--output-root', str(rejected_root), '--width', '8', '--prefixes', '2342', '--tag', 'S2K8', '--namespace', 'CertK8'], expected=2)
    check('known Branch collision rejected without output writes', not rejected_root.exists())
    run(['bash', str(SRC / 'install_cert.sh'), '7', '123', 'Unknown', 'Unknown', '--migration-map', str(manifest), '--output-root', str(rejected_root)], expected=2)
    check('unknown shell configuration rejected before generation or installation', not rejected_root.exists())

    # The width-three generator is small (4194 states), unlike the width-eight
    # rank generator. Compare its actual output and retained data exactly.
    width3_root = WORK / 'width3/lean'
    run([sys.executable, '-I', str(SRC / 'gen_limit.py'), str(width3_root), '--repository', str(ROOT), '--migration-map', str(manifest)])
    w3_old = 'lean/P196/Sprint/Agent02/W3Data.lean'
    w3_output = width3_root.joinpath(*PurePosixPath(paths[w3_old]).parts[1:])
    w3_expected = imports(original(w3_old), relocated_modules)
    check('width-three Data and Reachability identities with unchanged generated body', w3_output.read_bytes() == w3_expected,
          expected_sha256=digest(w3_expected), actual_sha256=digest(w3_output.read_bytes()))
    check('width-three limit list unchanged', w3_output.with_name('W3-limit-words.txt').read_bytes() == original('research/prefixes/forward-invariant-census/data/W3-limit-words.txt'))

    # Exercise exact archive comparison with retained forward modules. Their
    # namespaces and provenance are never normalized.
    archive = WORK / 'forward-original'
    archive.mkdir()
    source_root = WORK / 'forward-relocated/lean'
    selected = {PurePosixPath(old).name: old for old in paths if old.startswith('lean/P196/Agent124ForwardInvariant/A124W3') and old.endswith('.lean')}
    aliases = {module(old): PurePosixPath(old).stem for old in paths if old.startswith('lean/P196/Agent124ForwardInvariant/')}
    aliases.update({f'P196.Agent117P2641.{name}': name for name in adapter.FRAMEWORK})
    for name, old in selected.items():
        retained = original(old)
        (archive / name).write_bytes(imports(retained, aliases))
        destination = source_root.joinpath(*PurePosixPath(paths[old]).parts[1:])
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(imports(retained, relocated_modules))
    compare = [sys.executable, '-I', str(SRC / 'compare_forward_sources.py'), str(archive), '--repository', str(ROOT), '--migration-map', str(manifest), '--source-root', str(source_root)]
    run(compare)
    probe = next(source_root.rglob('*.lean'))
    prior = probe.read_bytes()
    probe.write_bytes(prior + b'-- Deliberate comment change for rejection test.\n')
    run(compare, expected=1)
    probe.write_bytes(prior)
    check('archive comparison retains proof bodies, namespaces and comments', 'Archived generated bytes differ' in COMMANDS[-1]['stderr'], module_count=len(selected))

    rollback_root = WORK / 'rollback'
    rollback_root.mkdir()
    a, b = rollback_root / 'a', rollback_root / 'b'
    a.write_bytes(b'original a'); b.write_bytes(b'original b')
    replace = adapter.os.replace
    counter = [0]
    def injected_failure(source, destination):
        counter[0] += 1
        if counter[0] == 2:
            raise OSError('Injected second-file write failure')
        return replace(source, destination)
    try:
        with mock.patch.object(adapter.os, 'replace', injected_failure):
            adapter.write_transaction([(a, b'new a'), (b, b'new b')], rollback_root)
    except OSError:
        pass
    check('ordinary write failure rolls back earlier installed files', a.read_bytes() == b'original a' and b.read_bytes() == b'original b')
    receipt = {'schema_version': 1, 'base_commit': BASE, 'scope': 'Generator migration regression, no Lean or width-eight generator run.',
               'fixture_directory': str(WORK), 'map_input': str(input_path), 'map_input_sha256': digest(input_path.read_bytes()),
               'explicit_fixture_correction': {'old_path': old_branch, 'supplied': supplied_branch, 'corrected': corrected_branch},
               'certificate_module_counts': cert_counts, 'checks': CHECKS, 'commands': COMMANDS,
               'all_passed': all(item['passed'] for item in CHECKS), 'lean_commands_run': 0,
               'reproduction_command': [sys.executable, str(Path(__file__).resolve())]}
    receipt_path = VERIFY / 'forward_invariant_migration_regression.json'
    receipt_path.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'receipt': str(receipt_path), 'all_passed': receipt['all_passed'], 'checks': len(CHECKS), 'module_counts': cert_counts}, indent=2))
    return 0 if receipt['all_passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
