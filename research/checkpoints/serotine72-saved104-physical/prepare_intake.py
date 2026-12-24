#!/usr/bin/env python3
"""Freeze pinned physical/NoGo sources. Never executes a proof tool."""
from pathlib import Path
import ast
import gzip
import hashlib
import io
import json
import re
import sys
import tarfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
OUT = ROOT / 'intake'
ALGEBRA = WORK / 'saved104_hosted/restored'
CACHE = WORK / 'cache_recovery/restored'
CACHE_ACTUAL = WORK / 'cache_recovery/actual51664806993/extracted'
FIRST = WORK / 'accepted_universal_nine/restored'
PHYSICAL = ROOT / 'recovery/P196_Selected104_Physical_Interface'
ASSEMBLY = ROOT / 'recovery/P196_Selected104_Assembly'
P = 'P196.PaperQuadraticParity.'
S = 'P196.PaperSpatialWeightsMod198.'
ORIGINALS = [S + x for x in ['CarryTables', 'Domain', 'Rows', 'Semantics']]
ORIGINALS += [S + 'Phase' + str(i) for i in range(8)] + [S + 'Verified']
LEAVES = [P + 'Saved104.SelectedPart' + format(i, '02') for i in range(26)]
NEW = [P + 'SelectedPhysical'] + LEAVES + [P + 'Saved104.SelectedChecked', P + 'NoGo']
COMPILE = ORIGINALS + NEW
PARTITIONS = {'A': COMPILE[:14], 'B': COMPILE[14:28], 'C': COMPILE[28:]}
PINS = {
 P + 'SelectedPhysical': 'd0d00a02a409bbe1a7a28fa022050163b86c17467532f0cd429c4cc604d29b67',
 P + 'Saved104.SelectedChecked': '29f519918d98b418977b1211fad12767396d234b588f48881712711ec18609b3',
 P + 'NoGo': '89425ee2fc68cb13d0efd5e90431c28a7f7376a73e0afea7199543962dfc7c92'}
LIMITS = {'address_space_bytes': 8 * 1024**3, 'wall_seconds_per_file': 1200,
 'cpu_seconds_per_file': 1200, 'threads': 1, 'cpu_affinity_count': 1, 'stack_bytes': 64 * 1024**2}
STRICT = ['-j1', '-s65536', '-DwarningAsError=true']
FINITE = ['-DmaxRecDepth=100000', '-DmaxHeartbeats=20000000']


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def write(relative, raw):
    path = OUT / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    return {'path': relative, 'bytes': len(raw), 'sha256': sha(raw)}


def write_json(relative, value):
    return write(relative, (json.dumps(value, indent=2) + '\n').encode())


def clean_source(text):
    result, i, depth, string = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i): depth += 1; i += 2
            elif text.startswith('-/', i): depth -= 1; i += 2
            else: result.append('\n' if text[i] == '\n' else ' '); i += 1
        elif string:
            if text[i] == '\\' and i + 1 < len(text): result.extend('  '); i += 2
            elif text[i] == '"': string = False; result.append(' '); i += 1
            else: result.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('/-', i): depth = 1; i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0: break
            result.append('\n'); i = j + 1
        elif text[i] == '"': string = True; result.append(' '); i += 1
        else: result.append(text[i]); i += 1
    assert depth == 0 and not string
    return ''.join(result)


def inspect(text):
    clean = clean_source(text)
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|run_tac|run_cmd|unsafe|implemented_by)\b', clean)
    assert not re.search(r'^\s*import\s+Mathlib', clean, re.M)
    stack, endpoints = [], []
    for line in clean.splitlines():
        opened = re.fullmatch(r'\s*namespace ([A-Za-z0-9_.]+)\s*', line)
        closed = re.fullmatch(r'\s*end ([A-Za-z0-9_.]+)\s*', line)
        theorem = re.match(r'\s*(?:@\[[^\]]*\]\s*)?(?:protected\s+)?(?:theorem|lemma) ([A-Za-z0-9_]+)\b', line)
        if opened: stack.append(opened.group(1))
        elif closed:
            assert stack and stack[-1] == closed.group(1)
            stack.pop()
        elif theorem:
            assert stack
            endpoints.append('.'.join(stack + [theorem.group(1)]))
    assert not stack and len(endpoints) == len(set(endpoints))
    return {'imports': re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$', clean, re.M),
      'endpoints': endpoints,
      'local_options': [dict(name=n, value=v) for n, v in re.findall(r'^\s*set_option\s+(\S+)\s+(\S+)', clean, re.M)],
      'private_theorem_count': len(re.findall(r'^\s*private theorem\b', clean, re.M)),
      'kernel_decide_count': len(re.findall(r'\bdecide\s*\+kernel\b', clean)),
      'forbidden_token_scan': 'PASS_SOURCE_ONLY'}


def literal_list(text, name):
    clean = clean_source(text)
    match = re.search(r'^def\s+' + re.escape(name) + r'\b[^\n]*:=\s*\[', clean, re.M)
    assert match is not None, name
    start, depth = match.end() - 1, 0
    for stop in range(start, len(clean)):
        if clean[stop] == '[': depth += 1
        elif clean[stop] == ']':
            depth -= 1
            if depth == 0:
                return ast.literal_eval(clean[start:stop + 1].replace('⟨', '(').replace('⟩', ')'))
    raise AssertionError('Unclosed literal list: ' + name)


def main():
    assert len(ORIGINALS) == 13 and len(NEW) == 29 and all(len(v) == 14 for v in PARTITIONS.values())
    algebra_raw = (ALGEBRA / 'gate.json').read_bytes()
    assert sha(algebra_raw) == 'ebf0dcccd5682197e2bb006f8cbd75c9999ad6435ee1d0f3c1626a3880da8b93'
    algebra = json.loads(algebra_raw)
    cache_raw = (CACHE / 'manifest.json').read_bytes()
    assert sha(cache_raw) == 'a3b5074673e30d7602713b67d298f5271df9bbce78d921f85fd21e9b8c577d08'
    original = {m['module']: m for m in json.loads(cache_raw)['modules']}
    accepted = json.loads((FIRST / 'ACCEPTANCE.json').read_text())
    accepted_rows = {m['module']: m for m in accepted['modules']}
    assert len(accepted_rows) == 9
    cache_receipt = json.loads((CACHE_ACTUAL / 'recovery_receipt.json').read_text())
    assert cache_receipt['status'] == 'CACHE_MISS_REJECTED' and not cache_receipt['complete_original_closure_recovered']
    sources, expected, provenance = {}, {}, {}
    base_modules = [m['module'] for m in algebra['modules']]
    for row in algebra['modules']:
        module = row['module']
        sources[module] = (ALGEBRA / row['source']['path']).read_bytes()
        expected[module] = row['source']['sha256']
        if module in accepted_rows:
            prior = accepted_rows[module]
            assert sha((FIRST / prior['object_path']).read_bytes()) == prior['object_sha256']
            provenance[module] = {'status': 'ACTUAL_ACCEPTED_FIRST_GATE_IMPORT',
              'object_sha256': prior['object_sha256'], 'trace': prior['trace'],
              'artifact_id': 17799327882, 'workflow_run': 51661934169}
        else:
            provenance[module] = {'status': 'PENDING_FINAL_ALGEBRA_ACCEPTANCE_BINDING',
              'workflow_run': 51664807033, 'artifact_id': None, 'artifact_sha256': None,
              'object_sha256': None, 'receipt_sha256': None}
    for module in ORIGINALS:
        row = original[module]
        sources[module] = (CACHE / row['source_path']).read_bytes()
        expected[module] = row['source_sha256']
        provenance[module] = {'status': 'EXACT_ORIGINAL_SOURCE_RECONSTRUCTION_REQUIRED',
          'original_source_commit': '92af573a93dc23479019fd189ca711318fb086a1',
          'historical_replay_key': row['original_replay_key'],
          'historical_key_grants_current_acceptance': False,
          'reason': 'Actual cache miss; this original object is absent from the accepted algebra prerequisite closure.',
          'object_sha256': None, 'new_theorem_credit': 0}
    sources[P + 'SelectedPhysical'] = (PHYSICAL / 'lean/P196/PaperQuadraticParity/SelectedPhysical.lean.txt').read_bytes()
    sources[P + 'Saved104.SelectedChecked'] = (ASSEMBLY / 'lean/P196/PaperQuadraticParity/Saved104/SelectedChecked.lean.txt').read_bytes()
    old_nogo = (ASSEMBLY / 'lean/P196/PaperQuadraticParity/NoGo.lean.txt').read_bytes()
    assert sha(old_nogo) == 'f161e6b7e45eed8e1e5c2052b20e9341623604e50139892b4e5930077017b813'
    before = b'      rw [gauge_kronecker s r hs hr]\n'
    assert old_nogo.count(before) == 1
    sources[P + 'NoGo'] = old_nogo.replace(before, b'      dsimp only\n' + before)
    for leaf in json.loads((PHYSICAL / 'leaf_manifest.json').read_text())['leaves']:
        module = LEAVES[leaf['part']]
        sources[module] = (PHYSICAL / leaf['path']).read_bytes()
        expected[module] = leaf['sha256']
    expected.update(PINS)
    for module in NEW: provenance[module] = {'status': 'SOURCE_ONLY_UNCOMPILED', 'object_sha256': None}
    all_modules = base_modules + COMPILE
    assert len(all_modules) == 83 and len(set(all_modules)) == 83
    rows, done = [], set()
    for module in all_modules:
        raw = sources[module]
        assert sha(raw) == expected[module], module
        details = inspect(raw.decode())
        assert all(not dep.startswith('P196.') or dep in done for dep in details['imports']), module
        done.add(module)
        row = {'module': module, 'source': write('sources/' + module.replace('.', '/') + '.lean.txt', raw),
          **details, 'provenance': provenance[module]}
        if module in COMPILE:
            row['compile_arguments'] = STRICT + (FINITE if module in LEAVES else [])
            row['module_budget'] = dict(LIMITS, cumulative_stages=['strict_compile', 'same_object_kernel_replay', 'same_object_public_axiom_audit'])
            row['audit'] = write('audits/' + module + '.lean.txt',
              ('import ' + module + '\n\n' + ''.join('#print axioms ' + n + '\n' for n in details['endpoints'])).encode())
        rows.append(row)
    by_module = {row['module']: row for row in rows}
    assert sum(len(by_module[m]['endpoints']) for m in NEW) == 61
    assert sum(len(by_module[m]['endpoints']) for m in ORIGINALS) == 49
    for i in range(8):
        row = by_module[S + 'Phase' + str(i)]
        assert row['private_theorem_count'] == 19 and row['kernel_decide_count'] == 20
        assert row['local_options'] == [{'name': 'maxRecDepth', 'value': '100000'}, {'name': 'maxHeartbeats', 'value': '0'}]
    assert by_module[S + 'Verified']['kernel_decide_count'] == 1
    selected_coverage = []
    for part, module in enumerate(LEAVES):
        clean = clean_source(sources[module].decode())
        ranges = re.findall(r'selectedRangeOK\s+(\d+)\s+(\d+)\s*=\s*true', clean)
        assert ranges == [(str(4 * part), '4')]
        assert by_module[module]['endpoints'] == ['PaperQuadraticParity.Saved104.selected_part_' + format(part, '02')]
        assert by_module[module]['kernel_decide_count'] == 1
        selected_coverage.extend(range(4 * part, 4 * part + 4))
    assert selected_coverage == list(range(104))
    assert by_module[P + 'Saved104.SelectedChecked']['imports'] == LEAVES

    # Compare literal records only: no carry recurrence or witness search runs.
    data_name = P + 'Saved104.Data'
    data = sources[data_name].decode()
    tags, witnesses, source_parity, target_parity, covariance = [literal_list(data, n) for n in
        ['tags', 'witnesses', 'sourceParityRows', 'targetParityRows', 'covarianceRows']]
    assert all(len(v) == 104 for v in [tags, witnesses, source_parity, target_parity, covariance])
    assert len(set(tags)) == 104
    tables = [literal_list(sources[S + 'CarryTables'].decode(), 'carryTable' + str(i)) for i in range(8)]
    assert all(len(t) == 289 for t in tables)
    signed = json.loads((PHYSICAL / 'signed_row_check.json').read_text())
    bindings = []
    for i, tag in enumerate(tags):
        phase, slot = divmod(tag, 289)
        assert phase < 8 and len(witnesses[i]) == 5
        assert tuple(witnesses[i]) == tuple(tables[phase][slot]), i
        assert signed['checks'][i]['index'] == i and signed['checks'][i]['tag'] == tag
        assert all(c == 1 and 0 <= k < 176 for k, c in covariance[i])
        site = 48 if slot == 0 else (slot - 1) // 2 if slot <= 96 else (slot - 97) // 4
        d1 = 0 if slot == 0 else (-1 if (slot - 1) % 2 == 0 else 1) if slot <= 96 else (-1 if (slot - 97) % 4 < 2 else 1)
        d2 = 0 if slot <= 96 else (-1 if (slot - 97) % 2 == 0 else 1)
        bindings.append({'index': i, 'encoded_tag': tag, 'phase': phase, 'slot': slot,
          'site': site, 'first_delta': d1, 'second_delta': d2,
          'clock': phase % 2 == 0, 'multiplier': 11 if phase % 2 == 0 else 2,
          'next_phase': (phase + 1) % 8,
          'witness_fields': dict(zip(['ascending', 'descending', 'nextAscending', 'nextDescending', 'nextAnchor'], witnesses[i])),
          'original_table': 'carryTable' + str(phase), 'original_table_index': slot,
          'all_five_fields_equal_original': True,
          'source_parity_mask': source_parity[i], 'target_parity_mask': target_parity[i],
          'covariance_terms': covariance[i], 'selected_part': format(i // 4, '02')})
    binding_file = write_json('evidence/selected104_literal_bindings.json', {
      'status': 'STATIC_LITERAL_EQUALITY_CHECKED_NOT_LEAN_VERIFIED',
      'source_pins': {m: expected[m] for m in [data_name, S + 'CarryTables', S + 'Definitions', P + 'SelectedPhysical']},
      'width': 48, 'phase_count': 8, 'features_per_phase': 22, 'selected_rows': 104,
      'literal_witness_fields_compared': 520, 'carry_recurrences_executed': 0, 'new_witness_searches': 0,
      'scope': 'Literal list equality and source-level tag decoding only; physical semantics await checked selected leaves.',
      'bindings': bindings})

    proofs = []
    for path, target in [
      (ALGEBRA / 'gate.json', 'algebra_source_intake.json'),
      (ALGEBRA / 'provenance/accepted_first_gate_inventory.json', 'accepted_first_gate_inventory.json'),
      (CACHE / 'manifest.json', 'original22_source_manifest.json'),
      (CACHE / 'original/active_full_92af_verification.json', 'original_92af_verification.json'),
      (FIRST / 'ACCEPTANCE.json', 'actual_first_gate_acceptance.json'),
      (CACHE_ACTUAL / 'recovery_receipt.json', 'actual_cache_miss_receipt.json'),
      (CACHE_ACTUAL / 'preflight.json', 'actual_cache_preflight.json'),
      (CACHE_ACTUAL / 'workflow_intake.json', 'actual_cache_workflow_intake.json'),
      (WORK / 'evidence/cache_miss_actual51664806993_audit.json', 'actual_cache_miss_independent_audit.json'),
      (PHYSICAL / 'signed_row_check.json', 'preserved_signed_row_check.json'),
      (PHYSICAL / 'leaf_manifest.json', 'physical_leaf_manifest.json')]:
        proofs.append(write('provenance/' + target, path.read_bytes()))
    write('preparation/prepare_intake.py.txt', Path(__file__).read_bytes())
    cache_zip = CACHE_ACTUAL.parent / 'artifact.zip'
    assert cache_zip.stat().st_size == 839555
    assert sha(cache_zip.read_bytes()) == 'd9186489516aa5a5e82eda52741fc03833c2bbf68f5484d30f334f288851b086'
    manifest = {
      'schema': 'p196-r72-physical-nogo-source-intake-v1',
      'status': 'SOURCE_ONLY_UNCOMPILED_PENDING_ALGEBRA_ACCEPTANCE',
      'native_invocations': 0, 'remote_mutations': 0, 'new_verified_theorems': 0,
      'modules': rows, 'topological_modules': all_modules,
      'reuse_modules': base_modules, 'original_reconstruction_modules': ORIGINALS,
      'new_target_modules': NEW, 'compile_modules': COMPILE, 'partitions': PARTITIONS,
      'partition_requirements': {
        'A': {'accepted_prior_partition_modules': [], 'native_upper_bound_minutes': 280},
        'B': {'accepted_prior_partition_modules': PARTITIONS['A'], 'native_upper_bound_minutes': 280},
        'C': {'accepted_prior_partition_modules': PARTITIONS['A'] + PARTITIONS['B'], 'native_upper_bound_minutes': 280}},
      'reuse_policy': 'All41 prerequisites require actual source/object/closure/tool/resource/audit acceptance before any subprocess. Later groups require complete prior prefixes and no compile/replay/audit reexecution. Interrupted prefixes require exact identities and actual receipt/log/object hashes. No synthesized trace or old-key credit across closure changes.',
      'new_public_theorem_count': 61, 'original_public_theorem_count': 49,
      'all_compile_public_theorem_count': 110,
      'axiom_audits': 'All public endpoints; exact same objects as strict compile and kernel replay.',
      'allowed_axioms': ['Classical.choice', 'Quot.sound', 'propext'],
      'limits': LIMITS, 'strict_arguments': STRICT,
      'bounded_finite_modules': LEAVES, 'bounded_finite_arguments': FINITE,
      'source_option_notice': 'Original Phase0..7 retain maxRecDepth100000 and maxHeartbeats0; later source options override CLI flags. Each retains19 chunks (18x16+1),20 kernel decide calls,2 public endpoints. Hard limits are cumulative across all per-file stages. Original Verified retains maxRecDepth100000 and one kernel decide call.',
      'accepted_first_gate': algebra['accepted_first_gate'],
      'pending_algebra': {'workflow_run': 51664807033, 'artifact_id': None,
        'artifact_sha256': None, 'accepted_receipt_sha256': None,
        'source_packet_sha256': '2302805bc703599a951a7cbc179fd46eb3dc3f57e5edc12434ebf2ca63ea292a',
        'runner_sha256': '13e3b36bbfff21dbbf2aee8a317c66cb5ce790a7777a4ce0132acb35cfe58759'},
      'actual_cache_recovery': {'workflow_run': 51664806993, 'artifact_id': 17800226519,
        'bytes': 839555, 'sha256': 'd9186489516aa5a5e82eda52741fc03833c2bbf68f5484d30f334f288851b086',
        'status': 'CACHE_MISS_REJECTED', 'retained_object_count': 0},
      'tool_pins': {'lean_version': '4.19.0',
        'lean_sha256': '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',
        'lean_archive_sha256': '6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe',
        'lean_archive_bytes': 343842845,
        'checker_sha256': '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9',
        'checker_commit': 'e11f65c651edd58d68ba260015d2bfde5102cd7f',
        'checker_tree': '2153faeae5e2e0fd2a8bc04bde47f0c81174dc20'},
      'selected104_literal_bindings': binding_file, 'preserved_provenance': proofs,
      'source_delta': {'NoGo': {'original_sha256': sha(old_nogo),
        'final_sha256': PINS[P + 'NoGo'], 'bytes_added': 17,
        'description': 'Restore the previously reviewed dsimp only insertion before gauge_kronecker; all17 statements unchanged.'}},
      'scope': 'Original22-feature,48-cell,eight-phase quadratic covariance no-go and nine-mask span. No P196 resolution claim, new census, or witness search.'}
    gate_pin = write_json('gate.json', manifest)
    write_json('endpoint_inventory.json', {'status': 'SOURCE_ONLY_UNCOMPILED', 'new': 61, 'original': 49,
      'modules': [{k: row[k] for k in ['module', 'endpoints', 'source', 'audit']} for row in rows if row['module'] in COMPILE]})
    write_json('static_checks.json', {'status': 'PASS_SOURCE_AND_LITERAL_CHECKS_ONLY',
      'source_modules': 83, 'compile_modules': 42, 'original_modules': 13, 'new_modules': 29,
      'source_pins_matched': 83, 'topological_import_closure_complete': True,
      'placeholder_or_forbidden_escapes': 0, 'mathlib_imports': 0, 'public_audit_endpoints': 110,
      'selected_literal_bindings': 104, 'selected_leaf_coverage': selected_coverage,
      'partitions': {k: len(v) for k, v in PARTITIONS.items()},
      'native_invocations': 0, 'carry_recurrences_executed': 0, 'remote_mutations': 0})
    write('README.md', (ROOT / 'README.template.md').read_bytes())
    write('preparation/README.template.md', (ROOT / 'README.template.md').read_bytes())
    files = []
    for path in sorted(OUT.rglob('*')):
        if path.is_file() and path.name != 'CONTENTS.json':
            assert path.suffix not in ('.olean', '.trace', '.pyc')
            files.append({'path': path.relative_to(OUT).as_posix(), 'bytes': path.stat().st_size,
              'sha256': sha(path.read_bytes())})
    contents_pin = write_json('CONTENTS.json', {'schema': 'deterministic-source-packet-v1', 'files': files})
    memory = io.BytesIO()
    with gzip.GzipFile(fileobj=memory, mode='wb', filename='', mtime=0) as zipped:
        with tarfile.open(fileobj=zipped, mode='w', format=tarfile.PAX_FORMAT) as tar:
            for path in sorted(OUT.rglob('*')):
                if not path.is_file(): continue
                raw = path.read_bytes()
                entry = tarfile.TarInfo(path.relative_to(OUT).as_posix())
                entry.size = len(raw); entry.mtime = 0; entry.mode = 0o644
                entry.uid = entry.gid = 0; entry.uname = entry.gname = ''
                tar.addfile(entry, io.BytesIO(raw))
    packet = memory.getvalue()
    (ROOT / 'physical_nogo_source_intake.tar.gz').write_bytes(packet)
    result = {'status': 'SOURCE_ONLY_UNCOMPILED_PENDING_ALGEBRA_ACCEPTANCE',
      'archive': {'path': 'physical_nogo_source_intake.tar.gz', 'bytes': len(packet), 'sha256': sha(packet)},
      'gate': gate_pin, 'contents': contents_pin, 'archive_members': len(files) + 1,
      'compile_modules': 42, 'new_public_theorems': 61, 'original_public_theorems': 49,
      'native_invocations': 0, 'remote_mutations': 0}
    (ROOT / 'PREPARATION.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()

