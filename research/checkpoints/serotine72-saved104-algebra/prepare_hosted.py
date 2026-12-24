#!/usr/bin/env python3
"""Freeze the fixed saved104 hosted source packet. Never executes a proof tool."""
from pathlib import Path
import ast
import gzip
import hashlib
import importlib.util
import io
import json
import shutil
import sys
import tarfile
import zipfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
INTAKE = ROOT / 'intake'
ACCEPTED = Path('/tmp/p196-r72-universal-nine-accepted')
STATIC = WORK / 'saved104_algebra_intake/intake'
GAUGE_PIN = '190cc0ac31ef4d9180e3989cdc407848a94b9479096ed349a481ac0fbf3cca79'


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + '\n')


def retain(source, relative):
    raw = source.read_bytes()
    target = INTAKE / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
    return {'path': relative, 'bytes': len(raw), 'sha256': sha(raw)}


def make_workflow(pins):
    original = (WORK / 'ci/workflow.template.yml').read_text()
    prefix = original.split('    steps:\n', 1)[1].split('      - name: Recover four exact', 1)[0]
    install = '      - name: Install the exact official Lean 4.19.0 release\n' + original.split(
        '      - name: Install the exact official Lean 4.19.0 release\n', 1)[1].split(
        '      - name: Checkout the unchanged official checker', 1)[0]
    tail = '      - name: Always retain sources objects actual logs errors and original receipts\n' + original.split(
        '      - name: Always retain sources objects actual logs errors and original receipts\n', 1)[1]
    tail = tail.replace('        uses: actions/upload-artifact@', '        id: upload\n        uses: actions/upload-artifact@')
    env = original.split('    env:\n', 1)[1].split('    steps:\n', 1)[0]
    env = env.replace('Serotine72 claimed universal-nine identity and carry-run formalization; fixed reviewed source gate',
        'Serotine72 p196-quadratic-parity-saved104-dual-certificate; fixed reviewed algebra gate')
    head = '''name: research-serotine72-saved104-algebra
on:
  push:
    branches: [research/serotine72-saved104-algebra-verify-20261224]
    paths:
      - research/checkpoints/serotine72-saved104-algebra/ci_gate.tar.gz
      - .github/workflows/research-serotine72-saved104-algebra.yml
permissions:
  contents: read
  actions: read
concurrency:
  group: p196-serotine72-saved104-algebra
  cancel-in-progress: false
jobs:
'''
    jobs = []
    for part in ['A', 'B']:
        name = part.lower()
        job = '  algebra-' + name + ':\n'
        if part == 'B':
            job += '    needs: algebra-a\n'
        job += '    runs-on: ubuntu-24.04\n    timeout-minutes: 355\n'
        if part == 'A':
            job += '''    outputs:
      artifact_id: ${{ steps.upload.outputs.artifact-id }}
      artifact_digest: ${{ steps.upload.outputs.artifact-digest }}
'''
        job += '    env:\n' + env
        job += "      P196_PARTITION: '" + part + "'\n"
        if part == 'B':
            job += '''      P196_PART_A_ID: ${{ needs.algebra-a.outputs.artifact_id }}
      P196_PART_A_DIGEST: ${{ needs.algebra-a.outputs.artifact_digest }}
'''
        job += '    steps:\n' + prefix
        job += '''      - name: Recover exact accepted evidence without proof execution
        timeout-minutes: 10
        env:
          GITHUB_TOKEN: ${{ github.token }}
        shell: bash
        run: |
          set -euo pipefail
          P196_PREFIX_ARGS=()
'''
        if part == 'B':
            job += '          P196_PREFIX_ARGS=(--part-a-artifact-id "$P196_PART_A_ID" --part-a-digest "$P196_PART_A_DIGEST")\n'
        job += '''          python3 -B "$RUNNER_TEMP/p196-r72-intake/programs/recover_artifacts.py" \
            --partition "$P196_PARTITION" \
            --output-dir "$RUNNER_TEMP/p196-r72-archives" \
            --evidence-dir "$RUNNER_TEMP/p196-r72-output/artifact-recovery" \
            "${P196_PREFIX_ARGS[@]}"
'''
        job += install
        job += '''      - name: Run only the fixed16-module partition with strict shared per-file budgets
        timeout-minutes: 322
        shell: bash
        run: |
          set -euo pipefail
          P196_REUSE_ARGS=()
          if [[ -f "$RUNNER_TEMP/p196-r72-archives/previous/gate/receipt.json" ]]; then
            P196_REUSE_ARGS=(--reuse-from "$RUNNER_TEMP/p196-r72-archives/previous/gate" --reuse-archive "$RUNNER_TEMP/p196-r72-output/artifact-recovery/previous-artifact.zip")
          fi
          P196_PREFIX_ARGS=()
'''
        if part == 'B':
            job += '          P196_PREFIX_ARGS=(--part-a-prefix "$RUNNER_TEMP/p196-r72-archives/part-a/gate")\n'
        job += '''          python3 -B "$RUNNER_TEMP/p196-r72-intake/programs/run_saved104_ci.py" \
            --execute-authorized --authorization-reference "$P196_AUTHORIZATION_REFERENCE" \
            --partition "$P196_PARTITION" \
            --lean-root "$RUNNER_TEMP/p196-r72-tools/lean-4.19.0-linux" \
            --accepted-archive "$RUNNER_TEMP/p196-r72-output/artifact-recovery/accepted-first-gate.zip" \
            --accepted-root "$RUNNER_TEMP/p196-r72-archives/accepted" \
            --work-dir "$RUNNER_TEMP/p196-r72-output/gate" \
            "${P196_PREFIX_ARGS[@]}" "${P196_REUSE_ARGS[@]}"
'''
        job += tail.replace('serotine72-quadratic-identities-${{ github.run_id }}',
            'serotine72-saved104-algebra-part-' + name + '-${{ github.run_id }}')
        job = job.replace('p196-r72-', 'p196-r72-saved104-')
        job = job.replace('serotine72-quadratic-identities', 'serotine72-saved104-algebra')
        jobs.append(job)
    workflow = head + ''.join(jobs)
    for key, value in pins.items():
        workflow = workflow.replace('@' + key + '@', str(value))
    assert '@ARCHIVE_' not in workflow and '@CONTENTS_' not in workflow and '@MEMBER_' not in workflow
    assert 'prepare_ci_tools.py' not in workflow and 'run_quadratic_ci.py' not in workflow
    return workflow


def main():
    program = INTAKE / 'programs/run_saved104_ci.py'
    assert not list(INTAKE.rglob('*.pyc')), 'Bytecode caches must not enter the frozen source packet'
    for path in (INTAKE / 'programs').glob('*.py'):
        ast.parse(path.read_text())
    spec = importlib.util.spec_from_file_location('saved104_fixed_gate_preparation', program)
    gate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gate)
    archive = ACCEPTED / 'artifact.zip'
    assert archive.stat().st_size == gate.FIRST_ARTIFACT['bytes']
    assert gate.sha(archive) == gate.FIRST_ARTIFACT['sha256']
    actual = ACCEPTED / 'extracted'
    inventory = []
    with zipfile.ZipFile(archive) as package:
        entries = package.infolist()
        assert len(entries) == 107 and all(not row.is_dir() for row in entries)
        assert len({row.filename for row in entries}) == 107
        for entry in sorted(entries, key=lambda row: row.filename):
            with package.open(entry) as source:
                digest = hashlib.file_digest(source, 'sha256').hexdigest()
            assert (actual / entry.filename).stat().st_size == entry.file_size
            assert gate.sha(actual / entry.filename) == digest
            inventory.append({'path': entry.filename, 'bytes': entry.file_size, 'sha256': digest})
    write_json(INTAKE / 'provenance/accepted_first_gate_inventory.json', {
        'artifact': gate.FIRST_ARTIFACT, 'files': inventory})

    old = json.loads((STATIC / 'gate.json').read_text())
    old_rows = {row['module']: row for row in old['modules']}
    modules = []
    for module in gate.ALL_MODULES:
        prior = old_rows[module]
        if module in gate.RECOVERED_MODULES:
            source = actual / 'gate/lean_env' / (module.replace('.', '/') + '.lean')
        elif module == 'P196.PaperQuadraticParity.Gauge':
            source = WORK / 'continuation/P196/PaperQuadraticParity/Gauge.lean'
            assert gate.sha(source) == GAUGE_PIN
        else:
            source = STATIC / prior['source']['path']
        text = source.read_text()
        snapshot = retain(source, 'sources/' + module.replace('.', '/') + '.lean.txt')
        row = {'module': module, 'source': snapshot,
            'imports': __import__('re').findall(r'^import\s+([A-Za-z0-9_.]+)\s*$', gate.source_without_comments(text), __import__('re').M),
            'endpoints': gate.source_endpoints(text)}
        assert row['endpoints'] == prior['endpoints']
        if module in gate.RECONSTRUCTED_MODULES:
            row['original_accepted_replay_key'] = prior['original_accepted_replay_key']
        modules.append(row)
    original = retain(STATIC / 'provenance/active_full_92af_verification.json',
        'provenance/active_full_92af_verification.json')
    inv_path = INTAKE / 'provenance/accepted_first_gate_inventory.json'
    inv = {'path': str(inv_path.relative_to(INTAKE)), 'bytes': inv_path.stat().st_size, 'sha256': gate.sha(inv_path)}
    manifest = {'schema': 'p196-r72-fixed-saved104-algebra-input-v1',
        'freeze_status': 'FINAL_REVIEWED_SOURCE_PINS',
        'execution_status': 'NOT_LAUNCHED_ROOT_RUNNER_REVIEW_PENDING',
        'modules': modules, 'recovered_modules': gate.RECOVERED_MODULES,
        'reconstructed_modules': gate.RECONSTRUCTED_MODULES,
        'new_target_modules': gate.TARGET_MODULES, 'partitions': gate.PARTITIONS,
        'limits': gate.LIMITS, 'allowed_axioms': sorted(gate.ALLOWED_AXIOMS),
        'finite_compile_modules': gate.FINITE_MODULES,
        'finite_compile_arguments': gate.FINITE_ARGS, 'strict_arguments': gate.STRICT_ARGS,
        'accepted_first_gate': gate.FIRST_ARTIFACT, 'accepted_inventory': inv,
        'original_receipt': original, 'reuse_artifact': None,
        'new_public_theorem_count': 119, 'reconstructed_public_theorem_count': 26,
        'source_delta': {'Gauge': {'original_sha256': '50c2797c99d40c789d3861adcf5ca8dcba5cf41112dc06b358fad9a16fa86a7d',
            'final_sha256': GAUGE_PIN, 'description': 'Three reviewed dsimp only beta reductions; eight theorem statements unchanged.'}},
        'scope': 'Saved104 algebra only; no SelectedPhysical, Verified, carry census, or conjecture conclusion.'}
    write_json(INTAKE / 'gate.json', manifest)
    write_json(INTAKE / 'MANIFEST_PIN.json', {'gate_sha256': gate.sha(INTAKE / 'gate.json'),
        'runner_sha256': gate.sha(program)})
    loaded = gate.load_manifest()
    binding, checker = gate.validate_first_gate(actual, loaded)
    write_json(ROOT / 'STATIC_REUSE_VALIDATION.json', {
        'status': 'PASS_ACTUAL_FIRST_GATE_BYTE_AND_RECEIPT_VALIDATION_ONLY',
        'recovered_modules': binding, 'checker_sha256': gate.sha(checker),
        'source_only': True, 'compiler_invocations': 0, 'checker_invocations': 0,
        'remote_mutations': 0})
    retain(ROOT / 'STATIC_REUSE_VALIDATION.json', 'provenance/static_first_gate_reuse_validation.json')
    inventory = {'status': 'SOURCE_ONLY_UNCOMPILED', 'new_endpoint_count': 119,
        'reconstructed_endpoint_count': 26,
        'modules': [{'module': row['module'], 'source': row['source'], 'endpoints': row['endpoints']}
            for row in modules if row['module'] in gate.COMPILE_MODULES]}
    write_json(INTAKE / 'ENDPOINT_INVENTORY.json', inventory)
    for row in modules:
        if row['module'] in gate.COMPILE_MODULES:
            target = INTAKE / 'audits' / (row['module'] + '.lean.txt')
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text('import ' + row['module'] + '\n\n' +
                '\n'.join('#print axioms ' + ep for ep in row['endpoints']) + '\n')
    retain(Path(__file__), 'preparation/prepare_hosted.py.txt')
    files = []
    for path in sorted(INTAKE.rglob('*')):
        if path.is_file() and path.name != 'CONTENTS.json':
            raw = path.read_bytes()
            files.append({'path': str(path.relative_to(INTAKE)), 'bytes': len(raw), 'sha256': sha(raw)})
    write_json(INTAKE / 'CONTENTS.json', {'files': files})
    payload = io.BytesIO()
    with gzip.GzipFile(fileobj=payload, mode='wb', mtime=0, filename='') as compressed:
        with tarfile.open(fileobj=compressed, mode='w', format=tarfile.USTAR_FORMAT) as package:
            for path in sorted(INTAKE.rglob('*')):
                if path.is_file():
                    raw = path.read_bytes(); entry = tarfile.TarInfo(str(path.relative_to(INTAKE)))
                    entry.size = len(raw); entry.mtime = 0; entry.uid = entry.gid = 0
                    entry.uname = entry.gname = ''; entry.mode = 0o444
                    package.addfile(entry, io.BytesIO(raw))
    raw = payload.getvalue()
    frozen = ROOT / 'ci_gate.tar.gz'; frozen.write_bytes(raw)
    pins = {'ARCHIVE_SHA256': sha(raw), 'ARCHIVE_BYTES': len(raw),
        'CONTENTS_SHA256': gate.sha(INTAKE / 'CONTENTS.json'), 'MEMBER_COUNT': len(files) + 1}
    workflow = ROOT / 'research-serotine72-saved104-algebra.yml'
    workflow.write_text(make_workflow(pins))
    write_json(ROOT / 'PREPARATION.json', {'status': 'FROZEN_SOURCE_ONLY_READY_FOR_ROOT_REVIEW',
        **pins, 'workflow_sha256': gate.sha(workflow), 'runner_sha256': gate.sha(program),
        'gate_sha256': gate.sha(INTAKE / 'gate.json'), 'new_modules': 29, 'new_endpoints': 119,
        'reconstructed_modules': 3, 'reconstructed_endpoints': 26,
        'recovered_modules': 9, 'partitions': gate.PARTITIONS,
        'compiler_invocations': 0, 'checker_invocations': 0, 'remote_mutations': 0})
    print((ROOT / 'PREPARATION.json').read_text())


if __name__ == '__main__':
    main()
