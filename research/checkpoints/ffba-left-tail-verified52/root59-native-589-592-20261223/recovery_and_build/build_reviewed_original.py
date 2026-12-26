"""Compile one new, reviewed source; reuse accepted dependencies without replay."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys

B = Path('/workspace/library-files/.p196-ffba-runtime39-private')


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def write_json(p, value):
    p.write_text(json.dumps(value, indent=2) + '\n')


def main(config_path):
    cfg = json.loads(config_path.read_text())
    count = cfg['accepted_count']
    accepted = B / f'accepted{count}_original_annex'
    work = B / cfg['work']
    source = Path(cfg['source'])
    module = cfg['module']
    wanted = cfg['source_sha256']
    assert not work.exists(), 'Preserve prior attempts; a fresh work directory is required.'
    assert sha(source) == wanted
    source_text = source.read_text()
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b', source_text)
    assert not re.search(r'^\s*(?:private\s+)?axiom\s', source_text, re.M)
    assert re.search(r'^set_option maxHeartbeats 4000000\s*$', source_text, re.M)
    for peer in cfg['peer_files']:
        assert sha(peer['path']) == peer['sha256']
    assert cfg['peer_files'], 'A complete source review must be bound.'
    assert sha(accepted / f'core{count}.json') == cfg['core_sha256']
    assert sha(accepted / f'accepted{count}_origins.json') == cfg['origins_sha256']
    assert sha(accepted / 'review.json') == cfg['accepted_review_sha256']
    core = json.loads((accepted / f'core{count}.json').read_text())
    rows = {r['module']: r for r in core['pairs']}
    origins = {r['module']: r for r in json.loads((accepted / f'accepted{count}_origins.json').read_text())}
    assert core['accepted_count'] == len(rows) == len(origins) == count
    assert set(rows) == set(origins) and module not in rows
    closure = set()

    def visit(n):
        if not n.startswith('P196.') or n in closure:
            return
        r = rows[n]
        closure.add(n)
        for dep in r['imports']:
            visit(dep)

    for n in re.findall(r'^import (\S+)', source_text, re.M):
        visit(n)
    work.mkdir()
    context = {
        'accepted_core_sha256': cfg['core_sha256'], 'count': count,
        'closure': sorted(closure), 'accepted_compilations': 0,
        'accepted_replays': 0, 'audit_kind': 'ORIGINAL_IN_MODULE_AXIOM_AUDIT',
        'cpu_slot': 8, 'source_sha256': wanted, 'one_native_attempt_only': True,
        'configuration_sha256': sha(config_path), 'source_peer_files': cfg['peer_files'],
    }
    write_json(work / 'accepted_context.json', context)
    for n in sorted(closure):
        r, origin_record = rows[n], origins[n]
        for ext, key, origin_key in [('.lean', 'source_sha256', 'source'), ('.olean', 'object_sha256', 'object')]:
            origin = Path(origin_record[origin_key])
            target = work / (n.replace('.', '/') + ext)
            assert origin_record[key] == r[key] and sha(origin) == r[key]
            target.parent.mkdir(parents=True, exist_ok=True)
            if origin.stat().st_dev == work.stat().st_dev and not (origin.stat().st_mode & 0o222):
                os.link(origin, target)
            else:
                shutil.copyfile(origin, target)
                target.chmod(0o444)
            assert sha(target) == r[key] and not (target.stat().st_mode & 0o222)
    target = work / (module.replace('.', '/') + '.lean')
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
    target.chmod(0o444)
    assert sha(target) == wanted
    builder = B / 'continuation40/trusted_build.py'
    binding = B / 'continuation40/runtime_binding.json'
    assert sha(builder) == '28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00'
    assert sha(binding) == 'fde0b6e598ef68297a32e2eda46392abb9f522718e72c0d842739486dc206ddd'
    runtime = json.loads(binding.read_text())
    assert 8 in os.sched_getaffinity(0)
    os.environ['P196_BUILD_CPU_SLOT'] = '8'
    sys.argv = ['build.py']
    spec = importlib.util.spec_from_file_location('p196_reviewed_original_builder', builder)
    b = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(b)
    b.ROOT = work
    b.LEAN, b.CHECKER = Path(runtime['lean']), Path(runtime['checker'])
    b.ENV = dict(os.environ, LEAN_PATH=str(work), LEAN_SYSROOT=runtime['lean_sysroot'], LEAN_NUM_THREADS='1')
    assert sha(b.LEAN) == runtime['lean_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    assert sha(b.CHECKER) == runtime['checker_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    print(json.dumps({'new_module': module, 'source_sha256': wanted, 'closure': len(closure), 'accepted_compilations': 0, 'accepted_replays': 0}), flush=True)
    b.build(module)
    latest = json.loads((work / 'verification' / module.replace('.', '_') / 'latest.json').read_text())
    receipt = Path(latest['receipt'])
    rec = json.loads(receipt.read_text())
    assert rec['passed'] and rec['source_unchanged'] and rec['source_sha256'] == wanted
    assert rec['axiom_audit_passed'] and set(rec['axioms']) == set(cfg['endpoints'])
    assert all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in rec['axioms'].values())
    assert [(s['name'], s['exit_code']) for s in rec['steps']] == [('compile', 0), ('official_kernel_replay', 0)]
    for n in closure:
        for ext, key in [('.lean', 'source_sha256'), ('.olean', 'object_sha256')]:
            assert sha(work / (n.replace('.', '/') + ext)) == rows[n][key]
    obj = target.with_suffix('.olean')
    assert sha(obj) == rec['olean_sha256']
    obj.chmod(0o444)
    write_json(work / 'original_result.json', {
        'status': f"PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_{len(cfg['endpoints'])}_IN_MODULE_AXIOM_AUDITS",
        'module': module, 'source_sha256': wanted, 'object_sha256': sha(obj),
        'receipt': str(receipt), 'receipt_sha256': sha(receipt), 'axioms': rec['axioms'],
        'accepted_context': context, 'separate_imported_audit_claimed': False, 'p196_decided': False,
    })
    cmd = [sys.executable, str(B / 'root54/append_original.py'), '--count', str(count + 1), '--work', cfg['work']]
    for old in cfg.get('failed_work', []):
        cmd.extend(['--failed', old])
    completed = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (work / 'acceptance.log').write_text(completed.stdout)
    if completed.returncode:
        print(completed.stdout[-12000:], flush=True)
        raise SystemExit(completed.returncode)
    next_dir = B / f'accepted{count + 1}_original_annex'
    review = json.loads((next_dir / 'review.json').read_text())
    assert review['status'] == 'PASS_ORIGINAL_EVIDENCE_ONLY'
    current = {
        'accepted_count': count + 1, 'core_sha256': sha(next_dir / f'core{count + 1}.json'),
        'origins_sha256': sha(next_dir / f'accepted{count + 1}_origins.json'),
        'accepted_review_sha256': sha(next_dir / 'review.json'),
        'latest_module': module, 'source_sha256': wanted, 'object_sha256': sha(obj),
        'receipt_sha256': sha(receipt), 'receipt': str(receipt),
        'original544_whole_gate_passed': False, 'p196_status': 'UNRESOLVED',
    }
    write_json(B / 'root59/CURRENT_NATIVE.json', current)
    print(json.dumps(current), flush=True)


if __name__ == '__main__':
    main(Path(sys.argv[1]))
