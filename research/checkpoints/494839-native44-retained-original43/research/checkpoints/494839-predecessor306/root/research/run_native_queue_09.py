from pathlib import Path
import hashlib, json, re, shutil, subprocess, sys

W = Path(__file__).resolve().parents[3]
R = W / 'root_pending/checkpoint306'
O = W / 'root_pending/checkpoint235/native/objects'
queue = [('phase57_five_high_sixth_forward_algebra_pairs_repair', 'root_pending/checkpoint306/repairs/forward_sixth_pairs_decidable/source', 'Terminal57FiveHighSixthForwardAlgebra', '0f162218ad7a560e8e094265823c4207b6a30e2a', 2), ('moving56_seventh_nine_algebra_zero_repair', 'runtime_pending/moving56_seventh_nine_zero_repair/source', 'Terminal55SevenNineAlgebra', '438f3403ac20356c782b2c8cdb6ddf81cbf65189', 4), ('moving56_seventh_nine_actual_first', 'runtime_pending/moving56_seventh_nine/source', 'Terminal55SevenNineActual', 'c5d3947a7aacdd1a7602761e56a75c11f752eae0', 4), ('phase56_six_fifteen_width_eight_actual_reflexive_repair', 'semantic_pending/phase56_six_fifteen_width_eight/boundary_reflexive_repair/source', 'Terminal56SixFifteenWidthEightActual', 'a4ba02970b2f2fc32fbaf47ef02e687b4d5ea2a2', 3), ('phase57_five_high_sixth_forward_actual_first', 'root_pending/checkpoint306/source', 'Terminal57FiveHighSixthForwardActual', 'a49a25f326fe34a36ab9949377e39b66b646fb33', 2)]
guard = R / 'research/QUEUE_09_ENTERED.json'
assert not guard.exists(), 'Inspect existing outcomes; this queue is never replayed.'
guard.write_text(json.dumps({'status':'ENTERED','compiler_parallelism':1,'queue':queue}, indent=2) + '\n')
driver = W / 'runtime_pending/phase21_eight_zero_return/native_driver/native_compile_once_j1.py'
for name, source, leaf, blob, expected in queue:
    assert shutil.disk_usage(W).free > 120_000_000
    source_root = W / source
    module = 'P196.W20ScalarT240.' + leaf
    data = (source_root / ('P196/W20ScalarT240/' + leaf + '.lean')).read_bytes()
    assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == blob
    for line in data.decode().splitlines():
        if line.startswith('import '):
            for imp in line[7:].split():
                assert (O / (imp.replace('.', '/') + '.olean')).exists(), imp
    run = R / 'native' / name
    assert not run.exists(), name
    assert not (O / (module.replace('.', '/') + '.olean')).exists(), module
    print(json.dumps({'starting':name,'source':blob}), flush=True)
    with (R / 'research' / ('driver_' + name + '.txt')).open('x') as output:
        subprocess.run([sys.executable, str(driver), '--source-root', str(source_root),
            '--module', module, '--sha256', hashlib.sha256(data).hexdigest(),
            '--run-root', str(run), '--objects', str(O)], stdout=output,
            stderr=subprocess.STDOUT, check=True)
    receipt = json.loads((run / 'RECEIPT.json').read_text())
    stdout = (run / 'STDOUT.txt').read_text()
    audits = [line for line in stdout.splitlines() if 'depends on axioms:' in line or 'does not depend on any axioms' in line]
    print(json.dumps({'run':name,'status':receipt['status'],
        'elapsed':receipt.get('elapsed_seconds'),'audits':audits,
        'object_sha256':receipt.get('object_sha256'),'object_bytes':receipt.get('object_bytes')}), flush=True)
    if receipt['status'] != 'PASS':
        print(stdout, flush=True)
        sys.exit(1)
    assert len(audits) == expected, (name, len(audits), expected)
    full_audits = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", stdout, re.S)
    empty_audits = re.findall(r"'([^']+)' does not depend on any axioms", stdout)
    assert len(full_audits) + len(empty_audits) == expected
    for _, names in full_audits:
        axioms = {x.strip() for x in names.split(',') if x.strip()}
        assert axioms <= {'propext','Classical.choice','Quot.sound'}, axioms
print(json.dumps({'status':'ALL_QUEUE_ORIGINALS_COMPLETED','count':len(queue)}), flush=True)
