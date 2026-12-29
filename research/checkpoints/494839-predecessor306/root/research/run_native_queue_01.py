from pathlib import Path
import hashlib, json, re, shutil, subprocess, sys

W = Path(__file__).resolve().parents[3]
R = W / 'root_pending/checkpoint306'
O = W / 'root_pending/checkpoint235/native/objects'
queue = [('phase25_two_seven_bridge_algebra_first', 'frontier_pending/phase25_two_seven_bridge/source', 'Terminal25TwoSevenBridgeAlgebra', '7705cf8331a1f7b125fb7e4eca591a65cb6df55b', 10), ('phase25_two_seven_bridge_actual_first', 'frontier_pending/phase25_two_seven_bridge/source', 'Terminal25TwoSevenBridgeActual', 'd488ef35a0b573464cfe0d18960b38ff7932b9d8', 6), ('phase56_six_four_high59_algebra_first', 'semantic_pending/phase56_six_four_high59/source', 'Terminal56SixFourHigh59Algebra', 'a9c4ef0002acf24d8c1b6b3573ed06500aa74c22', 7), ('phase56_six_four_high59_actual_first', 'semantic_pending/phase56_six_four_high59/source', 'Terminal56SixFourHigh59Actual', 'e3f48dae36d3d28bcf1e4b7fa34610b7ce0eed7e', 6), ('phase55_seven_seventh_algebra_first', 'runtime_pending/phase55_seven_seventh/source', 'Terminal55SevenSeventhAlgebra', '65cec84bca6e8cfe51b6b5ebcc5c10c73cd61f16', 4), ('phase55_seven_seventh_actual_first', 'runtime_pending/phase55_seven_seventh/source', 'Terminal55SevenSeventhActual', '0da7bdf90f9961c62cff3352b38b877dae2f3e64', 2)]
guard = R / 'research/QUEUE_01_ENTERED.json'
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
