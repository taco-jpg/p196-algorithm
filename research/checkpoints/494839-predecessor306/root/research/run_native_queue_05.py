from pathlib import Path
import hashlib, json, re, shutil, subprocess, sys

W = Path(__file__).resolve().parents[3]
R = W / 'root_pending/checkpoint306'
O = W / 'root_pending/checkpoint235/native/objects'
queue = [('phase25_two_seven_bridge_actual_classical_repair', 'frontier_pending/phase25_two_seven_bridge/classical_repair/source', 'Terminal25TwoSevenBridgeActual', '51de62a62b48ca695a3d074dee8b90cc8f20f91c', 6), ('phase33_six_twelve_closed_algebra_first', 'frontier_pending/phase33_six_twelve_closed/source', 'Terminal33SixTwelveClosedAlgebra', '1146cdff4bf33ba8a6524db3dcbcbfbb0444465c', 6), ('phase33_six_twelve_closed_actual_first', 'frontier_pending/phase33_six_twelve_closed/source', 'Terminal33SixTwelveClosedActual', '68abbbefb154137c065246aa8294deaf8c023ba4', 4), ('moving56_seventh_nine_algebra_first', 'runtime_pending/moving56_seventh_nine/source', 'Terminal55SevenNineAlgebra', '4fb44a6be0c89c99dc0771196186047c0235ebff', 4), ('moving56_seventh_nine_actual_first', 'runtime_pending/moving56_seventh_nine/source', 'Terminal55SevenNineActual', 'c5d3947a7aacdd1a7602761e56a75c11f752eae0', 4), ('phase57_five_high_sixth_forward_algebra_first', 'root_pending/checkpoint306/source', 'Terminal57FiveHighSixthForwardAlgebra', 'f26a658a28845c7ea2cf3cba7dc791e632d4d440', 2)]
guard = R / 'research/QUEUE_05_ENTERED.json'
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
