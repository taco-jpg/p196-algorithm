from pathlib import Path
import hashlib, json, re, shutil, subprocess, sys

W = Path(__file__).resolve().parents[3]
R = W / 'root_pending/checkpoint298'
O = W / 'root_pending/checkpoint235/native/objects'
queue = [('phase65_thirteen_nine_first', 'semantic_pending/phase65_thirteen_nine/source', 'Terminal65ThirteenNineExcluded', '555c34b5b60902aafd088c875955e4319df3ca9f', 3), ('phase18_fourteen_nine_dual_first', 'frontier_pending/phase17_fourteen_shifted/source', 'Terminal18FourteenNineDualExcluded', 'a7d2082b509a54694bb1f7978c6b64cac3d85805', 1), ('phase17_sixteen_seventh_closed_first', 'frontier_pending/phase17_fourteen_shifted/source', 'Terminal17SixteenSeventhClosed', '45dc888d8146795610c64f7457100f46cf55cbba', 3), ('phase57_nine_one_algebra_first', 'runtime_pending/phase57_nine_one/source', 'Terminal57NineOneAlgebra', '90a4c68c97a17823c94b4c9c3c97e92367dca325', 6), ('phase57_nine_one_actual_first', 'runtime_pending/phase57_nine_one/source', 'Terminal57NineOneActual', '80972339e81833055474fdfe6a2f3b6e5b5f61d5', 4)]
guard = R / 'research/QUEUE_03_ENTERED.json'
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
