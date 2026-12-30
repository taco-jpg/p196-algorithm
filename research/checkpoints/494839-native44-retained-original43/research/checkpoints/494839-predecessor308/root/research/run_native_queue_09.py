from pathlib import Path
import hashlib, json, re, shutil, subprocess, sys

W = Path('/workspace/scratch/494839441414')
R = W / 'root_pending/checkpoint308'
P = W / 'root_pending/checkpoint235/native/objects'
O = Path('/tmp/p196-live-objects-494839-cp307')
T = Path('/tmp/p196-live-native-494839/checkpoint308')
queue = [('phase57_seven_five_nine_return_algebra_bounded', 'root_pending/checkpoint308/repairs/seven_five_return_bounded_cells/source', 'Terminal57SevenFiveNineReturnAlgebra', '68c9dc94d31523b155b45285110dd0bc271595a4', 1), ('phase57_seven_five_nine_return_actual_first', 'root_pending/checkpoint308/source', 'Terminal57SevenFiveNineReturnActual', '5b276aeb947e103e140d7c89cef074061f7470fd', 2), ('phase17_eight_ten_ninth_return_algebra_bounded', 'frontier_pending/phase17_eight_ten_ninth_return/bounded_gate_repair/source', 'Terminal17EightTenNinthReturnAlgebra', '742ef85327f0e22bdbad4e3f6e1808252174abc9', 3), ('phase17_eight_ten_ninth_return_actual_first', 'frontier_pending/phase17_eight_ten_ninth_return/source', 'Terminal17EightTenNinthReturnActual', 'a4eec0b5377fd958d209b09a8009dd5826edc40b', 3), ('phase56_six_fifteen_eight_high_future_algebra_first', 'semantic_pending/phase56_six_fifteen_eight_high_future/source', 'Terminal56SixFifteenEightHighFutureAlgebra', '8988fd7f0220846ecceec6138843b89ed2dd931c', 3), ('phase56_six_fifteen_eight_high_future_actual_first', 'semantic_pending/phase56_six_fifteen_eight_high_future/source', 'Terminal56SixFifteenEightHighFutureActual', 'b2982f38ee7e5543ef3ff4a0e9072ef8ae3886c5', 2)]
guard = R / 'research/QUEUE_09_ENTERED.json'
assert not guard.exists(), 'Inspect existing outcomes; this queue is never replayed.'
guard.write_text(json.dumps({'status':'ENTERED','compiler_parallelism':1,'queue':queue}, indent=2) + '\n')
O.mkdir(parents=True, exist_ok=True)
T.mkdir(parents=True, exist_ok=True)
links=[]
for old in P.rglob('*.olean'):
    rel=old.relative_to(P); new=O/rel
    if not new.exists():
        new.parent.mkdir(parents=True, exist_ok=True);new.symlink_to(old.resolve())
        links.append({'module':str(rel),'accepted_object':str(old.resolve())})
(R/'research/OVERLAY_OBJECT_STORE_09.json').write_text(json.dumps({'status':'LINKED_EXISTING_ACCEPTED_OBJECTS_WITHOUT_RECOMPILE','object_store':str(O),'old_store':str(P),'links':links},indent=2)+'\n')
driver = W / 'runtime_pending/phase21_eight_zero_return/native_driver/native_compile_once_j1.py'
for name, source, leaf, blob, expected in queue:
    assert shutil.disk_usage(O).free > 64_000_000
    assert shutil.disk_usage(W).free > 100_000
    source_root = W / source
    module = 'P196.W20ScalarT240.' + leaf
    data = (source_root / ('P196/W20ScalarT240/' + leaf + '.lean')).read_bytes()
    assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == blob
    for line in data.decode().splitlines():
        if line.startswith('import '):
            for imp in line[7:].split():
                assert (O / (imp.replace('.', '/') + '.olean')).exists(), imp
    local_run = R / 'native' / name
    run = T / name
    assert not local_run.exists() and not local_run.is_symlink(), name
    assert not run.exists(), name
    local_run.parent.mkdir(parents=True, exist_ok=True)
    local_run.symlink_to(run)
    assert not (O / (module.replace('.', '/') + '.olean')).exists(), module
    print(json.dumps({'starting':name,'source':blob}), flush=True)
    driver_path = T / ('driver_' + name + '.txt')
    (R / 'research' / driver_path.name).symlink_to(driver_path)
    with driver_path.open('x') as output:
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
    anchor = P / (module.replace('.', '/') + '.olean')
    assert not anchor.exists() and not anchor.is_symlink()
    anchor.parent.mkdir(parents=True, exist_ok=True)
    anchor.symlink_to(O / (module.replace('.', '/') + '.olean'))
print(json.dumps({'status':'ALL_QUEUE_ORIGINALS_COMPLETED','count':len(queue)}), flush=True)
