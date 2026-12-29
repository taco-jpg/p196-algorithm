from pathlib import Path
import hashlib, json, re, shutil, subprocess, sys

W = Path('/workspace/scratch/494839441414')
R = W / 'root_pending/checkpoint310'
P = W / 'root_pending/checkpoint235/native/objects'
O = Path('/tmp/p196-live-objects-494839-cp307')
T = Path('/tmp/p196-live-native-494839/checkpoint310')
queue = [('phase57_nine_equal_layered_0', 'root_pending/checkpoint310/repairs/four_equal_carry_layered_cache/source', 'Terminal57NineEqualCarryCells0', '03a3f48c9d1a19d50877ba982692f5dc1ed1e65b', 1), ('phase57_nine_equal_layered_1', 'root_pending/checkpoint310/repairs/four_equal_carry_layered_cache/source', 'Terminal57NineEqualCarryCells1', 'b831d5cf61a0c95e18f709b9f56e323409845115', 1), ('phase57_nine_equal_layered_2', 'root_pending/checkpoint310/repairs/four_equal_carry_layered_cache/source', 'Terminal57NineEqualCarryCells2', 'd21619faff502b08061ec27dc534af817f1d1217', 1), ('phase57_nine_equal_layered_3', 'root_pending/checkpoint310/repairs/four_equal_carry_layered_cache/source', 'Terminal57NineEqualCarryCells3', '200ea4cbe419926b9e05894b59e7acdc7d8619e8', 1), ('phase57_nine_equal_return_aggregate_first', 'root_pending/checkpoint309/repairs/four_equal_carry_module_partition/source', 'Terminal57NineEqualCarryReturnAlgebra', '1f36208563f0475075bba61c4682059c5e146921', 1), ('phase57_nine_equal_return_actual_first', 'root_pending/checkpoint309/source', 'Terminal57NineEqualCarryReturnActual', '08786dcd1642e56b131875f8fa90b82d47b17e0a', 2), ('phase55_seven_nine_equal_five_first', 'root_pending/checkpoint309/source', 'Terminal55SevenNineEqualFive', 'ac26498c02c7df62bbe9ead69ca839c94e11b632', 2)]
guard = R / 'research/QUEUE_03_ENTERED.json'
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
(R/'research/OVERLAY_OBJECT_STORE.json').write_text(json.dumps({'status':'LINKED_EXISTING_ACCEPTED_OBJECTS_WITHOUT_RECOMPILE','object_store':str(O),'old_store':str(P),'links':links},indent=2)+'\n')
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
