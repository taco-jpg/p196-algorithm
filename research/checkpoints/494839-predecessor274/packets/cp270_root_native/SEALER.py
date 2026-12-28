from pathlib import Path
import gzip, hashlib, json, re
assert Path(__file__).suffix == '.py', 'Incomplete draft must not execute.'

ROOT = Path('/workspace/scratch/494839441414')
HERE = ROOT / 'runtime_pending/checkpoint273'
INPUT = HERE / 'ROOT_BACKLOG_INPUTS.json'
HELPER = ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py'
env = {}
exec(compile(HELPER.read_text().split('\nresult=root_packet(', 1)[0], str(HELPER), 'exec'), env)
env['OUT'] = HERE / 'local_custody'
Packet, pin, encoded, write, ALLOW = (env[k] for k in ['Packet', 'pin', 'encoded', 'write', 'ALLOW'])
assert pin(INPUT.read_bytes())['git_blob'] == 'bb364114fbf133f6ba102ba620a7f5eef9554d1a'
manifest = json.loads(INPUT.read_bytes())
official = json.loads((ROOT / 'runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json').read_bytes())
prepared = {}
for group in manifest['groups']:
    assert not (env['OUT'] / group['packet']).exists(), 'Reconcile an existing packet before copying again.'
    for item in group['originals']:
        base = Path(item['directory'])
        blobs = {name: (base / name).read_bytes() for name in item['files']}
        assert {name: pin(data) for name, data in blobs.items()} == item['files']
        receipt = json.loads(blobs['RECEIPT.json'])
        source, stdout, stderr = (blobs[n] for n in ['SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt'])
        assert receipt['module'] == item['module'] and receipt['status'] == item['status']
        assert receipt['original_invocations'] == 1
        assert receipt['source_git_blob'] == pin(source)['git_blob'] == item['source']['git_blob']
        assert receipt['source_sha256'] == pin(source)['sha256'] and receipt['source_bytes'] == len(source)
        assert receipt['stdout_sha256'] == pin(stdout)['sha256'] and receipt['stderr_sha256'] == pin(stderr)['sha256']
        assert receipt['timeout_seconds'] == 1200 and receipt['address_space_bytes'] == 6442450944
        assert receipt['official_runtime_receipt'] == pin((ROOT / 'runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json').read_bytes())['git_blob']
        assert pin(Path(receipt['lean']).read_bytes()) == official['executable']
        assert receipt['lean_sha256'] == official['executable']['sha256']
        audits = [{'name': m.group(1), 'axioms': [x.strip() for x in (m.group(2) or '').split(',') if x.strip()]}
                  for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", stdout.decode(), re.S)]
        assert audits == item['observed_audits']
        assert receipt['axiom_prints'] == len(re.findall('depends on axioms:', stdout.decode()))
        raw = None
        if receipt['status'] == 'PASS':
            assert receipt['exit_code'] == 0
            namespaces = re.findall(r'^namespace (\S+)', source.decode(), re.M)
            assert len(namespaces) == 1
            selectors = [s if s.startswith(namespaces[0] + '.') else namespaces[0] + '.' + s
                         for s in re.findall(r'^#print axioms (\S+)', source.decode(), re.M)]
            assert [a['name'] for a in audits] == selectors and audits
            assert all(set(a['axioms']) <= ALLOW for a in audits)
            assert not re.search(r'(?i)(error:|sorryAx|native_decide|Lean\.ofReduceBool)', stdout.decode() + stderr.decode())
            raw = Path(receipt['object']).read_bytes()
            assert pin(raw) == item['raw_object']
            assert len(raw) == receipt['object_bytes'] and pin(raw)['sha256'] == receipt['object_sha256']
        else:
            assert receipt['status'] == 'FAIL_OR_TIMEOUT' and receipt['exit_code'] != 0
            assert item['raw_object'] is None and receipt['object_bytes'] is None and receipt['object_sha256'] is None
        prepared[(group['checkpoint'], item['attempt'])] = (receipt, blobs, raw)

for group in manifest['groups']:
    packet = Packet(group['packet'])
    outcomes = []
    for item in group['originals']:
        receipt, blobs, raw = prepared[(group['checkpoint'], item['attempt'])]
        base = Path(item['directory'])
        for name in blobs:
            packet.copy('originals/' + item['attempt'] + '/' + name, base / name)
        auth = {
            'schema': 'p196-root-original-copy-authentication-v1',
            'status': 'ACCEPTED_ORIGINAL_COPIED' if raw is not None else 'REJECTED_ORIGINAL_RETAINED',
            'source': item['source'], 'original_receipt': item['files']['RECEIPT.json'],
            'stdout': item['files']['STDOUT.txt'], 'stderr': item['files']['STDERR.txt'],
            'printed_axioms': item['observed_audits'], 'original_driver_axiom_prints': receipt['axiom_prints'],
            'complete_observed_axiom_prints': len(item['observed_audits']),
            'driver_count_qualification': 'Original narrow counter retained; complete parser also recognizes empty-axiom declarations.',
            'raw_object': item['raw_object'], 'original_source_invocations': 1,
            'custody_compiler_invocations': 0, 'accepted_replays': 0, 'state_binding': item['state_binding'],
            'failure_qualification': None if raw is not None else 'No object is attributed to this failed original. The physical output path can later contain a separately accepted successor.'
        }
        authpin = packet.add('originals/' + item['attempt'] + '/COPY_AUTHENTICATION.json', encoded(auth))
        transport = None
        if raw is not None:
            gz = gzip.compress(raw, compresslevel=9, mtime=0)
            assert gzip.decompress(gz) == raw
            gzdir = HERE / 'root_backlog_gzip' / ('checkpoint' + str(group['checkpoint']))
            gzdir.mkdir(parents=True, exist_ok=True)
            gzpath = gzdir / (item['attempt'] + '.olean.gz')
            gzpin = write(gzpath, gz)
            transport = packet.transport(item['attempt'], item['attempt'], item['module'], item['source'],
                                         item['raw_object'], gzpin, gzpath,
                                         {'original_receipt': item['files']['RECEIPT.json'], 'copy_authentication': authpin,
                                          'original_raw_verified': True})
        outcomes.append({'attempt': item['attempt'], 'module': item['module'], 'source': item['source'],
                         'status': item['status'], 'original_receipt': item['files']['RECEIPT.json'],
                         'authentication': authpin, 'raw_object': item['raw_object'], 'transport': transport,
                         'clean_audits': len(item['observed_audits']) if raw is not None else 0})
    packet.copy('BATCH_INPUTS.json', INPUT)
    packet.copy('SEALER.py', Path(__file__))
    packet.copy('CUSTODY_HELPER.py', HELPER)
    if group['checkpoint'] == 273:
        packet.copy('D6DE_OWNERSHIP_RECONCILIATION.json', HERE / 'D6DE_OWNERSHIP_RECONCILIATION.json')
    summary = packet.finish({'checkpoint': group['checkpoint'], 'outcomes': outcomes,
                             'accepted_objects': group['accepted'], 'failed_originals': group['failed'],
                             'accepted_audits': group['accepted_audits'], 'original_source_invocations': len(outcomes),
                             'custody_compiler_invocations': 0, 'accepted_replays': 0,
                             'excluded_already_sealed': manifest['excluded_already_sealed']})
    print(json.dumps(summary), flush=True)
