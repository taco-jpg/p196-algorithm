from pathlib import Path
import ast, hashlib, json, zipfile

ROOT = Path(__file__).resolve().parent
PACKET = ROOT / 'packet'
OLD = Path('/home/agent/uniform_six_native_prep_0001/packet')
FAILED = Path('/workspace/scratch/root64-six-native-original-20261225')
FOURTEEN_ZIP = Path('/workspace/scratch/root64-fourteen62-original-artifact/original_inner_evidence.zip')

def fp(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'mode': '100644'}

def put(name, raw):
    p = PACKET / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(raw if isinstance(raw, bytes) else raw.encode())

def js(name, value):
    put(name, json.dumps(value, indent=2, ensure_ascii=False) + '\n')

PACKET.mkdir(exist_ok=True)
prefix = 'r64-middle-eleven-twelve-through-seventeen-bootstrap/'
with zipfile.ZipFile(FAILED / 'ORIGINAL_INNER.zip') as z:
    old_code = z.read(prefix + 'run_gate.py')
    assert old_code == (OLD / 'run_gate.py').read_bytes()
    for n in ['run_gate.py', 'gate_pins.json', 'WORKFLOW.yml',
              'accepted62/ACCEPTED62_HANDOFF.json', 'accepted62/accepted_imports.json']:
        put('history/failed_run/' + n, z.read(prefix + n))
put('history/failed_run/run.json', (FAILED / 'run.json').read_bytes())
put('history/failed_run/controller.log', (FAILED / 'r64-middle-eleven-twelve-through-seventeen-native-controller.log').read_bytes())
put('history/failed_run/ORIGINAL_OUTER_RECEIPT.json', (FAILED / 'ORIGINAL_OUTER_RECEIPT.json').read_bytes())

manifest = json.loads((OLD / 'accepted62/accepted_imports.json').read_bytes())
with zipfile.ZipFile(FOURTEEN_ZIP) as z:
    candidates = []
    for n in z.namelist():
        if n.endswith('/INPUTS38_HANDOFF.json'):
            raw = z.read(n)
            if hashlib.sha256(raw).hexdigest() == manifest['authority']['handoff_sha256']:
                candidates.append((n, raw, z.getinfo(n)))
    assert len(candidates) == 1
    origin_path, legacy_raw, zi = candidates[0]
legacy = json.loads(legacy_raw)
records = [r['original_acceptance']['original_record'] for r in manifest['imports']
           if r['original_acceptance'].get('cohort') == 'R92_ORIGINAL35']
assert len(records) == 35 and legacy['original35']['records'] == records
put('accepted62/INPUTS38_HANDOFF.json', legacy_raw)
put('accepted62/accepted_imports.json', (OLD / 'accepted62/accepted_imports.json').read_bytes())
put('accepted62/ACCEPTED62_HANDOFF.json', (OLD / 'accepted62/ACCEPTED62_HANDOFF.json').read_bytes())

before = '    return read_json(packet / "accepted62/ACCEPTED62_HANDOFF.json"), modules, graph\n'
after = '''    legacy_raw = (packet / "accepted62/INPUTS38_HANDOFF.json").read_bytes()
    need(hashlib.sha256(legacy_raw).hexdigest() == prior["authority"]["handoff_sha256"],
         "Exact historical R92 custody handoff differs")
    legacy = json.loads(legacy_raw, object_pairs_hook=unique_object)
    original35 = legacy["original35"]
    provider = prior["providers"]["original_r92_35"]
    records = [row["original_acceptance"]["original_record"] for row in prior["imports"]
               if row["original_acceptance"].get("cohort") == "R92_ORIGINAL35"]
    need(len(records) == 35 and len({row["module"] for row in records}) == 35
         and original35["records"] == records
         and original35["archive"] == {"artifact_id": provider["artifact_id"],
             "bytes": provider["bytes"], "run_id": provider["original_run"], "sha256": provider["sha256"]}
         and original35["current24_context_review"]["sha256"] == prior["authority"]["r92_context_review_sha256"],
         "Historical R92 archive, 35 exact records or context authority differs")
    return {"original35": original35}, modules, graph
'''
required_before = '        "accepted62/accepted_imports.json", "accepted62/ACCEPTED62_HANDOFF.json",\n'
required_after = '        "accepted62/accepted_imports.json", "accepted62/ACCEPTED62_HANDOFF.json", "accepted62/INPUTS38_HANDOFF.json",\n'
source = old_code.decode()
assert source.count(before) == 1 and source.count(required_before) == 1
corrected = source.replace(before, after).replace(required_before, required_after)
ast.parse(corrected)
assert corrected.replace(required_after, required_before).replace(after, before) == source
put('run_gate.CORRECTION.py', corrected)
js('CONTROLLER_DELTA.json', {'schema': 1, 'prior': fp(old_code), 'corrected': fp(corrected.encode()),
   'operations': [{'name': 'bind_actual_original35_custody_at_admission_return', 'before': before, 'after': after},
                  {'name': 'require_complete_historical_handoff_body', 'before': required_before, 'after': required_after}],
   'whole_inverse_exact': True, 'other_source_bytes_changed': False,
   'workflow_changed': False, 'native_unit_changed': False, 'bind_restored_changed': False})
js('HISTORICAL_CUSTODY_ORIGIN.json', {'schema': 1, 'saved_archive': str(FOURTEEN_ZIP),
   'saved_archive_member': origin_path, 'member_bytes': zi.file_size, 'member_crc32': format(zi.CRC, '08x'),
   'member_raw_mode': zi.external_attr >> 16, 'binding': fp(legacy_raw),
   'current_manifest_authority_field': 'authority.handoff_sha256',
   'current_manifest_authority_value': manifest['authority']['handoff_sha256'],
   'records_equal_in_order_to_pinned_manifest': True, 'records': len(records),
   'traces_present': sum(r['trace'] is not None for r in records),
   'traces_null': sum(r['trace'] is None for r in records),
   'original35_projection': legacy['original35'],
   'new_original_requests': 0, 'controller_executions': 0, 'native_executions': 0})
js('FAILURE_SCOPE.json', {'schema': 1, 'source_commit': 'cfe1e60104db4dcd69c32eb3494164053282c8db',
   'run_id': 52195214805, 'job_id': 161403988032, 'attempt': 1, 'artifact_id': 18010172125,
   'observed_failure': "KeyError: 'original35'", 'native_processes_started': 0, 'targets': [], 'stages': [],
   'raw_run': fp((FAILED / 'run.json').read_bytes()), 'controller_log': fp((FAILED / 'r64-middle-eleven-twelve-through-seventeen-native-controller.log').read_bytes()),
   'initial_original_counts': {'job_log_requests': 0, 'artifact_requests': 1, 'compact_decoder_invocations': 0},
   'initial_original_verifier_invocations': 'Root ledger is authoritative; no count inferred here',
   'current_review_missed_call_site': True,
   'historical_reviews_preserved': ['eca509278f796596d39fa3be1600ddcf4dd220ba', 'b815d5efde6bbbb1ef5a80144392a662a35858a8'],
   'preparation_observations': ['An early data-inspection script assumed manifest.records was nonempty and raised IndexError; records is empty, while the actual 35 records are retained in imports[].original_acceptance.original_record. No controller or formal checker was executed by that inspection.']})
js('RETRY_PROPOSAL.json', {'schema': 1, 'status': 'BLOCKED_PENDING_ROOT_NEW_TASK_AND_CURRENT_CONTROLS',
   'proposed_task': 'p196-r64-middle-through-seventeen-r92-native-63-6-6',
   'proposed_branch': 'research/f86-middle-eleven-twelve-through-seventeen-r92-custody-native-20261225',
   'proposed_workflow': '.github/workflows/research-f86-middle-eleven-twelve-through-seventeen-r92-custody-native-20261225.yml',
   'scope': {'accepted_inputs': 63, 'new_modules': 6, 'new_endpoints': 6, 'native_stages': 18},
   'claim': None, 'current_control_review': None, 'activation': False,
   'preserved': ['all six exact sources and literal audits', 'admitted63 objects and source graph', 'runtime and full inventory guard', 'R92 archive/member/mode/trace/key guards', 'unchanged 3921-byte native loop', 'reviewed original verifier and full archive intake contract'],
   'required_successor_joins': ['actual fresh Root claim', 'distinct branch/workflow/task literals', 'exact corrected controller and historical custody file pins', 'current complete maps and independent control receipt', 'separate retry original context with zero counts and previous failed attempt closed']})
put('BUILD_REPAIR.py', Path(__file__).read_bytes())
print(json.dumps({'packet': str(PACKET), 'files': len([p for p in PACKET.rglob('*') if p.is_file()]), 'corrected': fp(corrected.encode()), 'legacy': fp(legacy_raw)}, indent=2))
