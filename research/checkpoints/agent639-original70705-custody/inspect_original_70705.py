"""Read original70705 evidence without executing any retained controller or Lean."""
from pathlib import Path
from decimal import Decimal
import datetime
import hashlib
import json
import subprocess

OUT = Path(__file__).resolve().parent
ORIGINAL = Path('/workspace/scratch/cap-four-unrun-generic-continuation193')
TRANSPORT = Path('/workspace/scratch/root516-library-transport194')
FROZEN = Path('/workspace/scratch/cap-three-unrun-after-reflected195/history/Interrupted70705')
MODULES = ['HeadTenTransientReflectedCarries', 'OneEightLow111ZeroNineFutureEntry',
           'OneEightLow111ZeroPositiveMatchedReturn', 'OneEightLow111FourReturn']

def pin(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data),
            'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'mtime_ns': path.stat().st_mtime_ns}

def dump(name, value):
    (OUT / name).write_text(json.dumps(value, indent=2) + '\n')

inputs = json.loads((ORIGINAL / 'INPUT_BINDINGS.json').read_text())
report = json.loads((ORIGINAL / 'LEAN_VERIFICATION.json').read_text())
record_paths = [ORIGINAL / 'LEAN_VERIFICATION.json', ORIGINAL / 'verify_serial_stages.py',
                ORIGINAL / 'INPUT_BINDINGS.json', TRANSPORT / 'LAUNCH_RECEIPT.json',
                TRANSPORT / 'RESTORED_SESSION_TERMINAL_OBSERVATION.json',
                TRANSPORT / 'NATIVE_STDOUT.log', TRANSPORT / 'NATIVE_STDERR.log',
                TRANSPORT / 'LAUNCH_INTENT.json', TRANSPORT / 'EXECUTOR_OUTAGE_OBSERVATION.json',
                FROZEN / 'FORENSIC_INTAKE.json']
before = [pin(path) for path in record_paths]
copy_comparisons = []
for name in ['LEAN_VERIFICATION.json', 'verify_serial_stages.py', 'INPUT_BINDINGS.json']:
    a, b = ORIGINAL / name, FROZEN / name
    copy_comparisons.append({'name': name, 'original': pin(a), 'frozen': pin(b),
                             'equal_bytes': a.read_bytes() == b.read_bytes()})

stage_paths = []
for index, module in enumerate(MODULES):
    for offset, stage in enumerate(['compile', 'official_replay', 'literal_audit'], 1):
        label = f'{index * 3 + offset:02d}_{stage}'
        stage_paths.append({'module': module, 'stage': stage, 'label': label,
                            'log_exists': (ORIGINAL / (label + '.log')).exists(),
                            'resource_exists': (ORIGINAL / (label + '.resource.json')).exists()})

declared = {str(Path(row['path'])) for row in inputs['objects']}
present = {str(path) for path in (ORIGINAL / 'objects').rglob('*.olean')}
objects = {'declared_input_count': len(declared), 'present_object_count': len(present),
           'extra_paths': sorted(present - declared), 'missing_input_paths': sorted(declared - present),
           'target_objects': [{'module': name, 'path': str(ORIGINAL / 'objects' / (name + '.olean')),
                               'exists': (ORIGINAL / 'objects' / (name + '.olean')).exists()}
                              for name in MODULES],
           'accepted_inputs_rehashed': False}

command = ['rg', '--files', '--hidden', '--no-ignore', '/workspace/scratch']
for name in MODULES[1:]:
    command += ['-g', name + '.olean', '-g', name + '.olean.gz']
search = subprocess.run(command, text=True, capture_output=True, check=False)
search_record = {'command': command, 'returncode': search.returncode,
                 'paths': search.stdout.splitlines(), 'stderr': search.stderr,
                 'scope': 'Named loose .olean and .olean.gz carriers under /workspace/scratch; no symlink-directory traversal or archive-content search.'}

after = [pin(path) for path in record_paths]
assert before == after, 'An original evidence file changed during the read-only inspection.'
assert all(row['equal_bytes'] for row in copy_comparisons)
inflight = report.get('inflight')
lower_bound = (Decimal(inflight['stage_begin']['monotonic_ns'])
               - Decimal(report['wrapper_started_monotonic_ns'])) / Decimal(1000000000)
result = {
    'schema': 'p196-agent639-original70705-read-only-custody-v1',
    'status': 'INTERRUPTED_UNKNOWN_UNCHANGED_AFTER_ORIGINAL_PATH_READBACK',
    'observed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'agent': 639,
    'claim': {'taskId': 'p196-root516-70705-custody-read', 'fence': 1},
    'purpose': 'Recover original native receipts or delimit the remaining uncertainty without repeating a proof.',
    'original_operational_root': str(ORIGINAL), 'original_transport_root': str(TRANSPORT),
    'saved_prefix': {'status': report['status'], 'stages': report['stages'],
                     'native_processes_started': report['native_processes_started'],
                     'generated_objects': report['generated_objects'], 'inflight': inflight,
                     'current_charge_seconds': report['current_charge_seconds'],
                     'observed_elapsed_lower_bound_seconds': str(lower_bound)},
    'original_terminal_receipt_recovered': False,
    'controller_order_verified_by_source_read': [
        'The inflight record with launch_started=false is saved before the repeated static and generated-object checks.',
        'The launch_started=true record is saved before creating the stage log and calling subprocess.Popen.',
        'The child resource record is written by preexec_fn; the successful Popen count and PID are then saved.',
        'Completed stages and generated object bindings are saved serially; the controller does not remove stage outputs.',
        'save uses a temporary file and os.replace; filesystem crash durability beyond the retained snapshot is not established.'
    ],
    'file_readback': before, 'frozen_copy_comparisons': copy_comparisons,
    'temporary_report_exists': (ORIGINAL / 'LEAN_VERIFICATION.json.tmp').exists(),
    'stage_evidence_paths': stage_paths, 'objects': objects, 'named_carrier_search': search_record,
    'conclusions': [
        'The actual original70705 report and controller remain byte-identical to the frozen Interrupted70705 history.',
        'The original directory retains the first ReflectedCarries compile prelaunch checkpoint, no completed native-stage receipt, no stage log or resource record, and no new target object.',
        'No loose named object carrier for any of the three later modules was found in the stated workspace search scope.',
        'These observations do not certify that the historical native count was zero. The original process terminal and any progress after the preserved prefix remain unknown.',
        'The recorded charge zero is initialization; the observed elapsed lower bound is not a finalized wrapper charge and does not reset the shared ledger.',
        'No Lean acceptance, source failure, mathematical rejection, timeout, signal, or automatic authorization to rerun is inferred.',
        'The separate closed45161 result and later ReflectedCarries acceptance are unchanged; this record concerns original70705 only.'
    ],
    'actions': {'lean_compiles': 0, 'official_replays': 0, 'literal_audits': 0,
                'retained_controller_executions': 0, 'old_session_interactions': 0,
                'original_evidence_mutations': 0, 'accepted_object_rehashes': 0},
    'new_native_authorization': False,
    'P196': 'UNRESOLVED; this is custody evidence, not a mathematical result.'
}
dump('CUSTODY_RECOVERY.json', result)
(OUT / 'original').mkdir(exist_ok=True)
for path in record_paths:
    if path.name == 'INPUT_BINDINGS.json':
        continue
    snapshot_name = path.name + '.txt' if path.suffix == '.py' else path.name
    (OUT / 'original' / snapshot_name).write_bytes(path.read_bytes())
dump('ORIGINAL_READBACK.json', {'before': before, 'after': after, 'unchanged': before == after})
print(json.dumps({'status': result['status'], 'original_report': pin(ORIGINAL / 'LEAN_VERIFICATION.json'),
                  'stage_receipts': len(report['stages']), 'retained_stage_logs': sum(x['log_exists'] for x in stage_paths),
                  'retained_resource_records': sum(x['resource_exists'] for x in stage_paths),
                  'named_carrier_matches': len(search_record['paths']),
                  'result': pin(OUT / 'CUSTODY_RECOVERY.json'), 'new_native_calls': 0}, indent=2))
