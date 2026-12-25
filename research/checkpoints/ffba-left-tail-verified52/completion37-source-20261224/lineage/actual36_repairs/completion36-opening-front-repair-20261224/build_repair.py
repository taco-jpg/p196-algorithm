"""Preserve the original36 failure and prepare one proof-only successor."""
from pathlib import Path
import difflib
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/ffba608bf883')
OUT = Path(__file__).resolve().parent
MODULE = 'P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFront'
NAME = MODULE.rsplit('.', 1)[1]
SOURCE = ROOT / ('provenance/completion36_assembly/frozen/source_text/P196/'
                 'UniformCapLeftTailDynamics/' + NAME + '.lean.txt')
RECEIPT = ROOT / ('p196-runtime/root35/original36_receipts/lean/verification/'
                  'P196_UniformCapLeftTailDynamics_' + NAME +
                  '/20261225T165939624114Z/receipt.json')
STDOUT = ROOT / 'p196-runtime/root35/original36_job160198367334.log'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def put(relative, data):
    path = OUT / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data if isinstance(data, bytes) else data.encode())

def document(relative, data):
    put(relative, json.dumps(data, indent=2) + '\n')

source = SOURCE.read_bytes()
receipt_bytes = RECEIPT.read_bytes()
receipt = json.loads(receipt_bytes)
stdout = STDOUT.read_bytes()
assert receipt['module'] == MODULE
assert receipt['source_sha256'] == sha(source)
assert receipt['passed'] is False
assert receipt['source_unchanged'] is True
assert len(receipt['steps']) == 1 and receipt['steps'][0]['exit_code'] == 1
assert sha(source) == '85f368314d184644f4fc01c584b32242c99a3ec375cf1e43eead4258191c29a0'

lines = stdout.decode().splitlines(keepends=True)
payload = [re.sub(r'^\d{4}-\d{2}-\d{2}T\S+Z ', '', line) for line in lines]
start = next(i for i, line in enumerate(payload)
             if line.startswith('/home/runner/') and
             NAME + '.lean:119:8: error:' in line)
stop = next(i for i in range(start + 1, len(payload))
            if payload[i].startswith('{"module": "' + MODULE + '", "status":'))
captured = ''.join(payload[start:stop]).encode()
expected_log = receipt['steps'][0]['log_sha256']
choices = [captured, captured[:-1] if captured.endswith(b'\n') else captured]
matches = [data for data in choices if sha(data) == expected_log]
assert len(matches) == 1, 'Original complete compile-log hash must match its receipt'
compile_log = matches[0]
assert b'b := \xe2\x86\x91[].length' in compile_log

before = ('      | cons k L =>\n'
          '        simp only [List.nil_append,List.length_singleton,List.length_cons] at hlen\n'
          '        omega\n')
after = ('      | cons k L =>\n'
         '        have hlen\' : L.length+1+1=1 := by\n'
         '          simpa only [List.nil_append,List.length_singleton,List.length_cons,\n'
         '            List.length_nil] using hlen\n'
         '        omega\n')
text = source.decode()
assert text.count(before) == 1
successor = text.replace(before, after, 1)
assert successor.count(after) == 1 and successor.replace(after, before, 1) == text

def headers(body):
    declarations = []
    for match in re.finditer(r'(?m)^(?:private )?theorem\s+([A-Za-z_][A-Za-z_0-9]*)\b', body):
        end = body.index(':= by', match.end())
        declarations.append(dict(name=match.group(1), statement=body[match.start():end].rstrip()))
    return declarations

old_headers, new_headers = headers(text), headers(successor)
assert len(old_headers) == 5 and old_headers == new_headers
audits = re.findall(r'(?m)^#print axioms (.+)$', text)
assert len(audits) == 3 and audits == re.findall(r'(?m)^#print axioms (.+)$', successor)
imports = re.findall(r'(?m)^import .+$', text)
options = re.findall(r'(?m)^set_option .+$', text)
assert imports == re.findall(r'(?m)^import .+$', successor)
assert options == re.findall(r'(?m)^set_option .+$', successor)
assert not re.search(r'(?m)^\s*(?:sorry|admit|axiom)\b', successor)

put('history/source.lean', source)
put('history/receipt.json', receipt_bytes)
put('history/compile.log', compile_log)
put('history/original_job_stdout.log', stdout)
put(NAME + '.lean', successor)
put('proof_only.diff', ''.join(difflib.unified_diff(text.splitlines(True),
    successor.splitlines(True), fromfile='history/source.lean', tofile=NAME + '.lean')))
document('declaration_headers.json', dict(all_original_headers=old_headers,
    endpoint_audits=audits, imports=imports, options=options))
document('repair.json', dict(
    schema='p196-completion36-opening-front-proof-only-repair/v1',
    status='PENDING_INDEPENDENT_REVIEW_AND_NATIVE_GATE', module=MODULE,
    original_run=51818078399, original_job=160198367334, original_attempt=1,
    original_source_sha256=sha(source), successor_source_sha256=sha(successor.encode()),
    original_receipt_sha256=sha(receipt_bytes), original_compile_log_sha256=sha(compile_log),
    original_stdout_sha256=sha(stdout), original_failure='119:8 omega residual [].length',
    change='In the nonempty K branch, derive the explicit length equation '
           'L.length+1+1=1 after normalizing List.length_nil, then apply the existing omega.',
    theorem_headers_unchanged=5, endpoint_audits_unchanged=3,
    imports_unchanged=True, options_unchanged=True, resource_limits_unchanged=True,
    exact_one_site_inverse=True, mathematical_statement_changed=False,
    source_or_proof_execution=False, compiler_calls=0, checker_calls=0,
    numeric_queries=0, accepted_replays=0, intake_calls=0,
    remote_calls=0, artifact_downloads=0, original_job_log_fetches=0,
    original_log_provenance='Locally retained sole Root job-log capture; '
                            'timestamp-stripped complete compiler output matched the original receipt SHA256.'))
document('validation.json', dict(schema='p196-proof-only-repair-metadata-validation/v1',
    status='PASS_LOCAL_STDLIB_SOURCE_LOG_HASH_HEADER_AND_INVERSE_CHECKS',
    execution_context='LOCAL_PYTHON_STDLIB_METADATA_ONLY',
    source_sha256=sha(source), successor_sha256=sha(successor.encode()),
    all_five_theorem_headers_exact=True, all_three_audits_exact=True,
    full_original_compile_log_hash_matches_receipt=True,
    exact_inverse_reconstructs_original=True, no_source_execution=True))
put('README.md', '# Opening-front proof repair\n\n'
    'The original Completion36 compiler report leaves `[].length` uninterpreted '
    'at the final length contradiction. The successor normalizes that empty-list '
    'length while retaining the complete original statement and all five theorem headers.\n\n'
    'This packet preserves the exact original source, receipt, full compiler log, '
    'sole retained job stdout, one-site inverse diff, and unchanged declaration interfaces. '
    'The successor has not been compiled or replayed.\n')
records = []
for path in sorted(OUT.rglob('*')):
    if path.is_file() and path.name != 'manifest.json':
        data = path.read_bytes()
        records.append(dict(path=str(path.relative_to(OUT)), utf8_bytes=len(data), sha256=sha(data)))
document('manifest.json', dict(schema='p196-completion36-opening-repair-files/v1',
    module=MODULE, source=NAME + '.lean', source_sha256=sha(successor.encode()),
    endpoints=audits, files_excluding_this_manifest=records))
print(json.dumps(dict(status='SOURCE_REPAIR_READY_FOR_INDEPENDENT_REVIEW',
    source_sha256=sha(successor.encode()), source_bytes=len(successor.encode()),
    original_compile_log_sha256=sha(compile_log), original_compile_log_bytes=len(compile_log),
    original_receipt_sha256=sha(receipt_bytes), packet_files=len(records)+1)))
