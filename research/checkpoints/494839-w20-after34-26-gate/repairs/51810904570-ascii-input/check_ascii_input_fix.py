import ast
import difflib
import hashlib
import json
from pathlib import Path
import resource
import signal
import time

ROOT = Path('/workspace/scratch/494839441414/runtime_next26_recovery')
def fingerprint(raw):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}
resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))
signal.alarm(120)
started = time.monotonic()
helper_raw = (ROOT/'gate/foundation191.py').read_bytes()
assert fingerprint(helper_raw)['git_blob'] == '91d437635a7a9b529282cc5d0839dee5e0fcebf4'
helper = helper_raw.decode('utf-8')
node = next(n for n in ast.parse(helper).body if isinstance(n, ast.FunctionDef) and n.name == 'canonical_json')
namespace = {'json': json}
exec(compile(ast.Module(body=[node], type_ignores=[]), 'exact-91d-canonical_json', 'exec'), namespace)
original = (ROOT/'FOUNDATION191_INPUTS.actual.json').read_bytes()
assert fingerprint(original)['git_blob'] == 'b584a804f925b9c7ee1e00a89d4314045788ba7f'
value = json.loads(original)
cfg = json.loads((ROOT/'INPUTS.final.inert.json').read_bytes())
assert cfg['foundation191'] == value
corrected = namespace['canonical_json'](value)
assert original != corrected and json.loads(corrected) == value
assert fingerprint(corrected)['git_blob'] == '2df6201ca2e8b03c1f639ac34bb34e12350573d7'
assert (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False)+'\n').encode('utf-8') == original
assert corrected == namespace['canonical_json'](cfg['foundation191'])
output = ROOT/'FOUNDATION191_INPUTS.ascii.json'
output.write_bytes(corrected)
assert output.read_bytes() == corrected
record = {'schema':'p196-foundation191-exact-ascii-serialization-repair-v1',
          'status':'PASS_SAME_JSON_VALUE_EXACT_UNCHANGED_CONSUMER_SERIALIZATION',
          'original':fingerprint(original), 'replacement':fingerprint(corrected),
          'unchanged_helper':fingerprint(helper_raw), 'unchanged_function_source':ast.get_source_segment(helper,node),
          'source_run':51810904570, 'source_job':160175480428,
          'source_commit':'83d222ba722d9a5c8275dd65769b6da46d8872b9',
          'original_full_job_log':'815ef64d7733bf7dd8e330dfddd479729fc1acf6',
          'original_consumer_equality':False,'corrected_consumer_equality':True,
          'json_value_and_every_nested_pin_unchanged':True,
          'non_ascii_codepoints':[{'character_offset':i,'codepoint':hex(ord(c))} for i,c in enumerate(original.decode()) if ord(c)>127],
          'full_inverse':'Serialize the same JSON value with ensure_ascii=False, sorted keys, indent2 and final LF; exact original bytes recovered.',
          'unified_diff':''.join(difflib.unified_diff(original.decode().splitlines(True),corrected.decode().splitlines(True),fromfile='b584-original.json',tofile='2df620-canonical-ascii.json')),
          'memory_limit_bytes':2147483648,'wall_limit_seconds':120,
          'elapsed_seconds':time.monotonic()-started,'script':fingerprint(Path(__file__).read_bytes()),
          'fixture_tests_run':0,'native_invocations':0,'archive_or_payload_reads':0,
          'object_key_recomputations':0,'cache_ledger_or_ref_mutations':0}
raw = (json.dumps(record, sort_keys=True, indent=2, ensure_ascii=False)+'\n').encode()
(ROOT/'ASCII_SERIALIZATION_FIX.json').write_bytes(raw)
signal.alarm(0)
print(json.dumps({'repair_record':fingerprint(raw),'replacement':fingerprint(corrected),'unicode_codepoint_count':len(record['non_ascii_codepoints']),'elapsed_seconds':record['elapsed_seconds']},sort_keys=True))
