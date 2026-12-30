from pathlib import Path
import fcntl, importlib.util, json, sys, traceback, time

base = Path(__file__).resolve().parent
attempt = base / ('metadata-attempt' + sys.argv[1].zfill(3))
attempt.mkdir(exist_ok=False)
code = (base / 'build.py').read_bytes()
configuration_text = (base / 'configuration.json').read_bytes()
(attempt / 'build.py').write_bytes(code)
(attempt / 'configuration.json').write_bytes(configuration_text)
started = time.monotonic()
try:
    paths = json.loads((base / 'input-map.json').read_text())['inputs']
    raw = {row['role']: Path(row['path']).read_text() if row['inline'] is None else row['inline'] for row in paths}
    config = json.loads(configuration_text)
    spec = importlib.util.spec_from_file_location('author_builder', attempt / 'build.py')
    builder = importlib.util.module_from_spec(spec); spec.loader.exec_module(builder)
    with open('/dev/shm/p196_2fda_native149/native-heavy.lock', 'a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        output = builder.build(raw, config)
    for name, body in output.items(): (attempt / name).write_text(body)
    audit = json.loads(output['audit.json'])
    receipt = {'status': audit['status'], 'complete_inputs': len(raw), 'whole_outputs': len(output),
               'elapsed_seconds': time.monotonic()-started,
               'builder': builder.pin(code), 'configuration': builder.pin(configuration_text),
               'output_pins': {name: builder.pin(body) for name, body in output.items()},
               'passed_data': audit['passed'], 'failed_data': audit['failed'],
               'failures': [c for c in audit['checks'] if not c['pass']], 'native_invocations': 0, 'codec_invocations': 0}
except BaseException as error:
    trace = traceback.format_exc(); (attempt / 'traceback.txt').write_text(trace)
    receipt = {'status': 'METADATA_PREPARATION_FAILED', 'error_type': type(error).__name__,
               'error': str(error), 'traceback': trace, 'elapsed_seconds': time.monotonic()-started,
               'native_invocations': 0, 'codec_invocations': 0}
(attempt / 'receipt.json').write_text(json.dumps(receipt, ensure_ascii=False, indent=2)+'\n')
print(json.dumps({k: receipt[k] for k in ['status','complete_inputs','whole_outputs','passed_data','failed_data','failures','error'] if k in receipt}), flush=True)
