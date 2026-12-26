from pathlib import Path
import ast, hashlib, json, subprocess, time

ROOT = Path('/workspace/scratch/494839441414/semantic_terminal79_preparation')
NODE = '/opt/codex/runtimes/codex-primary-runtime/dependencies/node/bin/node'

def pin_bytes(data):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}

def pin(path):
    return pin_bytes(Path(path).read_bytes())

records = []
for relative in ['phase65_to79.js', 'driver/run_terminal79_once.cjs']:
    command = [NODE, '--check', str(ROOT/relative)]
    started = time.monotonic()
    completed = subprocess.run(command, cwd='/', stdin=subprocess.DEVNULL,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20)
    stdout_path = ROOT/'driver'/('SYNTAX_'+Path(relative).name+'.stdout.txt')
    stderr_path = ROOT/'driver'/('SYNTAX_'+Path(relative).name+'.stderr.txt')
    stdout_path.write_bytes(completed.stdout)
    stderr_path.write_bytes(completed.stderr)
    records.append({'path': relative, 'source': pin(ROOT/relative), 'command': command,
                    'exit_code': completed.returncode, 'elapsed_seconds': time.monotonic()-started,
                    'stdout': {'path': str(stdout_path.relative_to(ROOT)), **pin(stdout_path)},
                    'stderr': {'path': str(stderr_path.relative_to(ROOT)), **pin(stderr_path)},
                    'mode': 'NODE_SYNTAX_CHECK_ONLY_NO_SOURCE_EVALUATION'})
    if completed.returncode:
        raise SystemExit('SYNTAX_FAILURE '+relative)

monitor = (ROOT/'driver/monitor_once.py').read_text()
module = ast.parse(monitor, filename='driver/monitor_once.py')
main = next(n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == 'main')
ready_guard = next(n for n in ast.walk(main) if isinstance(n, ast.If)
                   and ast.unparse(n.test) == "authorized.get('ready') is not True")
output_latch = next(n for n in ast.walk(main) if isinstance(n, ast.Call)
                    and ast.unparse(n.func) == 'OUT.mkdir')
assert ready_guard.lineno < output_latch.lineno
assert any(isinstance(n, ast.Raise) for n in ast.walk(ready_guard))

bindings = json.loads((ROOT/'driver/DRIVER_BINDINGS.json').read_text())
boundary = json.loads((ROOT/'BOUNDARY.json').read_text())
assert bindings['ready'] is False
assert bindings['source_review'] == 'PENDING_INDEPENDENT_SOURCE_REVIEW'
assert bindings['control_review'] == 'PENDING_INDEPENDENT_CONTROL_REVIEW'
assert bindings['inputs'] == boundary['inputs']
assert bindings['inputs'][0]['json_field'] == 'leftRows'
assert bindings['worker_pin'] == pin(ROOT/'driver/run_terminal79_once.cjs')
assert bindings['boundary_pin'] == pin(ROOT/'BOUNDARY.json')
assert bindings['source_pin'] == pin(ROOT/'phase65_to79.js')
assert bindings['algorithm_limits'] == boundary['algorithm_limits']

receipt = {'schema': 'p196-terminal65-through79-static-control-preflight-v1',
           'status': 'SYNTAX_AND_BINDING_CHECKS_PASS_QUERY_NOT_INVOKED',
           'javascript': records,
           'python': {'source': pin(ROOT/'driver/monitor_once.py'),
                      'mode': 'AST_PARSE_ONLY', 'functions': len([n for n in module.body if isinstance(n, ast.FunctionDef)]),
                      'ready_guard_line': ready_guard.lineno, 'exclusive_output_latch_line': output_latch.lineno},
           'bindings': pin(ROOT/'driver/DRIVER_BINDINGS.json'),
           'input_field': 'leftRows', 'ready': False,
           'mathematical_invocations': 0, 'worker_invocations': 0,
           'monitor_invocations': 0, 'Lean_invocations': 0,
           'qualification': 'Node --check parses source only. Python ast.parse and JSON/hash checks do not run the monitor, worker, mathematical function, or any Lean source.'}
target = ROOT/'driver/STATIC_PREFLIGHT.json'
target.write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps({'receipt': pin(target), 'javascript_parses': len(records),
                  'python_ast': 'PASS', 'query_invocations': 0}))
