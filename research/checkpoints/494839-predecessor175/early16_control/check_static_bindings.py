"""Independent source/control identity checks; never import or run the extractor."""
from pathlib import Path
import ast
import hashlib
import json

P = Path('/workspace/scratch/494839441414/frontier_selected16_early_graph_preparation')
O = Path('/dev/shm/root_selected16_preparation_review')
checks = []

def pin(b):
    return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
                bytes=len(b), sha256=hashlib.sha256(b).hexdigest())

def ck(name, passed):
    checks.append(dict(name=name, passed=bool(passed)))
    if not passed:
        raise AssertionError(name)

bindings_raw = (P/'BINDINGS.json').read_bytes()
config = json.loads(bindings_raw)
boundary = json.loads((P/'BOUNDARY.json').read_bytes())
api = json.loads((P/'COMPLETE_SOURCE_API.json').read_bytes())
source_bytes = {n:(P/n).read_bytes() for n in ('extract_selected16.py','run_once.py')}
ck('inert bindings', config['ready'] is False)
ck('exact binding pin', pin(bindings_raw) == boundary['bindings'])
ck('exact worker', pin(source_bytes['extract_selected16.py']) == config['worker'] == boundary['worker'])
ck('exact runner', pin(source_bytes['run_once.py']) == config['runner'] == boundary['runner'])
ck('fixed limits', config['limits'] == boundary['limits'] == dict(worker_wall_seconds=110,host_wall_seconds=120,address_space_bytes=2147483648,aggregate_output_bytes=268435456,nodes=250000,links=500000,input_file_bytes=67108864,input_line_bytes=4194304,input_total_bytes=536870912))
expected = [(171,j) for j in (1,2,5,6)] + [(i,j) for i in (165,164,166) for j in range(4)]
ck('exact selected16', [tuple(x) for x in config['selected_decisions']] == expected)
ck('same boundary selection', config['selected_decisions'] == boundary['selection'])
ck('all43 input descriptors', len(config['inputs']) == 43 and config['inputs'] == boundary['input_pins'])
ck('aggregate retained input bytes', sum(x['pin']['bytes'] for x in config['inputs'].values()) == boundary['exact_input_bytes'] == 77487561)
for key, desc in config['inputs'].items():
    path = Path(desc['path'])
    ck('regular canonical input '+key, path.resolve(strict=True) == path and path.is_file())
    ck('full retained input identity '+key, pin(path.read_bytes()) == desc['pin'])
for name in ('ACTIVATION.json',):
    ck('absent before root activation '+name, not (P/name).exists())
for key in ('output','host_output'):
    path = Path(config[key])
    ck('fresh '+key, not path.exists() and not path.is_symlink())
for item in api['own_full_declarations']:
    raw = source_bytes[item['source_file']]
    text = raw[item['start_byte']:item['end_byte']].decode()
    ck('complete declaration '+item['source_file']+':'+item['qualified_name'], text == item['full'] and pin(text.encode()) == item['full_pin'])
    ck('header body reconstruction '+item['source_file']+':'+item['qualified_name'], item['header']+item['body'] == item['full'])
ck('40 complete declarations', len(api['own_full_declarations']) == 40)
worker_ast = ast.parse(source_bytes['extract_selected16.py'])
imports = [n.module for n in ast.walk(worker_ast) if isinstance(n,ast.ImportFrom)] + [a.name for n in ast.walk(worker_ast) if isinstance(n,ast.Import) for a in n.names]
ck('worker imports only bounded reader libraries', set(imports) <= {'pathlib','collections','argparse','hashlib','json','os','re','stat','sys','time'})
calls = [ast.unparse(n.func) for n in ast.walk(worker_ast) if isinstance(n,ast.Call)]
ck('no executable evaluator or subprocess in worker', not any(x in {'exec','eval','compile','__import__','subprocess.run','subprocess.Popen','os.system','os.popen'} for x in calls))
worker = source_bytes['extract_selected16.py'].decode()
runner = source_bytes['run_once.py'].decode()
for s in ["sorted(branch[0] for branch in branches) == [0, 1]", "for branch_position, branch in enumerate(branches)", "for key in sorted(missing)", "'negative_classification': None", "'formal_provider': None", "'actual_contexts': 4", "'query_calls': 0, 'transition_evaluations': 0", "'arbitrary_actual_incoming_membership_remains_external': True"]:
    ck('exact saved-graph contract '+s, s in worker)
for s in ["HOST.mkdir(exist_ok=False)", "OUTPUT.exists()", "start_new_session=True", "preexec_fn=limits", "os.killpg(child.pid, signal.SIGKILL)", "'launch_attempts': 1", "'no_retry': True", "receipt.get('failure') is None", "'source_review', 'control_review'", "TOTAL_OUTPUT - HOST_RESERVE"]:
    ck('exact host control '+s, s in runner)
ck('terminal API uses exact retained source', api['terminal_actual_source_full'].encode() == Path(config['inputs']['provider_source']['path']).read_bytes())
ck('terminal endpoint retains actual caps and width premise', 'theorem caps_selected53_excluded' in api['terminal_actual_source_full'] and '(hw15 : 15≤width)' in api['terminal_actual_source_full'])
report = dict(schema='p196-root-selected16-extractor-source-controls-v1',status='PASS_STATIC_SOURCE_AND_CONTROL_BINDINGS_NOT_INVOKED',worker=config['worker'],runner=config['runner'],bindings=pin(bindings_raw),checks=checks,check_count=len(checks),source_definitions=40,input_files=43,input_bytes=77487561,extractor_invocations=0,query_invocations=0,Lean_invocations=0)
O.mkdir(exist_ok=True)
(O/'COMPARISON.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(status=report['status'],checks=len(checks),report=pin((O/'COMPARISON.json').read_bytes()))))
