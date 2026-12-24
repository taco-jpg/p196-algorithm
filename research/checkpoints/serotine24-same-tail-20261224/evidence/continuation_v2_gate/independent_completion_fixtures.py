from pathlib import Path, PurePosixPath
import ast, copy, fnmatch, hashlib, json, math
gate = Path('/workspace/scratch/ee28969dc423/evidence/continuation_v2_gate/gate.py')
source = gate.read_text()
assert hashlib.sha256(source.encode()).hexdigest() == '223af09fd108f40a46988b01cbfdcf03e960acb3cea0394902de27f8a2b353c6'
node = next(n for n in ast.parse(source).body if isinstance(n, ast.FunctionDef) and n.name == 'verify_completion')
memory = {}
class ReviewReject(Exception): pass
class VirtualPath:
    def __init__(self, value): self.value = str(value)
    def __str__(self): return self.value
    def __truediv__(self, value): return VirtualPath(str(PurePosixPath(self.value) / value))
    @property
    def parent(self): return VirtualPath(str(PurePosixPath(self.value).parent))
    def is_file(self): return self.value in memory
    def glob(self, pattern):
        prefix = self.value + '/'
        return [VirtualPath(k) for k in memory if k.startswith(prefix) and fnmatch.fnmatch(k[len(prefix):], pattern)]
def need(value, reason):
    if not value: raise ReviewReject(reason)
def read(path): return copy.deepcopy(memory[str(path)])
def sha(path):
    if str(path) == 'fixture/controller.py': return 'CONTROLLER_FIXTURE'
    return hashlib.sha256(json.dumps(memory[str(path)], sort_keys=True, separators=(',', ':')).encode()).hexdigest()
def regular(path): need(path.is_file(), 'missing virtual file')
environment = {'need': need, 'read': read, 'sha': sha, 'regular': regular, 'math': math,
               'SCHEMA': 'ABSTRACT_REVIEW_FIXTURE', 'MODULE': 'ABSTRACT_REVIEW_MODULE',
               'stage_kind': lambda stage: stage, 'OUT': VirtualPath('fixture/out'),
               '__file__': 'fixture/controller.py'}
exec(compile(ast.Module(body=[node], type_ignores=[]), '<isolated verify_completion>', 'exec'), environment)
verify = environment['verify_completion']
def fixture(mode='current', mutate=None):
    memory.clear()
    path = VirtualPath('fixture/stage/final.json')
    completion_path = path.parent / 'completion.json'
    record = {'schema': environment['SCHEMA'], 'stage': 'compile', 'module': environment['MODULE'],
              'symbols': ['ABSTRACT_ENDPOINT'], 'limits': {'wall_seconds': 1200},
              'controller_sha256': 'CONTROLLER_FIXTURE', 'stage_started_monotonic': 0.0,
              'stage_deadline_monotonic': 1200.0, 'completed_monotonic': 1000.0,
              'object_sha256': 'NOT_A_NATIVE_OBJECT'}
    memory[str(path)] = record
    completion = {key: record[key] for key in ['schema', 'stage', 'module', 'symbols', 'limits',
                   'controller_sha256', 'stage_started_monotonic', 'stage_deadline_monotonic']}
    completion.update(status='PASS', stage_receipt={'path': str(path), 'sha256': sha(path)},
                      canonical_object='fixture/not-a-real-object', object_sha256='NOT_A_NATIVE_OBJECT',
                      validation_finished_monotonic=1010.0, promotion_finished_monotonic=1020.0,
                      completed_monotonic=1030.0, execution_error=None)
    memory[str(completion_path)] = completion
    config = {'target': {'object': 'fixture/not-a-real-object'}}
    observation = {'stage_receipt': {'path': str(path), 'sha256': sha(path)},
                   'completion_receipt': {'path': str(completion_path), 'sha256': sha(completion_path)},
                   'stage_deadline_monotonic': 1200.0, 'observed_monotonic': 1040.0}
    journal = {'schema': environment['SCHEMA'], 'module': environment['MODULE'],
               'controller_sha256': 'CONTROLLER_FIXTURE', 'status': 'STAGE_COMPLETIONS_OBSERVED',
               'observed_unix': 1.0, 'stage_completions': [observation]}
    if mutate is not None: mutate(record, completion, observation, journal)
    if mode == 'current': config['_stage_completions'] = {str(path): observation}
    elif mode == 'durable': memory['fixture/out/invocations/attempt001/observed-stage-00.json'] = journal
    elif mode == 'final': memory['fixture/out/invocations/attempt001/final.json'] = journal
    elif mode != 'none': raise AssertionError(mode)
    return config, path, record
def accepts(mode='current', mutate=None):
    config, path, record = fixture(mode, mutate)
    try:
        verify(config, path, record)
        return True
    except ReviewReject:
        return False
valid = {}
invalid = {}
valid['current_invocation_on_time'] = accepts()
valid['durable_before_next_stage'] = accepts('durable')
valid['earlier_success_survives_later_failure'] = accepts('final', lambda r,c,o,j: j.update(status='BLOCKED_OR_FAILED', completed_unix=2.0))
valid['exact_deadline_observation'] = accepts('current', lambda r,c,o,j: o.update(observed_monotonic=1200.0))
invalid['missing_post_seal_observation'] = not accepts('none')
invalid['late_post_seal_write_observation'] = not accepts('current', lambda r,c,o,j: o.update(observed_monotonic=1200.001))
invalid['observation_before_seal_cutpoint'] = not accepts('current', lambda r,c,o,j: o.update(observed_monotonic=1029.0))
invalid['wrong_completion_digest'] = not accepts('current', lambda r,c,o,j: o['completion_receipt'].update(sha256='WRONG'))
invalid['wrong_provisional_receipt_digest'] = not accepts('current', lambda r,c,o,j: o['stage_receipt'].update(sha256='WRONG'))
invalid['nonfinite_observation'] = not accepts('current', lambda r,c,o,j: o.update(observed_monotonic=float('nan')))
invalid['uncompleted_supervisor_record'] = not accepts('final', lambda r,c,o,j: j.update(status='REQUESTED_NOT_ACCEPTED'))
invalid['wrong_supervisor_controller'] = not accepts('durable', lambda r,c,o,j: j.update(controller_sha256='OTHER_CONTROLLER'))
invalid['observation_deadline_mismatch'] = not accepts('current', lambda r,c,o,j: o.update(stage_deadline_monotonic=1201.0))
assert all(valid.values()), valid
assert all(invalid.values()), invalid
print(json.dumps({'status':'PYTHON_ONLY_ISOLATED_COMPLETION_FIXTURES_PASS',
 'controller_sha256':hashlib.sha256(source.encode()).hexdigest(), 'valid_cases':valid,
 'rejected_cases':invalid, 'tested_function':'verify_completion',
 'full_controller_imported_or_run':False, 'native_processes_launched':0,
 'synthetic_native_receipts_written':False, 'fixture_storage':'in-memory abstract non-native data only'}))
