"""Exercise the callback boundary with no solver or native product execution."""
from array import array
import hashlib
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
from check_guard_implementation import prefix_fixture
from learner_guard import install, add_split_constraint
from matrix_guard import preflight

HERE = Path(__file__).resolve().parent

def main():
    calls = []
    def original(args, matrix, negatives, result, cap):
        calls.append((matrix.name, sorted(negatives), cap))
        result['status'] = 'MOCK_NATIVE_CALLED'
    module = SimpleNamespace(native_completion=original)
    install(module, table_stage='final_product')
    rejected = 0
    for stage in ['raw_learner', 'before_refinement', 'unknown']:
        for action in [lambda: install(module, table_stage=stage),
                       lambda: add_split_constraint({}, lambda a,b: None, table_stage=stage)]:
            try:
                action()
            except ValueError:
                rejected += 1
            else:
                raise AssertionError('unsafe stage accepted')
    for action in [lambda: install(module),
                   lambda: install(SimpleNamespace(solve_terminals=original), table_stage='final_product'),
                   lambda: add_split_constraint({}, lambda a,b: None)]:
        try:
            action()
        except TypeError:
            rejected += 1
        else:
            raise AssertionError('missing stage or unsupported interface accepted')
    assert rejected == 9
    wrapped = module.native_completion
    install(module, table_stage='final_product')
    assert module.native_completion is wrapped
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(work=Path(tmp))
        outcomes = []
        for name, table in [('blocked.bin', array('I', [0]*19)),
                            ('surviving.bin', prefix_fixture())]:
            stored = array('I', table)
            if sys.byteorder != 'little':
                stored.byteswap()
            path = Path(tmp)/name
            path.write_bytes(stored.tobytes())
            result = {}
            module.native_completion(args, path, {'existing-negative'}, result, 8192)
            evidence = json.loads((Path(tmp)/result['necessary_guard']['evidence']).read_text())
            assert evidence['table_stage'] == 'final_product'
            assert evidence['matrix_sha256'] == hashlib.sha256(path.read_bytes()).hexdigest()
            outcomes.append(result)
        assert outcomes[0]['status'] == 'REFUTED'
        assert outcomes[0]['proof'].startswith('79 14 ')
        assert outcomes[1]['status'] == 'MOCK_NATIVE_CALLED'
        assert calls == [('surviving.bin', ['existing-negative'], 8192)]
    clauses = []
    add_split_constraint(preflight(array('I', [0]*19)),
                         lambda a,b: clauses.append([a,b]), table_stage='final_product')
    assert clauses == [['gklmmrjck', 'gklmmrjcp']]
    report = dict(status='PASS', table_stage='final_product', unsafe_api_rejections=rejected, blocked_native_calls=0, survivor_native_calls=1,
                  calls=calls, generated_split=clauses,
                  actual_native_product_runs=0, actual_solver_runs=0,
                  scope='Callback fixtures only; no positive P196 certificate')
    (HERE/'ADAPTER_CHECK.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__ == '__main__':
    main()
