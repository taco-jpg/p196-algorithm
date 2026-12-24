"""Capture the first native solve's proof stream with bounded memory.

Proof logging leaves the pinned learner and clauses unchanged. Native bytes
remain unverified evidence, not a Lean certificate.
"""
import hashlib, inspect, json, os
from pathlib import Path
from resume_protocol import enc, put, require, sha

def new_learner(ice, states, seed, solver_name):
    require(solver_name == 'cadical195', 'Unexpected native backend')
    original = ice.Solver
    def logging_factory(*args, **kwargs):
        require(not args and kwargs == {'name': solver_name}, 'Original factory call changed')
        solver = original(name=solver_name, with_proof=True)
        native = solver.solver
        require(type(native).__name__ == 'Cadical195', 'Different native proof backend')
        require(native.prfile is not None and native.prfile.fileno() >= 0,
                'Native proof stream is absent')
        return solver
    ice.Solver = logging_factory
    try:
        return ice.Learner(states, seed, solver_name=solver_name)
    finally:
        ice.Solver = original

def seal_native_proof(solver, run_dir, config_sha256, query_sha256, sat):
    require(type(sat) is bool, 'Solve did not return a verdict')
    native = solver.solver
    require(type(native).__name__ == 'Cadical195' and native.prfile is not None,
            'Proof stream changed')
    getter = inspect.getsource(type(native).get_proof)
    require('pysolvers.flushpr(self.prfp)' in getter
            and hasattr(native, 'prfp'), 'Pinned proof getter has a different flush API')
    import pysolvers
    pysolvers.flushpr(native.prfp)
    duplicate = os.dup(native.prfile.fileno())
    path = Path(run_dir) / 'native_proof.bin'
    digest = hashlib.sha256()
    size = 0
    try:
        solver.delete()
        os.lseek(duplicate, 0, os.SEEK_SET)
        with path.open('xb') as output:
            while True:
                chunk = os.read(duplicate, 1 << 20)
                if not chunk:
                    break
                output.write(chunk)
                digest.update(chunk)
                size += len(chunk)
            output.flush()
            os.fsync(output.fileno())
    finally:
        os.close(duplicate)
    result = dict(schema='p196-native-proof-capture-v1',
        status='NATIVE_BYTES_UNCHECKED', backend='cadical195',
        config_sha256=config_sha256, query_sha256=query_sha256,
        satisfiable=sat, file=path.name, bytes=size, sha256=digest.hexdigest(),
        native_solver_closed=True, native_solver_repeated=False,
        lean_theorem=False, p196_status='UNRESOLVED')
    put(Path(run_dir) / 'native_proof.json', result)
    return result

def audit_native_proof(run_dir, cfg, query_sha256):
    rd = Path(run_dir)
    result = json.loads((rd / 'native_proof.json').read_text())
    require(result['schema'] == 'p196-native-proof-capture-v1'
            and result['status'] == 'NATIVE_BYTES_UNCHECKED'
            and result['backend'] == cfg['solver'] == 'cadical195'
            and result['config_sha256'] == sha(enc(cfg))
            and result['query_sha256'] == query_sha256
            and type(result['satisfiable']) is bool
            and result['file'] == 'native_proof.bin'
            and result['native_solver_closed'] is True
            and result['native_solver_repeated'] is False
            and result['lean_theorem'] is False,
            'Native proof evidence binding differs')
    digest = hashlib.sha256()
    size = 0
    with (rd / result['file']).open('rb') as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b''):
            digest.update(chunk)
            size += len(chunk)
    require(size == result['bytes'] and digest.hexdigest() == result['sha256'],
            'Native proof bytes differ')
    return result
