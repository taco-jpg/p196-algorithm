"""Capture the first native solve's proof stream with bounded memory.

Proof logging leaves the pinned learner and clauses unchanged. Native bytes
remain unverified evidence, not a Lean certificate.
"""
import ctypes, hashlib, inspect, json, os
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
    getter = inspect.getsource(type(native).get_proof).encode()
    require(hashlib.sha256(getter).hexdigest() == 'a252db05cb86a88d868ddffb994812d4297a9303d336e8fcf23649d15fa4daae',
            'Pinned public proof getter changed')
    require(os.name == 'posix', 'Native proof capture requires the pinned POSIX runtime')
    require(hashlib.sha256(Path(inspect.getfile(type(native))).read_bytes()).hexdigest()
            == 'd3463ac8a357bc938b03b9786880e0b9e15b34cf65b773e4993d8ec41e37690f',
            'Pinned Python solver wrapper changed')
    path = Path(run_dir) / 'native_proof.bin'
    digest = hashlib.sha256()
    size = 0
    try:
        # PySAT1.8.dev24 owns a separate C FILE* from fdopen. Its binary
        # tracer can retain bytes despite Python seek/read and solver deletion.
        # Flush C output streams before the pinned getter's seek/read lifecycle.
        libc = ctypes.CDLL(None, use_errno=True)
        libc.fflush.argtypes = [ctypes.c_void_p]
        libc.fflush.restype = ctypes.c_int
        require(libc.fflush(None) == 0, 'C stdio proof flush failed')
        native.prfile.seek(0)
        with path.open('xb') as output:
            while True:
                chunk = native.prfile.read(1 << 20)
                if not chunk:
                    break
                output.write(chunk)
                digest.update(chunk)
                size += len(chunk)
            output.flush()
            os.fsync(output.fileno())
    finally:
        solver.delete()
    require(sat or size > 0, 'UNSAT native proof stream is empty')
    result = dict(schema='p196-native-proof-capture-v1',
        status='NATIVE_BYTES_UNCHECKED', backend='cadical195',
        config_sha256=config_sha256, query_sha256=query_sha256,
        satisfiable=sat, file=path.name, bytes=size, sha256=digest.hexdigest(),
        capture_method='libc_fflush_all_then_seek_read_before_delete',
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
            and result['capture_method'] == 'libc_fflush_all_then_seek_read_before_delete'
            and (result['satisfiable'] or result['bytes'] > 0)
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
