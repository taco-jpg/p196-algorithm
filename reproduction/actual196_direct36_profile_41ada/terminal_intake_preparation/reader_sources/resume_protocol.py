"""Durable logical-query records and process ownership; imports no SAT code."""
import ctypes
import fcntl
import gzip
import hashlib
import json
import os
from pathlib import Path
import signal
import sys

PROTOCOL = 2
MIN_REAL_STATES = 19  # Twenty-prefix finite certificate; full Lean proof pending.

def require(ok, why):
    if not ok:
        raise ValueError(why)

def enc(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':')).encode()

def sha(b):
    return hashlib.sha256(b).hexdigest()

def atomic(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + '.tmp')
    with temporary.open('wb') as handle:
        handle.write(data)
        handle.flush()
        os.fsync(handle.fileno())
    temporary.replace(path)
    directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)

def put(path, value):
    atomic(path, enc(value) + b'\n')

def pack(path, value):
    atomic(path, gzip.compress(enc(value), mtime=0))

def unpack(path):
    return json.loads(gzip.decompress(Path(path).read_bytes()))

def owned_worker_guard(run_dir, lock_fd, owner_pid):
    """Keep the inherited flock and die if the supervising parent disappears.

    Register before any source restoration or solver import. The PPID check
    covers parent death before prctl registration; inherited flock ownership
    covers the entire Python startup interval.
    """
    require(sys.platform.startswith('linux'), 'Linux parent-death support required')
    require(type(lock_fd) is int and lock_fd >= 0, 'Worker requires inherited lock fd')
    require(type(owner_pid) is int and owner_pid > 1, 'Worker requires owner PID')
    libc = ctypes.CDLL(None, use_errno=True)
    libc.prctl.argtypes = [ctypes.c_int] + [ctypes.c_ulong] * 4
    libc.prctl.restype = ctypes.c_int
    if libc.prctl(1, signal.SIGKILL, 0, 0, 0) != 0:
        raise OSError(ctypes.get_errno(), 'PR_SET_PDEATHSIG failed')
    if os.getppid() != owner_pid:
        os.kill(os.getpid(), signal.SIGKILL)
        raise RuntimeError('Unreachable after owner-death signal')
    actual, expected = os.fstat(lock_fd), (Path(run_dir) / 'run.lock').stat()
    require((actual.st_dev, actual.st_ino) == (expected.st_dev, expected.st_ino),
            'Inherited descriptor is not this run lock')
    fcntl.flock(lock_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    # Do not close lock_fd. Its open-file description is shared with supervisor.

def validate_config(cfg):
    require(cfg.get('protocol') == PROTOCOL, 'Unsupported resume protocol')
    k = cfg.get('real_states')
    require(type(k) is int and k >= MIN_REAL_STATES, 'Reviewed prefix certificate excludes this state count')
    require(cfg.get('base') == 10 and cfg.get('start_state') == 0,
            'Unexpected base/start state')
    require(cfg.get('sink_state') == k and cfg.get('total_states') == k + 1,
            'Unexpected total/sink convention')
    require(cfg.get('seed') == [7, ['C', 9]], 'Wrong actual196 seed')

def validate_model(model, cfg):
    validate_config(cfg)
    n, sink = cfg['total_states'], cfg['sink_state']
    require(isinstance(model, dict), 'Candidate is not an object')
    require(type(model.get('base')) is int and model['base'] == 10,
            'Candidate base differs from query')
    require(type(model.get('k')) is int and model['k'] == n,
            'Candidate state count differs from query')
    delta, accept = model.get('delta'), model.get('accept')
    require(isinstance(delta, list) and len(delta) == n, 'Wrong transition row count')
    require(isinstance(accept, list) and len(accept) == n, 'Wrong final row count')
    for row in delta:
        require(isinstance(row, list) and len(row) == 19, 'Wrong pair alphabet width')
        require(all(type(x) is int and 0 <= x < n for x in row), 'Invalid transition target')
    for row in accept:
        require(isinstance(row, list) and len(row) == 11, 'Wrong final slot width')
        require(all(type(x) is bool for x in row), 'Final values must be Boolean')
    require(delta[sink] == [sink] * 19 and accept[sink] == [False] * 11,
            'Required rejecting absorbing sink is missing')
    require(accept[delta[0][7]][10], 'Actual196 seed rejected')

def read_candidate(path, cfg, chain):
    raw = Path(path).read_bytes()
    saved = json.loads(raw)
    require(saved.get('config_sha256') == sha(enc(cfg)), 'Candidate configuration mismatch')
    require(saved.get('logical_chain_sha256') == chain, 'Candidate logical-query mismatch')
    model = saved.get('model')
    validate_model(model, cfg)
    require(saved.get('model_sha256') == sha(enc(model)), 'Candidate model hash mismatch')
    require(saved.get('seed_accepted') is True, 'Candidate seed receipt is not positive')
    return saved, raw

def variable_top(rows, before=0):
    require(isinstance(rows, list), 'Invalid variable mapping')
    for offset, row in enumerate(rows, before + 1):
        require(isinstance(row, list) and len(row) == 2 and row[0] == offset,
                'Variable mapping IDs are not contiguous')
    return before + len(rows)

def audit_history(run_dir, cfg):
    """Check committed record identity without importing or starting a solver."""
    rd = Path(run_dir)
    ip, cp = rd / 'initial.json.gz', rd / 'checkpoint.json'
    paths = sorted((rd / 'refinements').glob('*.json.gz'))
    candidates = sorted((rd / 'candidates').glob('*.json'))
    if not ip.exists():
        require(not paths and not candidates and not cp.exists() and not (rd/'terminal.json').exists(),
                'Committed history exists without its initial query')
        return None
    initial = unpack(ip)
    require(initial.get('seed') == cfg['seed'], 'Initial seed differs from query')
    chain = sha(enc(initial))
    count, variables, npairs = len(initial['clauses']), variable_top(initial['variables']), initial['npairs']
    require(type(npairs) is int and npairs >= 0, 'Invalid initial pair count')
    saved = json.loads(cp.read_text()) if cp.exists() else None
    if saved is not None:
        require(saved.get('config_sha256') == sha(enc(cfg)), 'Checkpoint configuration mismatch')
        depth = saved.get('refinements')
        require(type(depth) is int and 0 <= depth <= len(paths),
                'Missing committed trailing refinement; refusing cursor rollback')
    fragments = []
    def at_depth(depth):
        state = dict(refinements=depth, logical_chain_sha256=chain,
                     clauses=count, variables=variables, npairs=npairs)
        if saved is not None and saved['refinements'] == depth:
            require(all(saved.get(k) == v for k, v in state.items()),
                    'Saved cursor hash/counts disagree with committed history')
        return state
    at_depth(0)
    for i, path in enumerate(paths):
        require(path.name == f'{i:06d}.json.gz', 'Refinement fragment gap')
        fragment = unpack(path)
        require(fragment.get('parent_sha256') == chain, 'Fragment parent hash mismatch')
        candidate_path = rd / 'candidates' / f'{i:06d}.json'
        _, candidate_raw = read_candidate(candidate_path, cfg, chain)
        require(fragment.get('candidate_sha256') == sha(candidate_raw),
                'Refinement candidate provenance mismatch')
        require(fragment.get('npairs_before') == npairs, 'Fragment starting pair count mismatch')
        after = fragment.get('npairs_after')
        require(type(after) is int and npairs <= after <= npairs + 1,
                'Invalid fragment pair count')
        require(isinstance(fragment.get('clauses'), list) and fragment['clauses'],
                'Empty/invalid committed refinement')
        count += len(fragment['clauses'])
        variables = variable_top(fragment['variables'], variables)
        npairs = after
        chain = sha(enc(fragment))
        fragments.append(fragment)
        at_depth(i + 1)
    for candidate_path in candidates:
        require(candidate_path.stem.isdigit() and len(candidate_path.stem) == 6,
                'Malformed candidate filename')
        require(int(candidate_path.stem) <= len(paths),
                'Candidate history is ahead of missing refinements')
    pending = rd / 'candidates' / f'{len(paths):06d}.json'
    if pending.exists():
        read_candidate(pending, cfg, chain)
    return dict(initial=initial, fragments=fragments, **at_depth(len(paths)))

def checked_terminal(run_dir, cfg, history):
    rd = Path(run_dir)
    path = rd / 'terminal.json'
    if not path.exists():
        return None
    require(history is not None, 'Terminal record without complete history')
    terminal = json.loads(path.read_text())
    require(terminal.get('config_sha256') == sha(enc(cfg)), 'Terminal configuration mismatch')
    for key in ('refinements', 'logical_chain_sha256', 'clauses', 'variables', 'npairs'):
        require(terminal.get(key) == history[key], 'Terminal cursor mismatch: ' + key)
    require(terminal.get('lean_theorem') is False, 'Terminal record exceeds computed scope')
    outcome = terminal.get('outcome')
    require(outcome in ('UNSAT_COMPUTED_UNFORMALIZED', 'CANDIDATE_EXACT_CHECK_PASSED'),
            'Unrecognized terminal outcome')
    if outcome == 'CANDIDATE_EXACT_CHECK_PASSED':
        path = rd / 'candidates' / f"{history['refinements']:06d}.json"
        saved, raw = read_candidate(path, cfg, history['logical_chain_sha256'])
        require(terminal.get('candidate_sha256') == sha(raw), 'Terminal candidate mismatch')
        require(terminal.get('model_sha256') == saved['model_sha256'], 'Terminal model mismatch')
    return terminal
