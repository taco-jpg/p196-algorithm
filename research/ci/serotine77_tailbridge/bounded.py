"""Bounded native stages used only by the hosted verification workflow."""
from pathlib import Path
import hashlib, json, os, resource, signal, subprocess, time, traceback

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def atomic(p, value):
    p = Path(p)
    tmp = p.with_name(p.name + '.tmp')
    tmp.write_text(json.dumps(value, indent=2) + '\n')
    tmp.replace(p)

def runtime_env(toolchain):
    return {'PATH': str(toolchain / 'bin') + os.pathsep + os.environ.get('PATH', os.defpath),
            'HOME': os.environ.get('HOME', '/tmp'), 'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8',
            'LEAN_SYSROOT': str(toolchain), 'LEAN_NUM_THREADS': '1',
            'LD_LIBRARY_PATH': str(toolchain / 'lib/lean') + ':' + str(toolchain / 'lib')}

def run(label, argv, out, cwd, env, wall=1200):
    log = out / (label + '.log')
    cpu = min(os.sched_getaffinity(0))
    def limits():
        os.sched_setaffinity(0, {cpu})
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3, 4 * 1024**3))
        resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
        resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, 64 * 1024**2))
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic()
    expired = False
    child = None
    result = {'status': 'running', 'label': label, 'command': argv, 'cwd': str(cwd),
        'exit_code': None, 'wall_timeout': False, 'passed': False,
        'cpu_affinity': [cpu], 'address_space_bytes': 4 * 1024**3,
        'cpu_seconds_limit': 1200, 'wall_seconds_limit': wall,
        'stack_bytes': 64 * 1024**2, 'LEAN_NUM_THREADS': '1',
        'LEAN_PATH': env.get('LEAN_PATH'), 'log': log.name}
    atomic(out / (label + '.json'), result)
    try:
        with log.open('w') as stream:
            child = subprocess.Popen(argv, cwd=cwd, env=env, stdout=stream,
                stderr=subprocess.STDOUT, preexec_fn=limits, start_new_session=True)
            result['pid'] = child.pid
            atomic(out / (label + '.json'), result)
            try:
                child.wait(timeout=wall)
            except subprocess.TimeoutExpired:
                expired = True
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
    except BaseException as error:
        result.update(error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        if child is not None and child.poll() is None:
            os.killpg(child.pid, signal.SIGKILL)
            child.wait()
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        passed = child is not None and child.returncode == 0 and not expired and 'error' not in result
        result.update(status='passed' if passed else 'failed',
            exit_code=None if child is None else child.returncode,
            wall_timeout=expired, seconds=time.monotonic() - start,
            user_seconds=after.ru_utime - before.ru_utime,
            system_seconds=after.ru_stime - before.ru_stime,
            max_child_rss_so_far_kib=after.ru_maxrss,
            log_sha256=sha(log) if log.exists() else None, passed=passed)
        atomic(out / (label + '.json'), result)
        print(json.dumps(result), flush=True)
    return result
