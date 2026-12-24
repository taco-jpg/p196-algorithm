"""Serial subprocess execution under one caller-owned absolute deadline."""
from pathlib import Path
import datetime
import hashlib
import math
import os
import resource
import signal
import subprocess
import time
import traceback


class DeadlineExceeded(RuntimeError):
    pass


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def file_sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


class SerialDeadlineExecutor:
    def __init__(self, deadline, atomic, memory_bytes=2 * 1024**3):
        self.deadline = deadline
        self.atomic = atomic
        self.memory_bytes = memory_bytes
        self.native_seconds = 0.0
        self.failed = False
        self.active = None
        self.launches = 0
        self.cpu = min(os.sched_getaffinity(0))

    def check(self):
        if self.failed:
            raise RuntimeError('Previous stage failed; further launches are prohibited')
        if min(self.deadline - time.monotonic(), 60 - self.native_seconds) <= 0.1:
            self.failed = True
            raise DeadlineExceeded('Absolute or aggregate execution deadline exhausted')

    def kill_active(self):
        process = self.active
        if process is not None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            self.active = None

    def run(self, label, command, out, env, cwd, module, artifacts):
        self.check()
        before_hashes = {name: file_sha(path) if Path(path).exists() else None
                         for name, path in artifacts.items()}
        self.check()
        out = Path(out)
        out.mkdir(parents=True, exist_ok=True)
        log = out / (label + '.log')
        if log.exists():
            raise RuntimeError('Refusing to overwrite an existing stage log')
        remaining = min(self.deadline - time.monotonic(), 60 - self.native_seconds)
        wall = remaining - 0.05
        cpu_limit = max(1, math.ceil(wall))
        cpu = self.cpu
        memory = self.memory_bytes
        previous_mask = None

        def limits():
            # A fork inherits the parent's temporary registration mask.
            signal.pthread_sigmask(signal.SIG_SETMASK, previous_mask)
            os.sched_setaffinity(0, {cpu})
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
            resource.setrlimit(resource.RLIMIT_CPU, (cpu_limit, cpu_limit))
            resource.setrlimit(resource.RLIMIT_AS, (memory, memory))

        usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
        started_utc = utc()
        started = time.monotonic()
        process = None
        timed_out = False
        error = None
        creation_error = None
        try:
            with log.open('wb') as stream:
                previous_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGALRM})
                try:
                    process = subprocess.Popen(command, cwd=cwd, env=env,
                        stdout=stream, stderr=subprocess.STDOUT,
                        preexec_fn=limits, start_new_session=True)
                    self.active = process
                    self.launches += 1
                except BaseException as exc:
                    # If construction fails before returning a handle, Popen
                    # owns cleanup of its failed child setup. A returned handle
                    # is registered before any pending alarm can be delivered.
                    creation_error = repr(exc)
                    raise
                finally:
                    signal.pthread_sigmask(signal.SIG_SETMASK, previous_mask)
                timeout = min(wall - (time.monotonic() - started),
                              self.deadline - time.monotonic() - 0.05)
                if timeout <= 0:
                    raise DeadlineExceeded('Deadline expired during process startup')
                process.wait(timeout=timeout)
        except (subprocess.TimeoutExpired, DeadlineExceeded) as exc:
            timed_out = True
            error = repr(exc)
        except BaseException as exc:
            error = repr(exc) + '\n' + traceback.format_exc()
        finally:
            self.kill_active()
        elapsed = time.monotonic() - started
        self.native_seconds += elapsed
        usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
        after_hashes = {name: file_sha(path) if Path(path).exists() else None
                        for name, path in artifacts.items()}
        source_stable = all(before_hashes[name] == after_hashes[name]
                            for name in before_hashes if name != 'object')
        object_stable = (before_hashes.get('object') is None or
                         before_hashes['object'] == after_hashes.get('object'))
        passed = (process is not None and process.returncode == 0 and not timed_out
                  and error is None and source_stable and object_stable
                  and self.native_seconds <= 60 and time.monotonic() <= self.deadline)
        self.failed = not passed
        result = {'name': label, 'module': module, 'command': command,
            'cwd': str(cwd), 'started_utc': started_utc, 'completed_utc': utc(),
            'exit_code': process.returncode if process else None,
            'wall_timeout': timed_out, 'seconds': elapsed,
            'absolute_deadline_monotonic': self.deadline,
            'remaining_before_stage_seconds': remaining,
            'aggregate_native_seconds': self.native_seconds,
            'cpu_user_seconds': usage_after.ru_utime - usage_before.ru_utime,
            'cpu_system_seconds': usage_after.ru_stime - usage_before.ru_stime,
            'max_child_rss_so_far_kib': usage_after.ru_maxrss,
            'cpu_affinity': [cpu], 'cpu_limit_seconds': cpu_limit,
            'wall_limit_seconds': wall, 'address_space_limit_bytes': memory,
            'LEAN_NUM_THREADS': env.get('LEAN_NUM_THREADS'),
            'LEAN_PATH': env.get('LEAN_PATH'), 'input_hashes': before_hashes,
            'output_hashes': after_hashes, 'process_pid': process.pid if process else None,
            'registration_signal_mask_restored': previous_mask is None or
                signal.pthread_sigmask(signal.SIG_BLOCK, set()) == previous_mask,
            'process_group_cleanup_completed': True,
            'log': str(log), 'log_sha256': file_sha(log),
            'status': 'passed' if passed else 'failed'}
        if error:
            result['error'] = error
        if creation_error:
            result['process_constructor_error'] = creation_error
        self.atomic(out / (label + '.json'), result)
        return result
