#!/usr/bin/env python3
"""Public-source verification utilities; no private controller or cache authority."""
from pathlib import Path
import ctypes
import datetime
import hashlib
import json
import os
import re
import resource
import selectors
import shlex
import signal
import stat
import subprocess
import tempfile
import time

PARENT_PID = os.getpid()
WRAPPER_MARKER = "P196 job-local wall-bound wrapper v1"
COMPILER_WRAPPER_MARKER = "P196 job-local compiler j1-stack65536-asyncfalse-warningerror wrapper v3"
FIXED_FLAGS = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE = re.compile(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+\Z")
AXIOMS = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
LIMITS = {"address_space":8589934592,"cpu":1200,"wall":1200,"stack":67108864,
          "native_log":16777216,"phase_log":67108864,"evidence_total":1073741824,
          "native_calls":32768,"evidence_files":100000,"job_wall":20880,
          "setup_wall":900,"verifier_wall":18480,"cleanup_wall":5}

class PreparationFailure(ValueError):
    pass

def need(value, message):
    if not value:
        raise ValueError(message)

def strict(raw):
    def pairs(items):
        value = {}
        for key, item in items:
            need(key not in value, "Duplicate JSON key")
            value[key] = item
        return value
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda item: (_ for _ in ()).throw(ValueError(item)))

def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n").encode("ascii")

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def regular(path):
    path = Path(path)
    st = path.lstat()
    need(stat.S_ISREG(st.st_mode) and not path.is_symlink(), "Expected ordinary file: " + str(path))
    return st

def file_pin(path, cap=2147483648):
    st = regular(path)
    need(st.st_size <= cap, "File exceeds bound")
    a, b = hashlib.sha256(), hashlib.sha1(b"blob " + str(st.st_size).encode() + b"\0")
    count = 0
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            count += len(block)
            need(count <= cap, "File grew beyond bound")
            a.update(block); b.update(block)
    after = regular(path)
    need(count == st.st_size == after.st_size and
         (st.st_dev,st.st_ino,st.st_mtime_ns) == (after.st_dev,after.st_ino,after.st_mtime_ns),
         "File changed while hashing")
    return {"bytes":count,"sha256":a.hexdigest(),"git_blob":b.hexdigest()}

def match(path, expected, cap=2147483648):
    need(file_pin(path, cap) == expected, "Whole file identity differs: " + str(path))

def atomic(path, value, initial=False):
    path = Path(path)
    raw = encoded(value)
    fd, tmp = tempfile.mkstemp(prefix=".public-receipt-", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw); stream.flush(); os.fsync(stream.fileno())
        if initial:
            os.link(tmp, path)
        else:
            regular(path)
            os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)
    return pin(raw)

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def enable_reaping():
    if ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) != 0:
        raise OSError(ctypes.get_errno(), "Cannot enable owned descendant reaping")

def wrapper_bytes(native):
    if any(c in str(native) for c in "\r\n\0"):
        raise PreparationFailure("A tool path cannot contain control delimiters")
    return ("#!/usr/bin/env bash\n# " + WRAPPER_MARKER + "\n"
            "set -euo pipefail\n"
            "ulimit -v 8388608\n"
            "ulimit -s 65536\n"
            "ulimit -t 1200\n"
            "exec /usr/bin/timeout --signal=KILL 1200s " + shlex.quote(str(native)) + ' "$@"\n').encode()



def compiler_argument_guard_bytes():
    """Admit exact long names and argument-aware short clusters from pinned Lean 4.19."""
    return r"""p196_take_value=0
p196_options_done=0
for p196_argument in "$@"; do
  if [[ "$p196_take_value" == 1 ]]; then
    p196_take_value=0
    continue
  fi
  if [[ "$p196_options_done" == 1 ]]; then
    continue
  fi
  case "$p196_argument" in
    --) p196_options_done=1 ;;
    --threads|--threads=*)
      printf "%s\n" "A competing compiler thread option is not admitted" >&2
      exit 64 ;;
    --version|--help|--githash|--short-version|--run|--stdin|--profile|--stats|--quiet|--deps|--src-deps|--deps-json|--exitOnPanic|--server|--worker|--json|--print-prefix|--print-libdir)
      ;;
    --o|--o=*|--i|--i=*|--timeout|--timeout=*|--c|--c=*|--bc|--bc=*|--features|--features=*)
      ;;
    --root|--memory|--trust|--tstack|--plugin|--load-dynlib|--error)
      p196_take_value=1 ;;
    --root=*|--memory=*|--trust=*|--tstack=*|--plugin=*|--load-dynlib=*|--error=*)
      ;;
    --*)
      printf "%s\n" "An abbreviated or unknown long compiler option is not admitted" >&2
      exit 64 ;;
    -?*)
      p196_short="${p196_argument:1}"
      while [[ -n "$p196_short" ]]; do
        p196_option="${p196_short:0:1}"
        p196_short="${p196_short:1}"
        case "$p196_option" in
          j)
            printf "%s\n" "A competing compiler thread option is not admitted" >&2
            exit 64 ;;
          P|d|q|g|v|V|h|r|a|e)
            ;;
          D|o|i|b|c|C|t|R|M|T|p|E|s)
            if [[ -z "$p196_short" ]]; then p196_take_value=1; fi
            p196_short="" ;;
          *)
            printf "%s\n" "An unknown short compiler option is not admitted" >&2
            exit 64 ;;
        esac
      done ;;
    *) ;;
  esac
done
if [[ "$p196_take_value" == 1 ]]; then
  printf "%s\n" "A compiler option is missing its argument" >&2
  exit 64
fi
""".encode("ascii")




def compiler_fixed_policy_guard_bytes():
    """Reject conflicting stack/async/warning options before the native compiler."""
    return r"""p196_fixed_check() {
  case "$1" in
    stack)
      if [[ "$2" != "65536" ]]; then
        printf "%s\n" "A competing compiler stack option is not admitted" >&2
        exit 64
      fi ;;
    define)
      case "$2" in
        Elab.async|Elab.async=*)
          if [[ "$2" != "Elab.async=false" ]]; then
            printf "%s\n" "A competing asynchronous elaboration option is not admitted" >&2
            exit 64
          fi ;;
        warningAsError|warningAsError=*)
          if [[ "$2" != "warningAsError=true" ]]; then
            printf "%s\n" "A competing warning policy option is not admitted" >&2
            exit 64
          fi ;;
      esac ;;
  esac
}
p196_fixed_take=""
p196_fixed_done=0
for p196_fixed_argument in "$@"; do
  if [[ -n "$p196_fixed_take" ]]; then
    p196_fixed_check "$p196_fixed_take" "$p196_fixed_argument"
    p196_fixed_take=""
    continue
  fi
  if [[ "$p196_fixed_done" == 1 ]]; then continue; fi
  case "$p196_fixed_argument" in
    --) p196_fixed_done=1 ;;
    --tstack) p196_fixed_take="stack" ;;
    --tstack=*) p196_fixed_check stack "${p196_fixed_argument#--tstack=}" ;;
    --root|--memory|--trust|--plugin|--load-dynlib|--error)
      p196_fixed_take="skip" ;;
    --*) ;;
    -?*)
      p196_fixed_short="${p196_fixed_argument:1}"
      while [[ -n "$p196_fixed_short" ]]; do
        p196_fixed_option="${p196_fixed_short:0:1}"
        p196_fixed_short="${p196_fixed_short:1}"
        case "$p196_fixed_option" in
          D|s)
            if [[ "$p196_fixed_option" == "D" ]]; then
              p196_fixed_kind="define"
            else
              p196_fixed_kind="stack"
            fi
            if [[ -z "$p196_fixed_short" ]]; then
              p196_fixed_take="$p196_fixed_kind"
            else
              p196_fixed_check "$p196_fixed_kind" "$p196_fixed_short"
            fi
            p196_fixed_short="" ;;
          o|i|b|c|C|t|R|M|T|p|E)
            if [[ -z "$p196_fixed_short" ]]; then p196_fixed_take="skip"; fi
            p196_fixed_short="" ;;
          *) ;;
        esac
      done ;;
    *) ;;
  esac
done
if [[ -n "$p196_fixed_take" ]]; then
  printf "%s\n" "A compiler policy option is missing its argument" >&2
  exit 64
fi
""".encode("ascii")


def compiler_wrapper_bytes(native):
    """Fixed compiler-only option; preserve every admitted caller argument."""
    original = wrapper_bytes(native)
    guard = compiler_argument_guard_bytes() + compiler_fixed_policy_guard_bytes()
    prefix = ("#!/usr/bin/env bash\n# " + WRAPPER_MARKER + "\n").encode()
    replacement = ("#!/usr/bin/env bash\n# " + COMPILER_WRAPPER_MARKER + "\n").encode()
    if not original.startswith(prefix) or original.count(b' "$@"\n') != 1:
        raise PreparationFailure("The original compiler wrapper recipe changed")
    return original.replace(prefix, replacement, 1).replace(
        b"exec /usr/bin/timeout ", guard + b"exec /usr/bin/timeout ", 1).replace(
        b' "$@"\n', b' -j1 -s65536 -DElab.async=false -DwarningAsError=true "$@"\n', 1)



def owned_children():
    rows = {}
    for item in Path("/proc").iterdir():
        if not item.name.isdecimal():
            continue
        try:
            text = (item / "stat").read_text("ascii")
            fields = text[text.rfind(")") + 2:].split()
            rows[int(item.name)] = {"ppid": int(fields[1]), "state": fields[0], "start": fields[19]}
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    owned, parents = set(), {PARENT_PID}
    while True:
        added = {pid for pid, row in rows.items() if row["ppid"] in parents and pid not in owned}
        if not added:
            break
        owned.update(added)
        parents.update(added)
    return {pid: rows[pid] for pid in owned}


def cleanup_owned():
    killed = []
    deadline = time.monotonic() + 5
    while True:
        for pid, row in owned_children().items():
            if row["state"] == "Z":
                continue
            try:
                fd = os.pidfd_open(pid)
                try:
                    observed = owned_children().get(pid)
                    if observed is not None and observed["start"] == row["start"]:
                        signal.pidfd_send_signal(fd, signal.SIGKILL)
                        killed.append({"pid": pid, "start": row["start"]})
                finally:
                    os.close(fd)
            except ProcessLookupError:
                pass
        while True:
            try:
                pid, _status = os.waitpid(-1, os.WNOHANG)
                if pid == 0:
                    break
            except ChildProcessError:
                break
        remaining = owned_children()
        if not remaining or time.monotonic() >= deadline:
            return {"killed": killed, "remaining": remaining}
        time.sleep(0.05)


def clean_environment(home, temporary, path):
    return {"PATH":str(path),"HOME":str(home),"LANG":"C.UTF-8","LC_ALL":"C.UTF-8",
            "TMPDIR":str(temporary),"PYTHONHASHSEED":"0","PYTHONDONTWRITEBYTECODE":"1",
            "GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null",
            "GIT_OPTIONAL_LOCKS":"0","GIT_NO_LAZY_FETCH":"1","GIT_TERMINAL_PROMPT":"0",
            "GIT_NO_REPLACE_OBJECTS":"1","LEAN_NUM_THREADS":"1"}

def limits(cpu=1200, address=8589934592):
    def apply():
        resource.setrlimit(resource.RLIMIT_AS, (address,address))
        resource.setrlimit(resource.RLIMIT_CPU, (cpu,cpu))
        resource.setrlimit(resource.RLIMIT_STACK, (67108864,67108864))
        resource.setrlimit(resource.RLIMIT_NOFILE, (256,256))
        resource.setrlimit(resource.RLIMIT_FSIZE, (2147483648,2147483648))
        resource.setrlimit(resource.RLIMIT_CORE, (0,0))
    return apply

def run(argv, cwd, env, directory, seconds, *, log_cap=16777216,
        cpu=1200, address=8589934592, forward=False, metadata=None):
    """Complete separate streams and exact argv; no retry or accepted prefix."""
    directory = Path(directory)
    directory.mkdir(mode=0o700, parents=False, exist_ok=False)
    need(not owned_children(), "A new phase cannot inherit owned descendants")
    need(type(seconds) in (int,float) and 0 < seconds <= LIMITS["job_wall"], "Finite phase wall")
    start = time.monotonic()
    record = {"schema":"p196.public-full.command.v1","status":"RUNNING","argv":list(argv),
              "cwd":str(Path(cwd).resolve()),"started_at":now(),"returncode":None,
              "wall_seconds":seconds,"cpu_seconds":cpu,"address_space_bytes":address,
              "complete_streams":False,"overflow":False,"interrupted_signal":None,"metadata":metadata}
    atomic(directory / "receipt.json", record, initial=True)
    streams, counts, process, selector = {}, {"stdout":0,"stderr":0}, None, selectors.DefaultSelector()
    handlers, interrupted = {}, {"signal":None}
    def handle(signum, frame):
        interrupted["signal"] = signum
    try:
        for name in counts:
            streams[name] = (directory / (name + ".log")).open("xb")
        for sig in (signal.SIGTERM,signal.SIGINT,signal.SIGHUP):
            handlers[sig] = signal.signal(sig, handle)
        process = subprocess.Popen(list(argv), cwd=cwd, env=env, stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True,
            preexec_fn=limits(cpu, address))
        for name, stream in (("stdout",process.stdout),("stderr",process.stderr)):
            os.set_blocking(stream.fileno(),False)
            selector.register(stream,selectors.EVENT_READ,name)
        exited = None
        while selector.get_map() or process.poll() is None:
            if interrupted["signal"] is not None:
                raise InterruptedError("Phase interrupted by signal")
            if time.monotonic() - start > seconds:
                raise TimeoutError("Exact phase wall budget exhausted")
            if process.poll() is not None:
                exited = exited or time.monotonic()
                if selector.get_map() and time.monotonic() - exited > 2:
                    raise ValueError("A descendant retained native output pipes")
            for key, mask in selector.select(0.05):
                block = os.read(key.fd,65536)
                if not block:
                    selector.unregister(key.fileobj)
                    key.fileobj.close()
                    continue
                counts[key.data] += len(block)
                streams[key.data].write(block)
                if sum(counts.values()) > log_cap:
                    record["overflow"] = True
                    raise ValueError("Complete command output exceeds exact bound")
                if forward:
                    target = 1 if key.data == "stdout" else 2
                    view = memoryview(block)
                    while view:
                        written = os.write(target,view)
                        view = view[written:]
        record["returncode"] = process.wait(timeout=5)
        record["complete_streams"] = True
        record["status"] = "PASSED" if record["returncode"] == 0 else "FAILED"
    except BaseException as error:
        record["error"] = {"type":type(error).__name__,"message":str(error)}
        record["status"] = "FAILED_OR_INCOMPLETE"
    finally:
        if process is not None:
            if process.poll() is None:
                try:
                    os.killpg(process.pid,signal.SIGKILL)
                except ProcessLookupError:
                    pass
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                record["status"] = "FAILED_OR_INCOMPLETE"
            record["returncode"] = process.returncode
        cleanup = cleanup_owned()
        record["cleanup"] = cleanup
        if cleanup["remaining"] or cleanup["killed"]:
            record["status"] = "FAILED_OR_INCOMPLETE"
        for key in list(selector.get_map().values()):
            selector.unregister(key.fileobj); key.fileobj.close()
        selector.close()
        for sig, handler in handlers.items():
            signal.signal(sig,handler)
        for stream in streams.values():
            stream.flush(); os.fsync(stream.fileno()); stream.close()
        record["interrupted_signal"] = interrupted["signal"]
        if interrupted["signal"] is not None:
            record["status"] = "FAILED_OR_INCOMPLETE"
        record["streams"] = {name:{"path":name+".log",**file_pin(directory/(name+".log"),log_cap+65536)}
                             for name in streams}
        record["finished_at"] = now()
        record["duration_seconds"] = round(time.monotonic()-start,6)
        atomic(directory/"receipt.json",record)
    return record

def successful(record):
    need(record.get("status") == "PASSED" and type(record.get("returncode")) is int
         and record["returncode"] == 0 and record.get("complete_streams") is True
         and record.get("overflow") is False and record.get("interrupted_signal") is None
         and record.get("cleanup") == {"killed":[],"remaining":{}}, "Complete zero command required")

def replay_object(repo, module, toolchain):
    need(isinstance(module,str) and MODULE.fullmatch(module), "Exact P196 module name")
    path = Path(repo)/"lean/.lake/build/lib/lean"/Path(*module.split("."))
    obj = file_pin(path.with_suffix(".olean"))
    trace_path = path.with_suffix(".trace")
    trace = file_pin(trace_path) if trace_path.exists() else None
    key = hashlib.sha256(toolchain.encode())
    with path.with_suffix(".olean").open("rb") as stream:
        for block in iter(lambda:stream.read(1048576),b""):
            key.update(block)
    if trace is not None:
        with trace_path.open("rb") as stream:
            for block in iter(lambda:stream.read(1048576),b""):
                key.update(block)
    need(file_pin(path.with_suffix(".olean")) == obj
         and (file_pin(trace_path) if trace_path.exists() else None) == trace, "Replay object changed")
    return {"module":module,"olean":obj,"trace":trace,"replay_key":key.hexdigest()}

def audit_arguments(row, root, supplied):
    expected = [token.replace("$ROOT/",str(root)+"/") for token in row["command"][3:]]
    need(list(supplied) == expected, "Exact sealed literal-audit caller arguments")
    # Drop only exact duplicates of the four fixed flags before restoring the
    # unchanged complete policy prefix. All other arguments remain in order.
    retained = [arg for arg in expected if arg not in FIXED_FLAGS]
    return FIXED_FLAGS + retained

def observe_axioms(raw, endpoints):
    text = raw.decode("utf-8",errors="strict").replace("\n "," ")
    need(not re.search(r"\b(?:warning|error):",text,re.I), "Audit warning or error")
    rows = list(AXIOMS.finditer(text))
    need(len(rows) == len(endpoints) and {m[1] for m in rows} == set(endpoints),
         "Complete exact literal-audit endpoints")
    result = {}
    for row in rows:
        values = [a.strip() for a in (row[2] or "").split(",") if a.strip()]
        need(set(values) <= ALLOWED_AXIOMS, "Nonstandard axiom")
        result[row[1]] = values
    return result
