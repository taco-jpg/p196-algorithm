"""Fixed Cycle/ThirdExceptionalPairs/FourthTwoStateExclusion hosted gate.

The ordered 6/8/1 endpoints share one 1200-second native-stage deadline, one
CPU, and a 3 GiB per-process address-space ceiling. No dependency build/replay,
retry, canonical registration, or execution on import is permitted.
"""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import argparse
import copy
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
REPOSITORY = "taco-jpg/p196-algorithm"


def now():
    return datetime.now(timezone.utc).isoformat()


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def check(path, expected):
    if digest(path) != expected:
        raise RuntimeError("Pinned byte mismatch: " + str(path))


def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


def relative(name):
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts or "\\" in name or not path.parts:
        raise RuntimeError("Invalid relative path")
    return path


def transfer(stream, target, expected, maximum):
    target = Path(target)
    target.parent.mkdir(parents=True, exist_ok=True)
    count = 0
    with stream, target.open("xb") as output:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            count += len(block)
            if count > maximum:
                raise RuntimeError("Input exceeded its declared size cap")
            output.write(block)
    check(target, expected)
    return target


def copy_exact(source, target, expected):
    check(source, expected)
    return transfer(Path(source).open("rb"), target, expected, Path(source).stat().st_size)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


class Inputs:
    def __init__(self, config, checkout, directory, token):
        self.config, self.checkout, self.directory, self.token = config, checkout, directory, token
        self.cache, self.records = {}, []
        directory.mkdir(exist_ok=False)
        self.opener = urllib.request.build_opener(NoRedirect())

    def api(self, suffix, accept="application/vnd.github+json"):
        request = urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + "/" + suffix,
            headers={"Authorization": "Bearer " + self.token, "Accept": accept,
                     "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-pinned-gate"})
        try:
            return self.opener.open(request, timeout=60)
        except urllib.error.HTTPError as exc:
            if exc.code not in (301, 302, 303, 307, 308):
                raise RuntimeError("GitHub read failed, HTTP " + str(exc.code)) from None
            location = exc.headers.get("Location", "")
            parsed = urllib.parse.urlsplit(location)
            if parsed.scheme != "https" or not parsed.hostname or parsed.username or parsed.password:
                raise RuntimeError("Invalid artifact redirect") from None
            # A new anonymous request avoids forwarding the GitHub token.
            # Never record the signed redirect URL or authentication headers.
            try:
                return urllib.request.urlopen(location, timeout=60)
            except (urllib.error.URLError, TimeoutError):
                raise RuntimeError("Anonymous artifact transfer failed") from None
        except (urllib.error.URLError, TimeoutError):
            raise RuntimeError("GitHub read failed before receiving bytes") from None

    def fetch(self, spec, target, expected, maximum):
        kind = spec["kind"]
        if kind == "carrier_file":
            result = copy_exact(self.checkout / relative(spec["path"]), target, expected)
        elif kind == "repository_file":
            if not re.fullmatch(r"[0-9a-f]{40}", spec["commit"]):
                raise RuntimeError("Repository input is not an immutable commit")
            suffix = "contents/" + urllib.parse.quote(str(relative(spec["path"])), safe="/")
            result = transfer(self.api(suffix + "?ref=" + spec["commit"], "application/vnd.github.raw+json"),
                              target, expected, maximum)
        elif kind == "artifact":
            identifier = spec["artifact_id"]
            if not isinstance(identifier, int):
                raise RuntimeError("Artifact ID must be an integer")
            with self.api("actions/artifacts/" + str(identifier)) as stream:
                meta = json.load(stream)
            run = meta.get("workflow_run", {})
            if meta.get("id") != identifier or meta.get("expired") is not False:
                raise RuntimeError("Pinned artifact is missing or expired")
            if run.get("id") != spec["run_id"] or run.get("head_sha") != spec["source_commit"]:
                raise RuntimeError("Artifact run/source identity changed")
            if meta.get("digest") not in (None, "sha256:" + expected):
                raise RuntimeError("Artifact digest metadata changed")
            result = transfer(self.api("actions/artifacts/" + str(identifier) + "/zip"), target, expected, maximum)
        else:
            raise RuntimeError("Unknown download provider")
        self.records.append({"provider": spec, "sha256": expected, "bytes": result.stat().st_size})
        return result

    def archive(self, key):
        if key not in self.cache:
            spec = self.config["archives"][key]
            path = self.directory / (key + (".zip" if spec["format"] == "zip" else ".tar.gz"))
            self.fetch(spec, path, spec["sha256"], spec["download_limit_bytes"])
            self.cache[key] = path
        return self.cache[key]

    def member(self, key, name, target, expected, maximum):
        relative(name)
        path = self.archive(key)
        if self.config["archives"][key]["format"] == "zip":
            with zipfile.ZipFile(path) as archive:
                names = archive.namelist()
                if len(set(names)) != len(names):
                    raise RuntimeError("Duplicate archive member")
                info = archive.getinfo(name)
                if info.is_dir() or stat.S_ISLNK(info.external_attr >> 16) or info.file_size > maximum:
                    raise RuntimeError("Invalid selected ZIP member")
                return transfer(archive.open(info), target, expected, maximum)
        with tarfile.open(path, "r:gz") as archive:
            members = archive.getmembers()
            names = [item.name for item in members]
            if len(set(names)) != len(names):
                raise RuntimeError("Duplicate archive member")
            info = archive.getmember(name)
            if not info.isfile() or info.size > maximum:
                raise RuntimeError("Invalid selected tar member")
            return transfer(archive.extractfile(info), target, expected, maximum)

    def materialize(self, provider, target, expected, maximum):
        if provider["kind"] == "archive_member":
            return self.member(provider["archive"], provider["member"], target, expected, maximum)
        return self.fetch(provider, target, expected, maximum)


def restore_runtime(inputs, work):
    spec = inputs.config["runtime"]
    manifest_path = inputs.member(spec["archive"], spec["manifest_member"], work / "runtime_manifest.json",
                                  spec["manifest_sha256"], 8 * 1024 ** 2)
    manifest = json.loads(manifest_path.read_text())
    if manifest["checker_commit"] != spec["checker_commit"]:
        raise RuntimeError("Official checker source identity changed")
    if manifest["p196_compilations"] != 0 or manifest["p196_replays"] != 0:
        raise RuntimeError("Runtime export provenance has unexpected mathematical scope")
    tar_path = inputs.member(spec["archive"], spec["tar_member"], work / "runtime.tar.gz",
                             spec["tar_sha256"], 700 * 1024 ** 2)
    destination = work / "runtime-extraction"
    destination.mkdir(exist_ok=False)
    with tarfile.open(tar_path, "r:gz") as archive:
        def permitted():
            for item in archive:
                path = relative(item.name)
                if path.parts[0] != "runtime" or not (item.isfile() or item.isdir() or item.issym()):
                    raise RuntimeError("Unexpected runtime tar member")
                yield item
        archive.extractall(destination, members=permitted(), filter="data")
    checked = 0
    for item in manifest["files"]:
        path = destination / relative(item["path"])
        if item["type"] == "file":
            if path.is_symlink() or not path.is_file() or path.stat().st_size != item["bytes"]:
                raise RuntimeError("Runtime file shape changed")
            check(path, item["sha256"])
            checked += 1
        elif item["type"] == "symlink":
            if not path.is_symlink() or os.readlink(path) != item["target"]:
                raise RuntimeError("Runtime symlink changed")
            path.resolve().relative_to(destination)
        elif item["type"] != "directory" or not path.is_dir() or path.is_symlink():
            raise RuntimeError("Runtime directory changed")
    if checked != spec["regular_file_count"]:
        raise RuntimeError("Runtime inventory changed")
    return destination


# Exact RunCompletion-only control; portable restoration above comes unchanged
# from researcher11 controller34e0a05e at commit13d960517e90bd99a5a082084a7a17caba280d4c.
import math
import resource
import signal
import time

FLAGS = ['-j1', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def describe(path):
    path = Path(path)
    return {'sha256': digest(path), 'bytes': path.stat().st_size} if path.is_file() else None



FIXED_BRANCH = 'research/serotine2-transparent-cycle-widths-verify-20261224'
FIXED_PARENTS = ['4a3e80ffd718b08f02ca30964b02c2089a559458']
FIXED_CHANGED_PATHS = ['.github/workflows/research-serotine2-transparent-cycle-widths-verify.yml',
 'research/checkpoints/serotine2-transparent-cycle-widths-verify-20261224/hosted_verify_three.py',
 'research/checkpoints/serotine2-transparent-cycle-widths-verify-20261224/hosted-config.json.txt',
 'research/checkpoints/serotine2-transparent-cycle-widths-verify-20261224/sealed-inputs.zip',
 'research/checkpoints/serotine2-transparent-cycle-widths-verify-20261224/input-manifest.json.txt',
 'research/checkpoints/serotine2-transparent-cycle-widths-verify-20261224/README.md',
 'research/checkpoints/serotine2-transparent-cycle-widths-verify-20261224/controller-review.json']
FIXED_TARGETS = [{'audit_path': 'AuditCycle.lean',
  'audit_sha256': '1924e53f8183541d243e44c6380c0491d453d0de079961213d251af5c2c258c9',
  'endpoint_count': 6,
  'endpoints': ['NeutralNineCap.TransparentFourthScc.pair_preimage_separation',
                'NeutralNineCap.TransparentFourthScc.sccCheck_regular',
                'NeutralNineCap.TransparentFourthScc.sccCheck_special10',
                'NeutralNineCap.TransparentFourthScc.checked_scc_local',
                'NeutralNineCap.TransparentFourthScc.scc_rank_edge',
                'NeutralNineCap.TransparentFourthScc.cycle_fourth_rank_and_recurrent'],
  'module': 'P196.NeutralNineCap.TransparentFourthSccCycle',
  'namespace': 'NeutralNineCap.TransparentFourthScc',
  'object_path': 'P196/NeutralNineCap/TransparentFourthSccCycle.olean',
  'source_path': 'P196/NeutralNineCap/TransparentFourthSccCycle.lean',
  'source_sha256': 'da0bcb70674ea3f824c21977e84ec608ebc4c23f8963857a321d81c18289953c'},
 {'audit_path': 'AuditThirdExceptional.lean',
  'audit_sha256': 'd446665dbe6c42db39c2b581fd012ef97ccb6a03ecf018520d3b62e4659e99ad',
  'endpoint_count': 8,
  'endpoints': ['NeutralNineCap.TransparentThirdExceptionalPairs.pair_exceptional_inverse',
                'NeutralNineCap.TransparentThirdExceptionalPairs.exceptional_target_cases',
                'NeutralNineCap.TransparentThirdExceptionalPairs.cycle_third_pair_transition',
                'NeutralNineCap.TransparentThirdExceptionalPairs.cycle_exceptional_target_cases',
                'NeutralNineCap.TransparentThirdExceptionalPairs.cycle_exceptional_pair_dichotomy',
                'NeutralNineCap.TransparentThirdExceptionalPairs.cycle_exceptional_pair_alternation',
                'NeutralNineCap.TransparentThirdExceptionalPairs.width_three_exceptional_exit',
                'NeutralNineCap.TransparentThirdExceptionalPairs.cycle_width_three_nonexceptional'],
  'module': 'P196.NeutralNineCap.TransparentThirdExceptionalPairs',
  'namespace': 'NeutralNineCap.TransparentThirdExceptionalPairs',
  'object_path': 'P196/NeutralNineCap/TransparentThirdExceptionalPairs.olean',
  'source_path': 'P196/NeutralNineCap/TransparentThirdExceptionalPairs.lean',
  'source_sha256': '904fedcdbda031386aa9a93476a8a3012e48f7ba8c56f3594af0af7c3b8dcdda'},
 {'audit_path': 'AuditFourthTwoState.lean',
  'audit_sha256': '5becd82d8b3a24ccaa5135b8bd82b9c86082ea3d0ce9de652520427648b42569',
  'endpoint_count': 1,
  'endpoints': ['NeutralNineCap.TransparentFourthTwoStateExclusion.no_width_four_two_state_cycle'],
  'module': 'P196.NeutralNineCap.TransparentFourthTwoStateExclusion',
  'namespace': 'NeutralNineCap.TransparentFourthTwoStateExclusion',
  'object_path': 'P196/NeutralNineCap/TransparentFourthTwoStateExclusion.olean',
  'source_path': 'P196/NeutralNineCap/TransparentFourthTwoStateExclusion.lean',
  'source_sha256': 'c5c2de59964ceed86c3b8eaed159ed60f58d1536a9d765692ed5ac31385e8cf5'}]

def materialize_sealed(config, checkout, work, export):
    item = config['sealed_input']
    carrier = checkout / relative(item['path'])
    copy_exact(carrier, export / 'sealed-inputs.zip', item['sha256'])
    sealed = export / 'sealed-inputs'
    sealed.mkdir(exist_ok=False)
    expected = item['files']
    with zipfile.ZipFile(carrier) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)) and set(names) == set(expected), 'Sealed archive membership changed')
        for name in sorted(expected):
            info = archive.getinfo(name)
            require(not info.is_dir() and not stat.S_ISLNK(info.external_attr >> 16), 'Nonregular sealed input')
            spec = expected[name]
            require(info.file_size == spec['bytes'], 'Sealed input size changed')
            transfer(archive.open(info), sealed / relative(name), spec['sha256'], spec['bytes'])
    overlay = work / 'lean'
    overlay.mkdir(exist_ok=False)
    relocation = []
    for name, spec in expected.items():
        if spec['role'] in ('dependency-source', 'dependency-object', 'target-source', 'audit-source'):
            destination = overlay / relative(spec['overlay_path'])
            copy_exact(sealed / relative(name), destination, spec['sha256'])
            destination.chmod(0o444)
            relocation.append({'archive_member': name, 'original_path': spec['original_path'],
                               'relocated_path': str(destination), 'sha256': spec['sha256']})
    for role, count in [('dependency-source', 44), ('dependency-object', 44), ('target-source', 3), ('audit-source', 3)]:
        require(sum(x['role'] == role for x in expected.values()) == count, 'Sealed input role count changed')
    adapter = json.loads((sealed / 'provenance/audits/AUDIT_MANIFEST.json').read_text())
    by_module = {row['module']: row for row in adapter['audits']}
    require(len(by_module) == 3, 'Adapter manifest scope changed')
    for target in FIXED_TARGETS:
        require(not (overlay / relative(target['object_path'])).exists(), 'Target object existed before compile')
        audit_text = (overlay / relative(target['audit_path'])).read_text()
        source_text = (overlay / relative(target['source_path'])).read_text()
        names = target['endpoints']
        require(len(names) == len(set(names)) == target['endpoint_count'], 'Endpoint scope changed')
        require(re.findall(r'^#check (\S+)', audit_text, re.MULTILINE) == names, 'Imported type scope changed')
        require(re.findall(r'^#print axioms (\S+)', audit_text, re.MULTILINE) == names, 'Imported axiom scope changed')
        require(len(re.findall(r'^example\b', audit_text, re.MULTILINE)) == len(names), 'Explicit type example missing')
        require(re.findall(r':=\s*@([\w.]+)', audit_text) == names, 'Explicit imported type application changed')
        source_names = [name if name.startswith(target['namespace'] + '.') else target['namespace'] + '.' + name
                        for name in re.findall(r'^#print axioms (\S+)', source_text, re.MULTILINE)]
        require(source_names == names, 'Source axiom inventory changed')
        row = by_module[target['module']]
        require(row['audit_sha256'] == target['audit_sha256'] and row['source']['sha256'] == target['source_sha256']
                and row['source_print_order'] == names, 'Header adapter manifest binding changed')
        for entry in row['endpoints']:
            require(entry['audit_example_header'] + ' := ' + entry['proof_application'] in audit_text,
                    'Exact public header or ordered binder application changed')
    save(export / 'relocation.json', relocation)
    return overlay


def axioms_from_log(log, expected):
    data = log.read_text(encoding='utf-8', errors='strict')
    rows = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", data, re.MULTILINE)
    rows += [(name, '') for name in re.findall(r"^'([^']+)' does not depend on any axioms\s*$", data, re.MULTILINE)]
    names = [name for name, _ in rows]
    require(len(names) == len(set(names)) == len(expected) and set(names) == set(expected),
            'Missing, duplicated, or unexpected endpoint axiom output')
    result = {}
    for name, raw in rows:
        axioms = [x.strip() for x in raw.split(',') if x.strip()]
        require(set(axioms) <= ALLOWED_AXIOMS, 'Unapproved axiom in target endpoint')
        result[name] = axioms
    require('sorryAx' not in data, 'sorryAx occurred in native output')
    return result


def source_inventory(config, overlay, runtime):
    rows = {}
    for module, spec in config['dependencies'].items():
        rows[module] = {}
        for extension in ('lean', 'olean'):
            path = overlay / (module.replace('.', '/') + '.' + extension)
            check(path, spec[extension])
            rows[module][extension] = describe(path)
    for target in FIXED_TARGETS:
        for key in ('source_path', 'audit_path'):
            check(overlay / relative(target[key]), target[key.replace('_path', '_sha256')])
    for spec in config['runtime_files'].values():
        check(runtime / relative(spec['path']), spec['sha256'])
    return rows


def execute_target(config, overlay, runtime, export, start, deadline, selected_cpu):
    source = overlay / relative(config['target']['source_path'])
    obj = overlay / relative(config['target']['object_path'])
    audit = overlay / relative(config['target']['audit_path'])
    lean = runtime / relative(config['runtime']['lean_path'])
    checker = runtime / relative(config['runtime']['checker_path'])
    env = os.environ.copy()
    for key in list(env):
        if any(x in key.upper() for x in ('TOKEN', 'SECRET', 'PASSWORD')):
            env.pop(key)
    env.update(LEAN_PATH=str(overlay) + ':' + str(runtime / 'runtime/toolchain/lib/lean'),
               LEAN_SYSROOT=str(runtime / 'runtime/toolchain'), LEAN_NUM_THREADS='1', KERNEL_REPLAY_JOBS='1')
    env['PATH'] = str(lean.parent) + ':' + env.get('PATH', '')
    commands = [('compile', [str(lean)] + FLAGS + ['-o', str(obj), str(source)]),
                ('replay', [str(checker), '-v', config['target']['module']]),
                ('audit', [str(lean)] + FLAGS + [str(audit)])]
    save(export / 'native-commands.json', {'commands': commands, 'cwd': str(overlay),
         'environment': {k: env[k] for k in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_NUM_THREADS', 'KERNEL_REPLAY_JOBS')},
         'aggregate_wall_seconds': 1200, 'per_process_address_space_bytes': 3 * 1024**3,
         'cpu_limit': 'ceiling of remaining aggregate wall seconds', 'maximum_parallel_native_children': 1, 'selected_cpu': selected_cpu})
    compiled = None
    summary = {'status': 'failed', 'started_at_utc': now(), 'started_unix': time.time(), 'stages': [], 'errors': [], 'native_processes_started': 0}
    try:
        for stage, command in commands:
            stage_dir = export / 'stages' / stage
            stage_dir.mkdir(parents=True, exist_ok=False)
            rec = {'stage': stage, 'status': 'failed', 'command': command, 'started_at_utc': now(), 'errors': [],
                   'source_sha256_before': digest(source), 'audit_sha256_before': digest(audit),
                   'object_before': describe(obj), 'address_space_limit_bytes': 3 * 1024**3,
                   'aggregate_wall_budget_seconds': 1200, 'started_unix': time.time(),
                   'selected_cpu': selected_cpu, 'child_started': False, 'child_reaped': False, 'exit_code': None}
            log = stage_dir / 'raw.log'
            proc = None
            usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
            try:
                rec['dependencies_before'] = source_inventory(config, overlay, runtime)
                require(not obj.is_symlink() and obj.resolve().is_relative_to(overlay.resolve()),
                        'Target object path is not a regular contained overlay path')
                if stage != 'compile':
                    require(obj.is_file(), 'Replay or audit target object is not a regular file')
                require(stage == 'compile' and not obj.exists() or stage != 'compile' and describe(obj) == compiled,
                        'Same-object binding failed before native stage')
                require(shutil.disk_usage(export).free >= 64 * 1024**2, 'Output filesystem has less than 64 MiB free')
                remaining = deadline - time.monotonic()
                require(remaining > 0, 'Aggregate wall budget exhausted before stage')
                rec['remaining_wall_seconds_before'] = remaining
                cpu_seconds = max(1, math.ceil(remaining))
                rec['cpu_limit_seconds'] = cpu_seconds
                save(stage_dir / 'command.json', {'command': command, 'cwd': str(overlay),
                     'source': describe(source), 'audit': describe(audit), 'object_before': describe(obj),
                     'dependencies': rec['dependencies_before']})
                with log.open('xb') as stream:
                    prior_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
                    try:
                        def limits():
                            if time.monotonic() >= deadline:
                                os._exit(124)
                            resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
                            resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds))
                            os.sched_setaffinity(0, {selected_cpu})
                            signal.pthread_sigmask(signal.SIG_SETMASK, prior_mask)
                            if time.monotonic() >= deadline:
                                os._exit(124)
                        require(time.monotonic() < deadline, 'Aggregate deadline reached before child creation')
                        rec.update(native_started_at_utc=now(), native_started_unix=time.time())
                        proc = subprocess.Popen(command, cwd=overlay, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                                start_new_session=True, preexec_fn=limits)
                        rec.update(child_started=True, pid=proc.pid)
                        summary['native_processes_started'] += 1
                    finally:
                        signal.pthread_sigmask(signal.SIG_SETMASK, prior_mask)
                    try:
                        rec['exit_code'] = proc.wait(timeout=max(0, deadline - time.monotonic()))
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        rec['exit_code'] = 'aggregate_timeout'
                        proc.wait(timeout=5)
                    rec.update(child_reaped=proc.returncode is not None, observed_child_returncode=proc.returncode,
                               native_ended_at_utc=now(), native_ended_unix=time.time())
                require(rec['exit_code'] == 0, 'Native stage did not exit successfully')
                rec['dependencies_after'] = source_inventory(config, overlay, runtime)
                require(rec['dependencies_before'] == rec['dependencies_after'], 'Dependency bytes changed during stage')
                require(obj.is_file() and not obj.is_symlink() and obj.resolve().is_relative_to(overlay.resolve()),
                        'Compiled target object is not a regular contained overlay file')
                rec['object_after'] = describe(obj)
                require(rec['object_after'] is not None and rec['object_after']['bytes'] > 0, 'Target object is missing or empty')
                if stage == 'compile':
                    compiled = rec['object_after']
                    rec['endpoint_axioms'] = axioms_from_log(log, config['target']['endpoints'])
                    copy_exact(obj, export / 'compiled' / relative(config['target']['object_path']), compiled['sha256'])
                else:
                    require(rec['object_after'] == compiled, 'Target object changed during replay or imported audit')
                    if stage == 'audit':
                        rec['endpoint_axioms'] = axioms_from_log(log, config['target']['endpoints'])
                require(time.monotonic() <= deadline, 'Aggregate wall budget exceeded during finalization')
                rec['status'] = 'passed'
            except BaseException as exc:
                rec['errors'].append(type(exc).__name__ + ': ' + str(exc))
                if isinstance(exc, KeyboardInterrupt):
                    rec['failure_kind'] = 'OPERATOR_OR_HOST_INTERRUPTION'
            finally:
                try:
                    if proc is not None and proc.poll() is None:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait(timeout=5)
                except BaseException as exc:
                    rec['errors'].append('Process cleanup failed: ' + str(exc))
                    rec['status'] = 'failed'
                if proc is not None:
                    rec.update(child_reaped=proc.returncode is not None, observed_child_returncode=proc.returncode)
                    if rec['child_reaped'] and 'native_ended_unix' not in rec:
                        rec.update(native_ended_at_utc=now(), native_ended_unix=time.time())
                usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
                rec.update(finished_at_utc=now(), ended_unix=time.time(),
                           child_user_cpu_seconds=usage_after.ru_utime - usage_before.ru_utime,
                           child_system_cpu_seconds=usage_after.ru_stime - usage_before.ru_stime,
                           aggregate_elapsed_seconds=time.monotonic() - start,
                           source_after=describe(source), audit_after=describe(audit),
                           object_final=describe(obj), raw_log=describe(log),
                           peak_child_rss_upper_bound_kib=usage_after.ru_maxrss)
                save(stage_dir / 'receipt.json', rec)
                summary['stages'].append({'stage': stage, 'status': rec['status'], 'receipt': describe(stage_dir / 'receipt.json')})
            require(rec['status'] == 'passed' and rec['errors'] == [] and rec['child_reaped'], 'Stopped after failed ' + stage + ' stage')
        require(time.monotonic() <= deadline, 'Aggregate wall deadline exceeded')
        summary['status'] = 'passed'
        summary['compiled_and_replayed_object'] = compiled
        summary['endpoint_count'] = len(config['target']['endpoints'])
    except BaseException as exc:
        summary['errors'].append(str(exc))
    finally:
        summary.update(finished_at_utc=now(), ended_unix=time.time(), aggregate_elapsed_seconds=time.monotonic() - start,
                       source_sha256=config['target']['source_sha256'], dependency_rebuilds=0, dependency_replays=0)
        if obj.is_file() and not (export / 'compiled' / relative(config['target']['object_path'])).exists():
            copy_exact(obj, export / 'partial' / relative(config['target']['object_path']), digest(obj))
        save(export / 'native-summary.json', summary)
    return summary


def validate_fixed_scope(config):
    require(config['branch'] == FIXED_BRANCH and config['ordered_parents'] == FIXED_PARENTS,
            'The finite branch or ordered parent changed')
    require(config['allowed_changed_paths'] == FIXED_CHANGED_PATHS, 'The reviewed carrier paths changed')
    require(config['targets'] == FIXED_TARGETS and len(config['dependencies']) == 44,
            'The fixed three targets or accepted import closure changed')
    policy = config['policy']
    require(policy['aggregate_native_wall_seconds'] == 1200 and
            policy['address_space_bytes_per_native_process'] == 3 * 1024**3 and
            policy['workers'] == policy['cpu_affinity_count'] == 1 and
            policy['dependency_compilations'] == policy['dependency_replays'] == policy['lake_invocations'] == 0 and
            policy['automatic_native_retries'] is False and policy['canonical_registration'] is False,
            'The reviewed limits or acceptance scope changed')


def verify_controller_review(config, checkout, config_sha256, export):
    manifest_path = checkout / relative(config['input_manifest']['path'])
    check(manifest_path, config['input_manifest']['sha256'])
    manifest = json.loads(manifest_path.read_text())
    require(manifest['files'] == config['sealed_input']['files'] and
            manifest['sealed_input_sha256'] == config['sealed_input']['sha256'],
            'Input manifest disagrees with the configuration')
    review_path = checkout / relative(config['controller_review_path'])
    review = json.loads(review_path.read_text())
    require(str(review['status']).startswith('PASS') and review['native_executions'] == 0 and
            review['target_module_count'] == 3 and review['endpoint_count'] == 15,
            'Independent controller source review is missing or has the wrong scope')
    for key, actual in [('controller_sha256', digest(Path(__file__))), ('config_sha256', config_sha256),
                       ('sealed_input_sha256', config['sealed_input']['sha256']),
                       ('input_manifest_sha256', config['input_manifest']['sha256'])]:
        require(review[key] == actual, 'Independent source review hash binding changed: ' + key)
    copy_exact(review_path, export / 'controller-review.json', digest(review_path))
    copy_exact(manifest_path, export / 'input-manifest.json.txt', config['input_manifest']['sha256'])


def verify_import_closure(config, overlay):
    actual = {}
    for module in list(config['dependencies']) + [target['module'] for target in FIXED_TARGETS]:
        source = overlay / (module.replace('.', '/') + '.lean')
        imports = [word for line in source.read_text().splitlines() if line.startswith('import ')
                   for word in line.split('--', 1)[0].split()[1:]]
        require(imports == config['imports'][module], 'Direct import text changed: ' + module)
        actual[module] = imports
    reached, standard = set(), set()
    def visit(module):
        for dependency in actual[module]:
            if dependency in config['dependencies']:
                if dependency not in reached:
                    reached.add(dependency)
                    visit(dependency)
            else:
                require(dependency in ('Init', 'Std', 'Lean.PrivateName'), 'Unexpected or target-to-target import')
                standard.add(dependency)
    for target in FIXED_TARGETS:
        visit(target['module'])
    require(reached == set(config['dependencies']), 'Missing or unused project dependency')
    return {'project_dependency_count': len(reached), 'runtime_imports': sorted(standard),
            'direct_imports': actual, 'accepted_dependency_rebuilds': 0, 'accepted_dependency_replays': 0}


def execute_stages(config, overlay, runtime, export):
    # The deadline is created once for the complete fixed sequence. Target
    # receipts and all intervening identity checks consume the same budget.
    start = time.monotonic()
    deadline = start + 1200
    permitted = sorted(os.sched_getaffinity(0))
    require(bool(permitted), 'No CPU is permitted for this one-worker gate')
    selected_cpu = permitted[0]
    summary = {'status': 'failed', 'started_at_utc': now(), 'started_unix': time.time(),
               'targets': [], 'fully_passed_targets': [], 'accepted_endpoint_count': 0,
               'native_processes_started': 0, 'errors': [], 'target_module_count': 3, 'endpoint_count': 15,
               'aggregate_native_wall_seconds': 1200, 'selected_cpu': selected_cpu, 'permitted_cpus': permitted,
               'canonical_repository_gate': False, 'P196_decided': False}
    completed_objects = {}
    try:
        for target in FIXED_TARGETS:
            require(time.monotonic() < deadline, 'Aggregate native budget exhausted before next target')
            for module, pin in completed_objects.items():
                require(describe(overlay / (module.replace('.', '/') + '.olean')) == pin,
                        'An earlier completed target object changed')
            target_export = export / 'targets' / target['module']
            target_export.mkdir(parents=True, exist_ok=False)
            target_config = dict(config)
            target_config['target'] = target
            # An evidence-finalization error can make the actual launch count
            # unavailable. Preserve unknown instead of claiming zero new work.
            previous_count = summary['native_processes_started']
            summary['native_processes_started'] = None
            result = execute_target(target_config, overlay, runtime, target_export, start, deadline, selected_cpu)
            summary['native_processes_started'] = previous_count + result['native_processes_started']
            summary['targets'].append({'module': target['module'], 'status': result['status'],
                                      'native_summary': describe(target_export / 'native-summary.json')})
            require(result['status'] == 'passed' and result['errors'] == [] and result['native_processes_started'] == 3,
                    'Stopped after failed target ' + target['module'])
            pin = result['compiled_and_replayed_object']
            completed_objects[target['module']] = pin
            summary['fully_passed_targets'].append({'module': target['module'],
                'source_sha256': target['source_sha256'], 'audit_sha256': target['audit_sha256'],
                'compiled_replayed_audited_object': pin, 'endpoint_count': target['endpoint_count'],
                'endpoints': target['endpoints']})
            summary['accepted_endpoint_count'] += target['endpoint_count']
        for module, pin in completed_objects.items():
            require(describe(overlay / (module.replace('.', '/') + '.olean')) == pin,
                    'A completed target object changed before bundle finalization')
        require(time.monotonic() <= deadline and summary['accepted_endpoint_count'] == 15,
                'Aggregate deadline or exact endpoint acceptance condition failed')
        summary['status'] = 'passed'
    except BaseException as exc:
        summary['errors'].append(type(exc).__name__ + ': ' + str(exc))
    finally:
        summary.update(finished_at_utc=now(), ended_unix=time.time(), aggregate_elapsed_seconds=time.monotonic() - start,
                       dependency_rebuilds=0, dependency_replays=0, lake_invocations=0)
        save(export / 'native-summary.json', summary)
    return summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--attempt', required=True)
    parser.add_argument('--allocation', required=True)
    parser.add_argument('--config-sha256', required=True)
    args = parser.parse_args()
    require(args.execute, 'Execution flag required; this controller has no implicit execution mode')
    require(os.environ.get('GITHUB_ACTIONS') == 'true' and os.environ.get('GITHUB_REPOSITORY') == REPOSITORY,
            'Only the dedicated GitHub Actions environment is authorized')
    require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and os.environ.get('GITHUB_EVENT_NAME') == 'push',
            'Automatic retries and non-push dispatches are disabled')
    run_id = os.environ['GITHUB_RUN_ID']
    require(args.attempt == 'github-' + run_id + '-1' and args.allocation == 'github-actions:' + run_id + ':1',
            'Attempt or allocation does not match the actual hosted run')
    config_path = HERE / 'hosted-config.json.txt'
    check(config_path, args.config_sha256)
    config = json.loads(config_path.read_text())
    validate_fixed_scope(config)
    checkout = Path(os.environ['GITHUB_WORKSPACE']).resolve()
    require(os.environ['GITHUB_REF'] == 'refs/heads/' + config['branch'], 'Wrong isolated branch')
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=checkout, text=True).strip()
    parents = subprocess.check_output(['git', 'show', '-s', '--format=%P', 'HEAD'], cwd=checkout, text=True).strip().split()
    require(head == os.environ['GITHUB_SHA'] and parents == config['ordered_parents'], 'Carrier commit or ancestry changed')
    changed = subprocess.check_output(['git', 'diff', '--name-only', config['ordered_parents'][0], 'HEAD'],
                                      cwd=checkout, text=True).splitlines()
    require(set(changed) == set(config['allowed_changed_paths']), 'Carrier delta exceeds the reviewed payload')
    work = Path(os.environ['RUNNER_TEMP']) / 'p196-r2-three-targets'
    work.mkdir(exist_ok=True)
    export = work / 'export'
    export.mkdir(exist_ok=True)
    require(not (work / 'attempt.lock').exists(), 'This work directory already contains an attempted execution')
    with (work / 'attempt.lock').open('x') as lock:
        lock.write(args.allocation + '\n')
    receipt = {'schema': 'p196-r2-three-targets-hosted-v1', 'status': 'failed', 'errors': [],
               'carrier_commit': head, 'ordered_parents': parents, 'run_id': run_id, 'run_attempt': 1,
               'attempt': args.attempt, 'allocation': args.allocation, 'started_at_utc': now(),
               'native_scope': 'Fixed ordered Cycle6/ThirdExceptional8/FourthTwoState1: strict compile, same-object official replay, explicit imported type and axiom audit for each',
               'dependency_rebuilds': 0, 'dependency_replays': 0, 'native_processes_started': 0}
    inputs = None
    old_sigterm = None
    try:
        verify_controller_review(config, checkout, args.config_sha256, export)
        overlay = materialize_sealed(config, checkout, work, export)
        closure = verify_import_closure(config, overlay)
        inputs = Inputs(config, checkout, work / 'downloads', os.environ['GITHUB_TOKEN'])
        runtime = restore_runtime(inputs, work)
        source_inventory(config, overlay, runtime)
        copy_exact(work / 'runtime_manifest.json', export / 'runtime_manifest.json', config['runtime']['manifest_sha256'])
        save(export / 'preflight.json', {'status': 'passed', 'carrier_commit': head, 'ordered_parents': parents,
             'targets': [{'module': t['module'], 'source': describe(overlay / relative(t['source_path'])),
                          'audit': describe(overlay / relative(t['audit_path']))} for t in FIXED_TARGETS],
             'import_closure': closure,
             'dependencies': source_inventory(config, overlay, runtime), 'native_processes_started': 0,
             'runtime_files': config['runtime_files'], 'runtime_provider': inputs.records,
             'aggregate_native_budget_excludes': 'artifact download, restoration, and read-only preflight'})
        # A failure while finalizing evidence may prevent the exact launch count
        # from returning; unknown is honest, whereas retaining the bootstrap zero is not.
        def interrupted(signum, frame):
            raise KeyboardInterrupt('Hosted termination signal ' + str(signum))
        old_sigterm = signal.signal(signal.SIGTERM, interrupted)
        receipt['native_processes_started'] = None
        result = execute_stages(config, overlay, runtime, export)
        receipt['native_processes_started'] = result['native_processes_started']
        receipt['fully_passed_targets'] = result['fully_passed_targets']
        receipt['accepted_endpoint_count'] = result['accepted_endpoint_count']
        require(result['status'] == 'passed' and result['errors'] == [] and result['native_processes_started'] == 9
                and result['accepted_endpoint_count'] == 15,
                'The fixed three targets did not complete all nine native stages')
        receipt['status'] = 'passed'
    except BaseException as exc:
        receipt['errors'].append(type(exc).__name__ + ': ' + str(exc))
    finally:
        if old_sigterm is not None:
            signal.signal(signal.SIGTERM, old_sigterm)
        receipt.update(canonical_repository_gate=False, P196_decided=False, old_native024_or_native031_modified=False)
        receipt['finished_at_utc'] = now()
        if inputs is not None:
            save(export / 'input-providers.json', inputs.records)
        save(export / 'hosted-receipt.json', receipt)
        files = {str(p.relative_to(export)): describe(p) for p in sorted(export.rglob('*')) if p.is_file()}
        save(export / 'export-bindings.json', {'files': files, 'status': receipt['status']})
    print(json.dumps({'status': receipt['status'], 'native_processes_started': receipt['native_processes_started'],
                      'errors': receipt['errors']}))
    return 0 if receipt['status'] == 'passed' else 1


if __name__ == '__main__':
    raise SystemExit(main())
