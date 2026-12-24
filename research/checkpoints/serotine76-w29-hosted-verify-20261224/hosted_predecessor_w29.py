"""Exact original33 plus W29 hosted verification gate.

Reviewed r11 restoration functions below are copied unchanged.
The fixed serial gate is adapted from reviewed native21 controls.
Importing this file starts no work or native process.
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


# Exact combined gate: original33 PredecessorCompletion, then four W29 modules.
# The restoration helpers above are unchanged reviewed r11 code; this narrow
# tail adapts the reviewed native21 serial stage/evidence protocol.
import resource
import signal
import time

FLAGS = ['-j1', '-s65536', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET_ORDER = [
    'P196.Direct196History100.PredecessorCompletion',
    'P196.CarrySpectrum.HistogramWord',
    'P196.CarrySpectrum.Histogram',
    'P196.CarrySpectrum.EdgeWord',
    'P196.CarrySpectrum.Edge',
]
EXPECTED_ENDPOINT_COUNTS = [7, 6, 11, 5, 8]
LIMITS = {'address_space_bytes': 2 * 1024**3, 'wall_seconds': 1200,
          'cpu_seconds': 1200, 'cpu_count': 1, 'threads': 1,
          'stack_bytes': 64 * 1024**2, 'file_bytes': 256 * 1024**2}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def describe(path):
    path = Path(path)
    return {'sha256': digest(path), 'bytes': path.stat().st_size} if path.is_file() else None


def interrupted(signum, _frame):
    raise RuntimeError('Hosted verification interrupted by signal ' + str(signum))


def materialize_sealed(config, checkout, work, export):
    item = config['sealed_input']
    carrier = checkout / relative(item['path'])
    copy_exact(carrier, export / 'sealed-inputs.zip', item['sha256'])
    sealed = export / 'sealed-inputs'
    sealed.mkdir(exist_ok=False)
    expected = item['files']
    with zipfile.ZipFile(carrier) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)) and set(names) == set(expected),
                'Sealed archive membership changed')
        for name in sorted(expected):
            info = archive.getinfo(name)
            spec = expected[name]
            require(not info.is_dir() and stat.S_ISREG(info.external_attr >> 16),
                    'Nonregular sealed input')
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
    for role, count in [('dependency-source', 11), ('dependency-object', 11),
                        ('target-source', 5), ('audit-source', 5)]:
        require(sum(x['role'] == role for x in expected.values()) == count,
                'Sealed input role count changed: ' + role)
    require(config['target_order'] == TARGET_ORDER and set(config['targets']) == set(TARGET_ORDER),
            'Fixed five-target scope changed')
    for module, count in zip(TARGET_ORDER, EXPECTED_ENDPOINT_COUNTS):
        spec = config['targets'][module]
        require(not (overlay / relative(spec['object_path'])).exists(),
                'New target object existed before compilation')
        audit_text = (overlay / relative(spec['audit_path'])).read_text()
        source_text = (overlay / relative(spec['source_path'])).read_text()
        names = spec['endpoints']
        require(len(names) == len(set(names)) == count, 'Endpoint count changed: ' + module)
        require(re.findall(r'^#print axioms (\S+)', audit_text, re.MULTILINE) == names,
                'Imported axiom inventory changed: ' + module)
        checks = re.findall(r'^#check (\S+)', audit_text, re.MULTILINE)
        require(checks == (names if spec['audit_has_type_checks'] else []),
                'Imported type inventory changed: ' + module)
        source_names = re.findall(r'^#print axioms (\S+)', source_text, re.MULTILINE)
        source_names = [n if '.' in n else spec['source_namespace'] + '.' + n for n in source_names]
        require(source_names == names, 'Source axiom inventory changed: ' + module)
    save(export / 'relocation.json', relocation)
    return overlay


def axioms_from_log(log, expected):
    data = log.read_text(encoding='utf-8', errors='strict')
    rows = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", data, re.MULTILINE)
    rows += [(name, '') for name in re.findall(
        r"^'([^']+)' does not depend on any axioms\s*$", data, re.MULTILINE)]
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


def input_inventory(config, overlay, runtime):
    rows = {}
    for module, spec in config['dependencies'].items():
        rows[module] = {}
        for extension in ('lean', 'olean'):
            path = overlay / (module.replace('.', '/') + '.' + extension)
            require(not path.is_symlink(), 'Dependency input became a symlink')
            check(path, spec[extension])
            rows[module][extension] = describe(path)
    for module, spec in config['targets'].items():
        rows[module] = {}
        for kind in ('source', 'audit'):
            path = overlay / relative(spec[kind + '_path'])
            require(not path.is_symlink(), 'Target input became a symlink')
            check(path, spec[kind + '_sha256'])
            rows[module][kind] = describe(path)
    for spec in config['runtime_files'].values():
        check(runtime / relative(spec['path']), spec['sha256'])
    return rows


def object_inventory(config, overlay, compiled, pending=None):
    expected = {module.replace('.', '/') + '.olean': spec['olean']
                for module, spec in config['dependencies'].items()}
    expected.update({config['targets'][module]['object_path']: item['sha256']
                     for module, item in compiled.items()})
    if pending is not None:
        path = config['targets'][pending]['object_path']
        if (overlay / path).exists():
            expected[path] = None
    found = {str(path.relative_to(overlay)): path for path in overlay.rglob('*.olean')}
    require(set(found) == set(expected), 'Importable object set changed')
    rows = {}
    for name, path in found.items():
        require(path.is_file() and not path.is_symlink(), 'Nonregular importable object')
        if expected[name] is not None:
            check(path, expected[name])
        rows[name] = describe(path)
    return rows


def native_environment(overlay, runtime):
    env = os.environ.copy()
    for key in list(env):
        if any(x in key.upper() for x in ('TOKEN', 'SECRET', 'PASSWORD', 'CREDENTIAL', 'KEY')):
            env.pop(key)
    lean = runtime / 'runtime/toolchain/bin/lean'
    env.update(LEAN_PATH=str(overlay) + ':' + str(runtime / 'runtime/toolchain/lib/lean'),
               LEAN_SYSROOT=str(runtime / 'runtime/toolchain'), LEAN_NUM_THREADS='1',
               KERNEL_REPLAY_JOBS='1')
    env['PATH'] = str(lean.parent) + ':' + env.get('PATH', '')
    return env


def execute_stages(config, overlay, runtime, export):
    lean = runtime / relative(config['runtime']['lean_path'])
    checker = runtime / relative(config['runtime']['checker_path'])
    env = native_environment(overlay, runtime)
    available_cpus = sorted(os.sched_getaffinity(0))
    require(bool(available_cpus), 'No available CPU for pinned single-CPU execution')
    cpu = available_cpus[0]
    compiled = {}
    summary = {'status': 'failed', 'started_at_utc': now(), 'stages': [], 'errors': [],
               'native_processes_started': 0, 'target_order': TARGET_ORDER,
               'per_stage_limits': LIMITS, 'cpu_affinity': [cpu],
               'dependency_rebuilds': 0, 'dependency_replays': 0, 'accepted_targets': []}
    save(export / 'native-started.json', summary)
    try:
        for index, module in enumerate(TARGET_ORDER):
            spec = config['targets'][module]
            source = overlay / relative(spec['source_path'])
            obj = overlay / relative(spec['object_path'])
            audit = overlay / relative(spec['audit_path'])
            commands = [('compile', [str(lean)] + FLAGS + ['-o', str(obj), str(source)]),
                        ('replay', [str(checker), '-v', module]),
                        ('audit', [str(lean)] + FLAGS + [str(audit)])]
            for stage, command in commands:
                stage_dir = export / 'stages' / (str(index + 1).zfill(2) + '-' + module) / stage
                stage_dir.mkdir(parents=True, exist_ok=False)
                started = time.monotonic()
                deadline = started + LIMITS['wall_seconds']
                rec = {'module': module, 'stage': stage, 'status': 'failed',
                       'command': command, 'cwd': str(overlay), 'started_at_utc': now(),
                       'errors': [], 'process_started': False, 'exit_code': None,
                       'limits': LIMITS, 'cpu_affinity': [cpu],
                       'source_before': describe(source), 'audit_before': describe(audit),
                       'object_before': describe(obj),
                       'environment': {k: env[k] for k in
                           ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_NUM_THREADS', 'KERNEL_REPLAY_JOBS')}}
                save(stage_dir / 'started.json', rec)
                log = stage_dir / 'raw.log'
                proc = None
                try:
                    log.touch(exist_ok=False)
                    rec['inputs_before'] = input_inventory(config, overlay, runtime)
                    rec['objects_before'] = object_inventory(config, overlay, compiled)
                    require((stage == 'compile' and not obj.exists()) or
                            (stage != 'compile' and describe(obj) == compiled.get(module)),
                            'Same-object binding failed before native stage')
                    free = shutil.disk_usage(export).free
                    require(free >= 2 * LIMITS['file_bytes'] + 64 * 1024**2,
                            'Insufficient output/evidence space before native launch')
                    rec['free_bytes_before_launch'] = free
                    require(time.monotonic() < deadline, 'Stage deadline exhausted before launch')
                    def limits():
                        os.sched_setaffinity(0, {cpu})
                        resource.setrlimit(resource.RLIMIT_AS,
                                           (LIMITS['address_space_bytes'], LIMITS['address_space_bytes']))
                        resource.setrlimit(resource.RLIMIT_CPU,
                                           (LIMITS['cpu_seconds'], LIMITS['cpu_seconds']))
                        resource.setrlimit(resource.RLIMIT_STACK,
                                           (LIMITS['stack_bytes'], LIMITS['stack_bytes']))
                        resource.setrlimit(resource.RLIMIT_FSIZE,
                                           (LIMITS['file_bytes'], LIMITS['file_bytes']))
                    with log.open('ab') as stream:
                        proc = subprocess.Popen(command, cwd=overlay, env=env,
                            stdout=stream, stderr=subprocess.STDOUT,
                            start_new_session=True, preexec_fn=limits)
                        rec['process_started'] = True
                        summary['native_processes_started'] += 1
                        save(stage_dir / 'process-started.json', {'pid': proc.pid,
                             'started_at_utc': now(), 'module': module, 'stage': stage,
                             'command': command, 'limits': LIMITS, 'cpu_affinity': [cpu],
                             'acceptance_status': 'NOT_YET_VERIFIED'})
                        try:
                            rec['exit_code'] = proc.wait(timeout=max(0, deadline - time.monotonic()))
                        except subprocess.TimeoutExpired:
                            os.killpg(proc.pid, signal.SIGKILL)
                            proc.wait(timeout=5)
                            rec['exit_code'] = 'stage_timeout'
                    require(rec['exit_code'] == 0, 'Native stage did not exit successfully')
                    rec['inputs_after'] = input_inventory(config, overlay, runtime)
                    require(rec['inputs_before'] == rec['inputs_after'], 'Pinned inputs changed during stage')
                    rec['object_after'] = describe(obj)
                    require(rec['object_after'] is not None and rec['object_after']['bytes'] > 0,
                            'Target object missing or empty')
                    if stage == 'compile':
                        object_inventory(config, overlay, compiled, pending=module)
                        rec['endpoint_axioms'] = axioms_from_log(log, spec['endpoints'])
                        compiled[module] = rec['object_after']
                        obj.chmod(0o444)
                        copy_exact(obj, export / 'compiled' / relative(spec['object_path']),
                                   rec['object_after']['sha256'])
                    else:
                        require(rec['object_after'] == compiled[module],
                                'Target object changed during replay or imported audit')
                        if stage == 'audit':
                            rec['endpoint_axioms'] = axioms_from_log(log, spec['endpoints'])
                    rec['objects_after'] = object_inventory(config, overlay, compiled)
                    require(time.monotonic() <= deadline, 'Stage wall budget exceeded during finalization')
                    rec['status'] = 'passed'
                except Exception as exc:
                    rec['errors'].append(str(exc))
                finally:
                    try:
                        if proc is not None and proc.poll() is None:
                            os.killpg(proc.pid, signal.SIGKILL)
                            proc.wait(timeout=5)
                    except Exception as exc:
                        rec['errors'].append('Process cleanup failed: ' + str(exc))
                        rec['status'] = 'failed'
                    rec.update(finished_at_utc=now(), elapsed_seconds=time.monotonic() - started,
                               source_after=describe(source), audit_after=describe(audit),
                               object_final=describe(obj), raw_log=describe(log),
                               cumulative_peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
                    # Preserve every produced target object, including failed or interrupted output.
                    try:
                        if obj.is_file():
                            captured = stage_dir / 'produced.olean'
                            copy_exact(obj, captured, digest(obj))
                            rec['preserved_object'] = describe(captured)
                    except Exception as exc:
                        rec['errors'].append('Object evidence preservation failed: ' + str(exc))
                        rec['status'] = 'failed'
                    save(stage_dir / 'terminal.json', rec)
                    summary['stages'].append({'module': module, 'stage': stage,
                        'status': rec['status'], 'terminal': describe(stage_dir / 'terminal.json')})
                require(rec['status'] == 'passed' and not rec['errors'],
                        'Stopped after failed ' + module + ' ' + stage)
            summary['accepted_targets'].append({'module': module, 'object': compiled[module],
                'source_sha256': spec['source_sha256'], 'audit_sha256': spec['audit_sha256'],
                'endpoint_count': len(spec['endpoints'])})
        require(len(summary['stages']) == 15 and summary['native_processes_started'] == 15,
                'Incomplete fixed fifteen-stage gate')
        summary['status'] = 'passed'
        summary['endpoint_count'] = 37
    except Exception as exc:
        summary['errors'].append(str(exc))
    finally:
        summary['finished_at_utc'] = now()
        save(export / 'native-terminal.json', summary)
    return summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--attempt', required=True)
    parser.add_argument('--allocation', required=True)
    parser.add_argument('--config-sha256', required=True)
    args = parser.parse_args()
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    require(args.execute, 'Explicit finite execution flag required')
    require(os.environ.get('GITHUB_ACTIONS') == 'true' and os.environ.get('GITHUB_REPOSITORY') == REPOSITORY,
            'Only the dedicated GitHub Actions environment is authorized')
    require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and os.environ.get('GITHUB_EVENT_NAME') == 'push',
            'Automatic retries and non-push dispatches are disabled')
    run_id = os.environ['GITHUB_RUN_ID']
    require(args.attempt == 'github-' + run_id + '-1' and args.allocation == 'github-actions:' + run_id + ':1',
            'Attempt or allocation does not match actual hosted run')
    work = Path(os.environ['RUNNER_TEMP']) / 'p196-r76-predecessor-w29'
    work.mkdir(exist_ok=True)
    export = work / 'export'
    export.mkdir(exist_ok=True)
    receipt = {'schema': 'p196-r76-predecessor-w29-hosted-v1', 'status': 'failed', 'errors': [],
               'run_id': run_id, 'run_attempt': 1, 'attempt': args.attempt,
               'allocation': args.allocation, 'started_at_utc': now(),
               'native_processes_started': 0, 'dependency_rebuilds': 0, 'dependency_replays': 0}
    save(export / 'hosted-started.json', receipt)
    inputs = None
    try:
        with (work / 'attempt.lock').open('x') as lock:
            lock.write(args.allocation + '\n')
        config_path = HERE / 'hosted-config.json.txt'
        check(config_path, args.config_sha256)
        config = json.loads(config_path.read_text())
        require(config['limits'] == LIMITS, 'Resource limits differ from reviewed fixed gate')
        checkout = Path(os.environ['GITHUB_WORKSPACE']).resolve()
        require(os.environ['GITHUB_REF'] == 'refs/heads/' + config['branch'], 'Wrong isolated branch')
        head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=checkout, text=True).strip()
        parents = subprocess.check_output(['git', 'show', '-s', '--format=%P', 'HEAD'],
                                         cwd=checkout, text=True).strip().split()
        require(head == os.environ['GITHUB_SHA'] and parents == config['ordered_parents'],
                'Carrier commit or ancestry changed')
        changed = subprocess.check_output(['git', 'diff', '--name-only', config['ordered_parents'][0], 'HEAD'],
                                         cwd=checkout, text=True).splitlines()
        require(set(changed) == set(config['allowed_changed_paths']), 'Carrier delta exceeds reviewed payload')
        check(checkout / relative(config['input_manifest']['path']), config['input_manifest']['sha256'])
        receipt.update(carrier_commit=head, ordered_parents=parents, target_order=TARGET_ORDER)
        overlay = materialize_sealed(config, checkout, work, export)
        # Bind sparse-excluded W29 source bytes to the immediate parent's tree
        # without checking out or lazily fetching those blobs. Git hash-object
        # has no -w flag and therefore performs no object/ref mutation.
        # Original33 source provenance is retained in sealed intake records.
        for module in TARGET_ORDER[1:]:
            spec = config['targets'][module]
            require(spec['source_commit'] == config['ordered_parents'][0], 'W29 source parent changed')
            data = (overlay / relative(spec['source_path'])).read_bytes()
            blob = subprocess.check_output(['git', 'hash-object', '--stdin'], input=data,
                                           cwd=checkout).decode().strip()
            tree = subprocess.check_output(['git', 'ls-tree', '-z', spec['source_commit'], '--',
                                            spec['source_repo_path']], cwd=checkout)
            expected_tree = ('100644 blob ' + blob + '\t' + spec['source_repo_path'] + '\0').encode()
            require(tree == expected_tree and hashlib.sha256(data).hexdigest() == spec['source_sha256'],
                    'W29 source checkpoint pin changed')
        inputs = Inputs(config, checkout, work / 'downloads', os.environ['GITHUB_TOKEN'])
        runtime = restore_runtime(inputs, work)
        fixed = input_inventory(config, overlay, runtime)
        object_inventory(config, overlay, {})
        copy_exact(work / 'runtime_manifest.json', export / 'runtime_manifest.json',
                   config['runtime']['manifest_sha256'])
        save(export / 'preflight.json', {'status': 'passed', 'carrier_commit': head,
             'ordered_parents': parents, 'inputs': fixed, 'native_processes_started': 0,
             'runtime_files': config['runtime_files'], 'runtime_provider': inputs.records,
             'target_order': TARGET_ORDER, 'per_stage_limits': LIMITS,
             'dependency_rebuilds': 0, 'dependency_replays': 0})
        receipt['native_processes_started'] = None
        result = execute_stages(config, overlay, runtime, export)
        receipt['native_processes_started'] = result['native_processes_started']
        receipt['accepted_targets'] = result['accepted_targets']
        require(result['status'] == 'passed' and result['errors'] == [] and
                result['native_processes_started'] == 15, 'Combined target gate incomplete')
        receipt['status'] = 'passed'
    except Exception as exc:
        receipt['errors'].append(str(exc))
    finally:
        receipt['finished_at_utc'] = now()
        if inputs is not None:
            save(export / 'input-providers.json', inputs.records)
        save(export / 'hosted-terminal.json', receipt)
        files = {str(p.relative_to(export)): describe(p) for p in sorted(export.rglob('*')) if p.is_file()}
        save(export / 'export-bindings.json', {'files': files, 'status': receipt['status']})
    print(json.dumps({'status': receipt['status'], 'native_processes_started': receipt['native_processes_started'],
                      'errors': receipt['errors']}))
    return 0 if receipt['status'] == 'passed' else 1


if __name__ == '__main__':
    raise SystemExit(main())
