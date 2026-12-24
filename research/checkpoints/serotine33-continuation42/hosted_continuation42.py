"""Explicit combined42, first38, or later reset4 continuation. No automatic fallback.

No native work on import. Every sequential native stage in the selected scope shares1200 seconds.
Accepted dependencies are restored, never rebuilt. Predecessor is an import only.
Missing actual accepted objects or receipts block before any native process.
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


# Exact continuation control; portable restoration above comes unchanged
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
    for key in ('source_path', 'audit_path'):
        check(overlay / relative(config['target'][key]), config['target'][key.replace('_path', '_sha256')])
    for spec in config['runtime_files'].values():
        check(runtime / relative(spec['path']), spec['sha256'])
    return rows


def execute_stages(config, overlay, runtime, export, budget_start, deadline):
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
    chosen_cpu = min(os.sched_getaffinity(0))
    commands = [('compile', [str(lean)] + FLAGS + ['-o', str(obj), str(source)]),
                ('replay', [str(checker), '-v', config['target']['module']]),
                ('audit', [str(lean)] + FLAGS + [str(audit)])]
    save(export / 'native-commands.json', {'commands': commands, 'cwd': str(overlay),
         'environment': {k: env[k] for k in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_NUM_THREADS', 'KERNEL_REPLAY_JOBS')},
         'aggregate_wall_seconds': 1200, 'per_process_address_space_bytes': 3 * 1024**3,
         'cpu_limit': 'ceiling of remaining aggregate wall seconds', 'maximum_parallel_native_children': 1, 'cpu_affinity': [chosen_cpu]})
    start = budget_start
    compiled = None
    summary = {'status': 'failed', 'started_at_utc': now(), 'stages': [], 'errors': [], 'native_processes_started': 0}
    try:
        for stage, command in commands:
            stage_dir = export / 'stages' / stage
            stage_dir.mkdir(parents=True, exist_ok=False)
            rec = {'stage': stage, 'status': 'failed', 'command': command, 'started_at_utc': now(), 'errors': [],
                   'source_sha256_before': digest(source), 'audit_sha256_before': digest(audit),
                   'object_before': describe(obj), 'address_space_limit_bytes': 3 * 1024**3,
                   'aggregate_wall_budget_seconds': 1200}
            log = stage_dir / 'raw.log'
            proc = None
            try:
                rec['dependencies_before'] = source_inventory(config, overlay, runtime)
                require(stage == 'compile' and not obj.exists() or stage != 'compile' and describe(obj) == compiled,
                        'Same-object binding failed before native stage')
                remaining = deadline - time.monotonic()
                require(remaining > 0, 'Aggregate wall budget exhausted before stage')
                rec['remaining_wall_seconds_before'] = remaining
                cpu_seconds = max(1, math.ceil(remaining))
                rec['cpu_limit_seconds'] = cpu_seconds
                save(stage_dir / 'command.json', {'command': command, 'cwd': str(overlay),
                     'source': describe(source), 'audit': describe(audit), 'object_before': describe(obj),
                     'dependencies': rec['dependencies_before']})
                def limits():
                    os.sched_setaffinity(0, {chosen_cpu})
                    resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
                    resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds))
                with log.open('xb') as stream:
                    proc = subprocess.Popen(command, cwd=overlay, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                            start_new_session=True, preexec_fn=limits)
                    summary['native_processes_started'] += 1
                    try:
                        rec['exit_code'] = proc.wait(timeout=max(0, deadline - time.monotonic()))
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        rec['exit_code'] = 'aggregate_timeout'
                        proc.wait(timeout=5)
                require(rec['exit_code'] == 0, 'Native stage did not exit successfully')
                rec['dependencies_after'] = source_inventory(config, overlay, runtime)
                require(rec['dependencies_before'] == rec['dependencies_after'], 'Dependency bytes changed during stage')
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
                rec.update(finished_at_utc=now(), aggregate_elapsed_seconds=time.monotonic() - start,
                           source_after=describe(source), audit_after=describe(audit),
                           object_final=describe(obj), raw_log=describe(log),
                           peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
                save(stage_dir / 'receipt.json', rec)
                summary['stages'].append({'stage': stage, 'status': rec['status'], 'receipt': describe(stage_dir / 'receipt.json')})
            require(rec['status'] == 'passed' and rec['errors'] == [], 'Stopped after failed ' + stage + ' stage')
        require(time.monotonic() <= deadline, 'Aggregate wall deadline exceeded')
        summary['status'] = 'passed'
        summary['compiled_and_replayed_object'] = compiled
        summary['endpoint_count'] = len(config['target']['endpoints'])
    except Exception as exc:
        summary['errors'].append(str(exc))
    finally:
        summary.update(finished_at_utc=now(), aggregate_elapsed_seconds=time.monotonic() - start,
                       source_sha256=config['target']['source_sha256'], dependency_rebuilds=0, dependency_replays=0)
        if obj.is_file() and not (export / 'compiled' / relative(config['target']['object_path'])).exists():
            copy_exact(obj, export / 'partial' / Path(config['target']['object_path']).name, digest(obj))
        save(export / 'native-summary.json', summary)
    return summary



def readiness_errors(config):
    errors = []
    if config.get('status') != 'ACCEPTED_PREREQUISITES_BOUND':
        errors.append('Configuration is not frozen with accepted prerequisites')
    prefix = 'P196.Direct196History100.'
    layouts = {
        'combined42': (['PatternBundle', 'SingletonCompletion', 'PrecedingResetCompletion'], [22, 16, 4],
                       ['RunCompletion', 'PredecessorCompletion']),
        'first38': (['PatternBundle', 'SingletonCompletion'], [22, 16], ['RunCompletion']),
        'reset4': (['PrecedingResetCompletion'], [4],
                   ['RunCompletion', 'PredecessorCompletion', 'PatternBundle', 'SingletonCompletion']),
    }
    if config.get('scope') not in layouts:
        errors.append('No exact reviewed continuation scope was selected')
        return errors
    names, counts, imports = layouts[config['scope']]
    if [x['module'] for x in config['targets']] != [prefix + n for n in names] or [len(x['endpoints']) for x in config['targets']] != counts:
        errors.append('The explicitly selected target scope changed')
    if len(config['dependencies']) != 14 + len(imports):
        errors.append('The selected scope has an incorrect dependency count')
    if {x['module'] for x in config['required_acceptances']} != {prefix + n for n in imports}:
        errors.append('The selected scope has an incorrect acceptance prerequisite set')
    if config['scope'] == 'first38' and prefix + 'PredecessorCompletion' in config['dependencies']:
        errors.append('First38 must not wait for or import the Clock0100-only predecessor')
    for entry in config['required_acceptances']:
        module = entry['module']
        if entry.get('status') != 'ACCEPTED_SOURCE_OBJECT_RECEIPTS_BOUND':
            errors.append(module + ': actual acceptance remains unresolved')
        obj = entry.get('object_sha256')
        if not isinstance(obj, str) or not re.fullmatch('[0-9a-f]{64}', obj):
            errors.append(module + ': missing accepted object SHA256')
        elif config['dependencies'][module]['olean'] != obj:
            errors.append(module + ': accepted object and dependency pins differ')
        if config['dependencies'][module]['lean'] != entry['required_source_sha256']:
            errors.append(module + ': accepted source pin differs')
        claims = entry.get('receipt_assertions')
        if not isinstance(claims, list) or {x.get('stage') for x in claims} != {'compile', 'replay', 'audit'}:
            errors.append(module + ': original compile/replay/audit receipts are not fully bound')
        elif any(not row.get('checks') or not row.get('member') for row in claims):
            errors.append(module + ': receipt checks are incomplete')
        if not entry.get('accepted_commit') or not entry.get('artifact_id'):
            errors.append(module + ': original publication/run artifact provenance is absent')
    if not config.get('ordered_parents'):
        errors.append('Publication parent has not been selected and frozen')
    if not config.get('continuation_input', {}).get('sha256'):
        errors.append('Final continuation source/object/receipt archive is not sealed')
    return errors


def unpack_archive(item, checkout, export, label):
    carrier = checkout / relative(item['path'])
    copy_exact(carrier, export / (label + '.zip'), item['sha256'])
    directory = export / label
    directory.mkdir(exist_ok=False)
    with zipfile.ZipFile(carrier) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)) and set(names) == set(item['files']), 'Archive membership changed: ' + label)
        for name, spec in item['files'].items():
            info = archive.getinfo(name)
            require(not info.is_dir() and not stat.S_ISLNK(info.external_attr >> 16) and info.file_size == spec['bytes'],
                    'Invalid archive member: ' + name)
            transfer(archive.open(info), directory / relative(name), spec['sha256'], spec['bytes'])
    return directory


def check_receipts(config, continuation):
    # These literal field assertions must be frozen from actual original receipts.
    # They do not create, repair, or normalize a prior verification outcome.
    records = []
    for entry in config['required_acceptances']:
        require(entry['status'] == 'ACCEPTED_SOURCE_OBJECT_RECEIPTS_BOUND', 'Unaccepted prerequisite')
        for claim in entry['receipt_assertions']:
            document = json.loads((continuation / relative(claim['member'])).read_text())
            for assertion in claim['checks']:
                actual = document
                require(isinstance(assertion['pointer'], list) and assertion['pointer'], 'Empty receipt pointer')
                for key in assertion['pointer']:
                    actual = actual[key]
                require(actual == assertion['equals'], 'Original prerequisite receipt assertion failed: ' + entry['module'])
            records.append({'module': entry['module'], 'stage': claim['stage'], 'original_receipt': claim['member'],
                            'receipt_file': describe(continuation / relative(claim['member'])), 'checks': claim['checks']})
    return records


def materialize(config, checkout, work, export):
    original = unpack_archive(config['accepted_base_input'], checkout, export, 'accepted-base-inputs')
    continuation = unpack_archive(config['continuation_input'], checkout, export, 'continuation-inputs')
    receipts = check_receipts(config, continuation)
    save(export / 'prerequisite-receipt-checks.json', {'status': 'passed', 'records': receipts})
    overlay = work / 'lean'
    overlay.mkdir(exist_ok=False)
    relocation = []
    sources = [('accepted_base_input', original, {'dependency-source', 'dependency-object'}),
               ('continuation_input', continuation, {'prerequisite-source', 'prerequisite-object', 'target-source', 'audit-source'})]
    for key, directory, eligible in sources:
        for name, spec in config[key]['files'].items():
            if spec['role'] not in eligible:
                continue
            destination = overlay / relative(spec['overlay_path'])
            copy_exact(directory / relative(name), destination, spec['sha256'])
            destination.chmod(0o444)
            relocation.append({'archive': key, 'member': name, 'destination': str(destination), 'sha256': spec['sha256']})
    for target in config['targets']:
        source = overlay / relative(target['source_path'])
        audit = overlay / relative(target['audit_path'])
        check(source, target['source_sha256'])
        check(audit, target['audit_sha256'])
        require(not (overlay / relative(target['object_path'])).exists(), 'A pending target object was supplied as input')
        require(re.findall(r'^#print axioms (\S+)', source.read_text(), re.MULTILINE) == target['source_print_commands'],
                'Frozen source axiom commands changed')
        require(re.findall(r'^#print axioms (\S+)', audit.read_text(), re.MULTILINE) == target['endpoints'],
                'Frozen imported audit endpoints changed')
        require(re.findall(r'^#check (\S+)', audit.read_text(), re.MULTILINE) == target['type_check_endpoints'],
                'Frozen imported type-check scope changed')
    save(export / 'relocation.json', relocation)
    return overlay


def execute_owned42(config, overlay, runtime, export):
    accepted = []
    dependencies = copy.deepcopy(config['dependencies'])
    started = time.monotonic()
    deadline = started + 1200
    pipeline = {'status': 'failed', 'started_at_utc': now(), 'errors': [], 'accepted_modules': accepted,
                'native_processes_started': 0, 'completed_module_native_processes': 0,
                'aggregate_wall_budget_seconds': 1200, 'target_order': [x['module'] for x in config['targets']], 'scope': config['scope']}
    try:
        for target in config['targets']:
            require(time.monotonic() < deadline, 'Shared1200-second budget exhausted before next module')
            module_export = export / 'modules' / target['short_name']
            module_export.mkdir(parents=True, exist_ok=False)
            current = copy.deepcopy(config)
            current['target'] = target
            current['dependencies'] = dependencies
            # Unknown until a genuine stage summary returns; previous module
            # acceptances remain independently preserved if evidence I/O fails.
            pipeline['native_processes_started'] = None
            summary = execute_stages(current, overlay, runtime, module_export, started, deadline)
            pipeline['completed_module_native_processes'] += summary['native_processes_started']
            pipeline['native_processes_started'] = pipeline['completed_module_native_processes']
            require(summary['status'] == 'passed' and summary['errors'] == [] and summary['native_processes_started'] == 3,
                    'Stopped after failed module: ' + target['module'])
            obj = overlay / relative(target['object_path'])
            compiled = summary['compiled_and_replayed_object']
            require(describe(obj) == compiled, 'Accepted module object changed during finalization')
            stage_receipts = {}
            for stage in ('compile', 'replay', 'audit'):
                path = module_export / 'stages' / stage / 'receipt.json'
                record = json.loads(path.read_text())
                require(record['status'] == 'passed' and record['exit_code'] == 0 and record['errors'] == [],
                        'Module stage acceptance is incomplete')
                stage_receipts[stage] = describe(path)
            acceptance = {'schema': 'p196-r33-owned42-module-acceptance-v1', 'status': 'passed',
                          'module': target['module'], 'source_sha256': target['source_sha256'],
                          'audit_sha256': target['audit_sha256'], 'object': compiled,
                          'endpoint_count': len(target['endpoints']), 'endpoints': target['endpoints'],
                          'stage_receipts': stage_receipts, 'dependency_source_objects': dependencies,
                          'aggregate_elapsed_seconds': time.monotonic() - started,
                          'proof_scope': 'This module only; later module outcomes do not supply this acceptance.'}
            require(time.monotonic() <= deadline, 'Shared budget exhausted during module acceptance finalization')
            save(module_export / 'acceptance.json', acceptance)
            accepted.append({'module': target['module'], 'source_sha256': target['source_sha256'],
                             'object': compiled, 'acceptance_receipt': describe(module_export / 'acceptance.json')})
            dependencies[target['module']] = {'lean': target['source_sha256'], 'olean': compiled['sha256']}
        require(time.monotonic() <= deadline and pipeline['native_processes_started'] == 3 * len(config['targets']), 'Selected continuation sequence incomplete')
        pipeline['status'] = 'passed'
    except Exception as exc:
        pipeline['errors'].append(str(exc))
    finally:
        pipeline.update(finished_at_utc=now(), aggregate_elapsed_seconds=time.monotonic() - started,
                        dependency_rebuilds=0, dependency_replays=0, predecessor_compilations=0)
        save(export / 'pipeline-summary.json', pipeline)
    return pipeline


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--execute', action='store_true')
    mode.add_argument('--preflight-only', action='store_true')
    parser.add_argument('--config-sha256', required=True)
    parser.add_argument('--attempt')
    parser.add_argument('--allocation')
    args = parser.parse_args()
    config_path = HERE / 'hosted-config.json.txt'
    check(config_path, args.config_sha256)
    config = json.loads(config_path.read_text())
    errors = readiness_errors(config)
    if args.preflight_only or errors:
        result = {'status': 'BLOCKED' if errors else 'METADATA_READY_NO_NATIVE_EXECUTION', 'errors': errors,
                  'native_processes_started': 0, 'runtime_downloads': 0, 'runtime_extractions': 0,
                  'source_scope': [x['module'] for x in config['targets']], 'endpoints': sum(len(x['endpoints']) for x in config['targets']), 'scope': config['scope']}
        print(json.dumps(result, indent=2))
        return 2 if errors else 0
    require(os.environ.get('GITHUB_ACTIONS') == 'true' and os.environ.get('GITHUB_REPOSITORY') == REPOSITORY,
            'Only the dedicated GitHub Actions environment is authorized')
    require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and os.environ.get('GITHUB_EVENT_NAME') == 'push',
            'Retries and non-push dispatches are disabled')
    run_id = os.environ['GITHUB_RUN_ID']
    require(args.attempt == 'github-' + run_id + '-1' and args.allocation == 'github-actions:' + run_id + ':1',
            'Attempt/allocation does not match the actual run')
    require(os.environ['GITHUB_REF'] == 'refs/heads/' + config['branch'], 'Wrong owned branch')
    checkout = Path(os.environ['GITHUB_WORKSPACE']).resolve()
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=checkout, text=True).strip()
    parents = subprocess.check_output(['git', 'show', '-s', '--format=%P', 'HEAD'], cwd=checkout, text=True).strip().split()
    require(head == os.environ['GITHUB_SHA'] and parents == config['ordered_parents'], 'Carrier or ancestry changed')
    changed = subprocess.check_output(['git', 'diff', '--name-only', parents[0], 'HEAD'], cwd=checkout, text=True).splitlines()
    require(set(changed) == set(config['allowed_changed_paths']), 'Owned42 carrier delta changed')
    work = Path(os.environ['RUNNER_TEMP']) / 'p196-r33-continuation42'
    work.mkdir(exist_ok=True)
    export = work / 'export'
    export.mkdir(exist_ok=True)
    with (work / 'attempt.lock').open('x') as lock:
        lock.write(args.allocation + '\n')
    receipt = {'schema': 'p196-r33-owned42-hosted-v1', 'status': 'failed', 'errors': [], 'started_at_utc': now(),
               'carrier_commit': head, 'ordered_parents': parents, 'run_id': run_id, 'run_attempt': 1,
               'allocation': args.allocation, 'native_processes_started': 0, 'accepted_modules': [],
               'dependency_rebuilds': 0, 'dependency_replays': 0, 'predecessor_compilations': 0}
    inputs = None
    try:
        overlay = materialize(config, checkout, work, export)
        inputs = Inputs(config, checkout, work / 'downloads', os.environ['GITHUB_TOKEN'])
        runtime = restore_runtime(inputs, work)
        initial = copy.deepcopy(config)
        initial['target'] = config['targets'][0]
        bound = source_inventory(initial, overlay, runtime)
        copy_exact(work / 'runtime_manifest.json', export / 'runtime_manifest.json', config['runtime']['manifest_sha256'])
        save(export / 'preflight.json', {'status': 'passed', 'native_processes_started': 0,
             'dependencies': bound, 'target_source_audits': config['targets'],
             'required_acceptances': config['required_acceptances'], 'runtime_files': config['runtime_files'],
             'native_budget_excludes': 'artifact download/restoration and exact read-only input preflight'})
        receipt['native_processes_started'] = None
        result = execute_owned42(config, overlay, runtime, export)
        receipt['native_processes_started'] = result['native_processes_started']
        receipt['accepted_modules'] = result['accepted_modules']
        require(result['status'] == 'passed' and result['errors'] == [] and result['native_processes_started'] == 3 * len(config['targets']),
                'Selected gate stopped before all module acceptances')
        receipt['status'] = 'passed'
    except Exception as exc:
        receipt['errors'].append(str(exc))
    finally:
        receipt['finished_at_utc'] = now()
        if inputs is not None:
            save(export / 'input-providers.json', inputs.records)
        save(export / 'hosted-receipt.json', receipt)
        save(export / 'export-bindings.json', {'status': receipt['status'],
             'files': {str(p.relative_to(export)): describe(p) for p in sorted(export.rglob('*')) if p.is_file()}})
    print(json.dumps({'status': receipt['status'], 'native_processes_started': receipt['native_processes_started'],
                      'accepted_modules': [x['module'] for x in receipt['accepted_modules']], 'errors': receipt['errors']}))
    return 0 if receipt['status'] == 'passed' else 1


if __name__ == '__main__':
    raise SystemExit(main())
