#!/usr/bin/env python3
"""Prepare source-only continuation components after genuine source materialization.

This coordinator calls four existing preparation interfaces. It does not apply a
component, run the native gate, execute a custody builder, or acquire an artifact.
Actual request and receipt identities are bound only from runtime bytes. The
original34cc profile is historical capture support. The emitted two-constant
builder derivative remains preliminary and unusable until a separately reviewed
successor binds the actual successful stage profile and Fresh4 context.
"""
from __future__ import annotations
import datetime as dt
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import time
import traceback
import types

R = Path('/workspace/library-files/.p196-review104')
TARGET = R / 'final_union'
HERE = R / 'continuation_preparation_01'
SELF = HERE / 'controls/prepare_source_components.py'
RUNNER = HERE / 'controls/run_phase.py'
OUT = HERE / 'source_preparation'
INTAKE = HERE / 'intake'
MATERIALIZER_RECEIPT = HERE / 'materialization/materialization-receipt.json'
INTAKE_RECEIPT = INTAKE / 'receipt.json'
CAPTURE_WORK = R / 'native_custody_navigation_new_capture_01'
CAPTURE_SOURCE = CAPTURE_WORK / 'prepare_new_capture.py'
EMITTER = CAPTURE_WORK / 'emit_constant_builder_port.py'
CAPTURE = CAPTURE_WORK / 'captured'
BUILDER_PORT = CAPTURE_WORK / 'builder_port'
PROFILE = CAPTURE_WORK / 'authentic/execution-profile-34cc.json'
ORIGINAL_BUILDER = CAPTURE_WORK / 'authentic/original-builder-6154.py'
DOC_WORK = R / 'current_navigation_snapshot_clarification_component_01'
DOC_PREPARER = DOC_WORK / 'prepare.py'
REPORT_WORK = R / 'report170_component_preparation'
REPORT_PREPARER = REPORT_WORK / 'prepare_component.py'
REPORT_COMPONENT = REPORT_WORK / 'component'
SOURCE_ARTIFACT_MEMBERS = INTAKE / 'source-recovery/members'
MAP = 'docs/history/physical_migration.json'
EXPECTED_RECOVERY = {
    'executed': True, 'status': 'passed',
    'source_tree': '89f8e643cce4ff8a71b8b151a4cd8b390686ca9b',
    'source_spec_git_blob': 'f2fe5139d5f2e2919a6edb922c9fd10a1f9dfb6d',
    'map_git_blob': '68520373f2a5ef34561654eb4d65b8aec4a71b91',
    'tracked_entries': 19091, 'native_inputs': 7665,
}
SOURCE_PINS = json.loads(r'''[
  {
    "path": "/workspace/library-files/.p196-review104/continuation_preparation_01/controls/run_phase.py",
    "bytes": 15646,
    "sha256": "f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429",
    "git_blob": "97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/current_navigation_cloud_inputs_01/proposal/after/CHECKPOINTS.md",
    "bytes": 36845,
    "sha256": "df372ebdf1cd3e97e8315ace7d485ad121a7dbca09921f40004e112206fe3706",
    "git_blob": "ba71f1d2b7650a13d00d63ea5f0237de25c597d4",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/current_navigation_cloud_inputs_01/proposal/after/CURRENT_STATE.md",
    "bytes": 65409,
    "sha256": "45827705123318cccef81a81dea79e3fb961ff38b770420e47b76cfb5cdf0881",
    "git_blob": "07ce7f221240408f9d96168e755a92814a2ae751",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/current_navigation_cloud_inputs_01/proposal/after/RESEARCH_GUIDE.md",
    "bytes": 114520,
    "sha256": "22ca7c9cc94522179364a64cba401b912734aae78e161c9d14596effc942c5bf",
    "git_blob": "e4a97f4542dd3bd2aa291f712c8e889afb31f434",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/current_navigation_cloud_inputs_01/proposal/before/CHECKPOINTS.md",
    "bytes": 36837,
    "sha256": "d74658467499fadcc7cedc94f417f15cf56374c9dec4673af3fbc67972ce4220",
    "git_blob": "54082543049ff334cfce955f47b9d495011f6d83",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/current_navigation_cloud_inputs_01/proposal/before/CURRENT_STATE.md",
    "bytes": 64973,
    "sha256": "74a354f34f6542f5c5e5c7d69fcbeef564a8ae3d1af038c64fe4caca8dc01a98",
    "git_blob": "7990be3c304524445fe4777acef1e0a2f55f3aba",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/current_navigation_cloud_inputs_01/proposal/before/RESEARCH_GUIDE.md",
    "bytes": 114017,
    "sha256": "46608416f5eb12176e4a01934f821ba13991fe800b2309b75c07cb0ae2e1b935",
    "git_blob": "afc671380cb94c80ee0568715b3b33a537767ecf",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/current_navigation_cloud_inputs_01/proposal/proposal.json",
    "bytes": 19987,
    "sha256": "ca83ea90782bd35687ed67cd9e8a17220ca420378399f3023a4c38f2a3df36b3",
    "git_blob": "78856087d6143ddfd91984ecba85cd0adbe529b6",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/current_navigation_cloud_inputs_01/proposal/root-review.json",
    "bytes": 6108,
    "sha256": "86388bfe81f511ce1eb8a9a9db4116ed1185ae8566006ee9acee89ae450e4c8d",
    "git_blob": "503ac58927b34fe7f13743c07e3a7f9c7ea7929d",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/current_navigation_snapshot_clarification_component_01/prepare.py",
    "bytes": 24712,
    "sha256": "03a835a29e58165da8e4f171cee6331fdb26974b94ea20eefc21419914503fe6",
    "git_blob": "95c3a7fef943c78d7fbf74b311f4461a6c30a636",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/fresh_native_binding_51707347346/bind_fresh_native_evidence.py",
    "bytes": 63096,
    "sha256": "c6933e89a296b23ddddba0e1e1d00c63d00c626ac8215d9ebc7cec7d22c85192",
    "git_blob": "4cee5681e076392ba238dfdd46c1ccc787166ac0",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/maintenance_lifecycle_queue_component/control_v2/apply.py",
    "bytes": 49088,
    "sha256": "0a624c6ac44fbff4454bdab4acffc8bdf3eeec083bc17aeee954c756a7864a8d",
    "git_blob": "9fe1328737c972dbcb3ef12632e01cbe3bd2c6b9",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/native_custody_navigation_new_capture_01/authentic/execution-profile-34cc.json",
    "bytes": 2426,
    "sha256": "44e5e3098dd7d7196375937e16634a756aa1e35394ca0fcdfcca54f8b7bc0364",
    "git_blob": "34ccc7f58d43a3cc0cd9e38312a5941791f97ba9",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/native_custody_navigation_new_capture_01/authentic/original-builder-6154.py",
    "bytes": 26847,
    "sha256": "d5737d809edad1f8a76fe89090c65162fe3731ee0bb73eace2a5e9a0557b5608",
    "git_blob": "6154b76231a79853a293901499ff85e6417a152e",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/native_custody_navigation_new_capture_01/emit_constant_builder_port.py",
    "bytes": 6826,
    "sha256": "99d253165fe400c4decf89e9ae77d97dd0d6098cb7c383493d22215ec4dfc6ab",
    "git_blob": "c2419d787fc20bd241ff815a7a702ce912332a15",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/native_custody_navigation_new_capture_01/prepare_new_capture.py",
    "bytes": 27689,
    "sha256": "5ec2bb732783364f871eb9edee221a3e3d820f0bff3a678457f28cb6f294b77c",
    "git_blob": "2b156475057ca31f8286fc732fae260d1ab4086f",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/reference_source_repair_6_control_v2/apply.py",
    "bytes": 46010,
    "sha256": "b46a280cca2120e4552c30a49d27066e619f741e5c78f9b3453cef4a5d179595",
    "git_blob": "3d6c4e2affce8e74e44bf61170302baa445246bb",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/accepted-data/manifest.json",
    "bytes": 16176,
    "sha256": "edf31c4b5da49e4a03c2cd23582d6017ae03205bc2d76c03d9d4500baf454f18",
    "git_blob": "904c696fe928bd721fb25c0920947debd6cd3d03",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/accepted-data/part-01.json",
    "bytes": 585700,
    "sha256": "2d12a1af342d88042cbca20273ae0e96eddc8e380218e5fd553c310538cfa874",
    "git_blob": "440c25356686ac14d3ca67091ce68e08354cba38",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/accepted-data/part-02.json",
    "bytes": 450719,
    "sha256": "3956475b3b22335ab21613866ae88b19e821df7f41234394983df11ccec24478",
    "git_blob": "4ed2270d282d3d7641157f356f2bf7fb8977dd33",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/accepted-data/part-03.json",
    "bytes": 453162,
    "sha256": "cb66bd2ed9111ad3fa74833794c7eaf52a245b402710b3093c10ff2a12ae4ab4",
    "git_blob": "16bce585ebe1f35118b990a70f079a730975d571",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/accepted-data/part-04.json",
    "bytes": 456064,
    "sha256": "62040b916a2fa28ce8f8c994df2734edc22e53dc5f1ba000d23734d49a239f83",
    "git_blob": "1e8d774477e9deb13ec0e3ef5bdf07366724c4f4",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/accepted-data/part-05.json",
    "bytes": 438292,
    "sha256": "b014173f12b9e453ff694777aaeb6889c2216772d1ce4d1f6bb20d39bafbd34f",
    "git_blob": "a4e9282a9b1fd9acd93ef9fc3de904041f769071",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/accepted-data/part-06.json",
    "bytes": 42919,
    "sha256": "0511d6e5575fb0bfb2b176d4bd9fcef433032529473cb1a2937be105845148e7",
    "git_blob": "8a228f0fba25743c3ad1e0202c0630c39d12697b",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/accepted-data/part-07.json",
    "bytes": 814101,
    "sha256": "722733a21335fb5bc106cb53c7273df2ff8dc31ebe2054b01bfb5e541afff27d",
    "git_blob": "6ad751b73419470c69db5c9323f84b0d4a3ff677",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/accepted-data/part-08.json",
    "bytes": 49309,
    "sha256": "fb1f65e0f25d9d6fd5e46d2e84d9581e4e6f761a787beb4e32daeebdbf54c2f7",
    "git_blob": "43c0c759568ca0f6ff1f585736343683781af010",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/apply_template.py",
    "bytes": 100406,
    "sha256": "85a17208073ef900e7549551e71907277708af8c5bb092c564a808451a69d986",
    "git_blob": "c3156dfc5216dabefc4871c3d3970a52adbaed02",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/authentic/bind_fresh_native_evidence.py",
    "bytes": 63096,
    "sha256": "c6933e89a296b23ddddba0e1e1d00c63d00c626ac8215d9ebc7cec7d22c85192",
    "git_blob": "4cee5681e076392ba238dfdd46c1ccc787166ac0",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/authentic/export_original_blobs.py",
    "bytes": 36371,
    "sha256": "cdc18e79400da12f71d75fa2caba6a5a3c69a8545331310248420bd9940c306c",
    "git_blob": "be251592b918ce6e588c3a5f2bed121185ad947b",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/authentic/maintenance_controller.py",
    "bytes": 49088,
    "sha256": "0a624c6ac44fbff4454bdab4acffc8bdf3eeec083bc17aeee954c756a7864a8d",
    "git_blob": "9fe1328737c972dbcb3ef12632e01cbe3bd2c6b9",
    "filesystem_mode": 420
  },
  {
    "path": "/workspace/library-files/.p196-review104/report170_component_preparation/prepare_component.py",
    "bytes": 25838,
    "sha256": "9ab34e2d07cade9a155d05746a8dbcdb346bcdb50200d4df2715492c75b9da64",
    "git_blob": "e3358ae1cb70f2da63f570b39132bd974ef6b14f",
    "filesystem_mode": 420
  }
]''')
TIMEOUTS = {
    'capture-new-source-inputs': 600,
    'emit-constant-only-builder-port': 120,
    'prepare-three-document-clarification': 600,
    'prepare-report170-component': 900,
}
OWNED = False
PHASES = []
WATCHED = {}
C = None
BEFORE = None
SELF_RAW = None

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def identity(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def stamp(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns,
            info.st_ctime_ns, stat.S_IMODE(info.st_mode))

def read(path, mode=None):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'Redirected input: ' + str(path))
    fd = os.open(path, os.O_RDONLY | getattr(os, 'O_NOFOLLOW', 0))
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode), 'Nonregular input: ' + str(path))
        if mode is not None:
            need(stat.S_IMODE(before.st_mode) == mode, 'Input mode differs: ' + str(path))
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            raw = stream.read()
        need(len(raw) == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), 'Input changed during read: ' + str(path))
        return raw, stat.S_IMODE(before.st_mode)
    finally:
        os.close(fd)

def descriptor(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'Redirected artifact: ' + str(path))
    fd = os.open(path, os.O_RDONLY | getattr(os, 'O_NOFOLLOW', 0))
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode), 'Nonregular artifact: ' + str(path))
        sha256 = hashlib.sha256()
        git_blob = hashlib.sha1(b'blob ' + str(before.st_size).encode() + b'\0')
        count = 0
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                count += len(chunk)
                sha256.update(chunk)
                git_blob.update(chunk)
        need(count == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), 'Artifact changed during read: ' + str(path))
        return {'path': str(path), 'bytes': count, 'sha256': sha256.hexdigest(),
                'git_blob': git_blob.hexdigest(), 'filesystem_mode': stat.S_IMODE(before.st_mode)}
    finally:
        os.close(fd)

def strict(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, 'Duplicate JSON key')
            result[key] = value
        return result
    def invalid(value):
        raise ValueError('Nonfinite JSON constant: ' + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + '\n').encode()

def absent(path):
    need(path.resolve(strict=False) == path and not path.exists() and not path.is_symlink(),
         'Output must be absent: ' + str(path))

def put(path, raw):
    need(OWNED and path.is_relative_to(OUT) and path.resolve(strict=False) == path,
         'Output escaped the owned evidence directory')
    path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, 'O_NOFOLLOW', 0), 0o644)
    try:
        with os.fdopen(fd, 'wb', closefd=False) as stream:
            stream.write(raw)
            stream.flush()
            os.fchmod(fd, 0o644)
            os.fsync(fd)
    finally:
        os.close(fd)
    need(read(path, 0o644)[0] == raw, 'Evidence readback differs: ' + str(path))
    return descriptor(path)

def put_json(name, value):
    return put(OUT / name, encoded(value))

def watch(path, expected=None, mode=None):
    raw, permissions = read(path, mode)
    actual = identity(raw)
    if expected is not None:
        wanted = {k: expected[k] for k in ('bytes', 'sha256')}
        wanted['git_blob'] = expected.get('git_blob', expected.get('blob'))
        need(actual == wanted, 'Immutable input differs: ' + str(path))
    record = {'path': str(path), **actual, 'filesystem_mode': permissions}
    if str(path) in WATCHED:
        need(WATCHED[str(path)] == record, 'Observed input changed: ' + str(path))
    WATCHED[str(path)] = record
    return raw

def unchanged_inputs():
    for record in WATCHED.values():
        need(descriptor(Path(record['path'])) == record,
             'A bound input changed: ' + record['path'])

def request_descriptor(path, blob_key=False):
    record = WATCHED[str(path)]
    result = {k: record[k] for k in ('path', 'bytes', 'sha256')}
    result['blob' if blob_key else 'git_blob'] = record['git_blob']
    return result

def capture_module():
    raw = watch(CAPTURE_SOURCE, next(p for p in SOURCE_PINS if p['path'] == str(CAPTURE_SOURCE)), 0o644)
    name = 'p196_source_preparation_capture_primitives'
    module = types.ModuleType(name)
    module.__file__ = str(CAPTURE_SOURCE)
    module.__package__ = ''
    module.__spec__ = importlib.util.spec_from_loader(name, loader=None, origin=str(CAPTURE_SOURCE))
    sys.modules[name] = module
    # Execute exactly the verified source bytes, never a second path read.
    exec(compile(raw, str(CAPTURE_SOURCE), 'exec', dont_inherit=True), module.__dict__)
    return module

def canonical_context():
    context = C.context()
    raw, mode = read(TARGET / MAP, 0o644)
    wanted = C.PINS['map']
    need(identity(raw) == {'bytes': wanted['bytes'], 'sha256': wanted['sha256'],
                           'git_blob': wanted['blob']}, 'Canonical map is outside the recovered source cut')
    context['map'] = identity(raw)
    context['map_mode'] = mode
    return context

def context_record(context):
    return {
        'head_object': context['head_object'],
        'raw_head': {**identity(context['head'][0]), 'filesystem_mode': context['head'][1]},
        'raw_index': {**identity(context['index'][0]), 'filesystem_mode': context['index'][1]},
        'refs': identity(context['refs']),
        'map': {**context['map'], 'filesystem_mode': context['map_mode']},
        'source_tree': EXPECTED_RECOVERY['source_tree'],
        'historical_raw_index_identity_claimed': False,
    }

def guard():
    unchanged_inputs()
    need(canonical_context() == BEFORE, 'Canonical map/index/HEAD/refs changed during preparation')

def run_phase(name, tool, arguments):
    need(name in TIMEOUTS, 'Undeclared preparation phase')
    guard()
    seconds = TIMEOUTS[name]
    python = str(Path(sys.executable).resolve(strict=True))
    child = [python, '-B', str(tool), *arguments]
    command = ['/usr/bin/timeout', '--signal=TERM', '--kill-after=10s', str(seconds + 30) + 's',
               python, '-B', str(RUNNER), '--evidence-dir', str(OUT / 'phases'),
               '--timeout', str(seconds), name, '--', *child]
    environment = {k: v for k, v in os.environ.items()
                   if not k.startswith('GIT_') and k not in {'PYTHONHOME', 'PYTHONPATH'}}
    environment.update(PYTHONOPTIMIZE='0', PYTHONDONTWRITEBYTECODE='1',
                       GIT_OPTIONAL_LOCKS='0', GIT_NO_LAZY_FETCH='1', GIT_NO_REPLACE_OBJECTS='1',
                       GIT_TERMINAL_PROMPT='0', GIT_CONFIG_NOSYSTEM='1',
                       GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_SYSTEM=os.devnull, GIT_ALLOW_PROTOCOL='')
    launch = {'schema': 'p196.source-preparation.phase-launch.v1', 'phase': name,
              'argv': command, 'child_argv': child, 'cwd': str(TARGET),
              'started_at': dt.datetime.now(dt.timezone.utc).isoformat(),
              'python_executable': python, 'python_version': sys.version,
              'python_optimize': sys.flags.optimize, 'bytecode_disabled': sys.dont_write_bytecode,
              'environment_controls': {k: environment[k] for k in
                  ('PYTHONOPTIMIZE', 'PYTHONDONTWRITEBYTECODE', 'GIT_OPTIONAL_LOCKS',
                   'GIT_NO_LAZY_FETCH', 'GIT_NO_REPLACE_OBJECTS', 'GIT_ALLOW_PROTOCOL')},
              'timeout_seconds': seconds, 'outer_timeout_seconds': seconds + 30,
              'returncode': None, 'error': None}
    stdout = OUT / 'launchers' / (name + '.stdout')
    stderr = OUT / 'launchers' / (name + '.stderr')
    start = time.monotonic()
    result = None
    launch_error = None
    try:
        with stdout.open('xb') as output, stderr.open('xb') as errors:
            os.fchmod(output.fileno(), 0o644)
            os.fchmod(errors.fileno(), 0o644)
            try:
                result = subprocess.run(command, cwd=TARGET, env=environment,
                                        stdin=subprocess.DEVNULL, stdout=output, stderr=errors,
                                        check=False)
            finally:
                output.flush()
                errors.flush()
                os.fsync(output.fileno())
                os.fsync(errors.fileno())
        launch['returncode'] = result.returncode
    except BaseException as error:
        launch_error = error
        launch['error'] = {'type': type(error).__name__, 'message': str(error)}
    launch['elapsed_seconds'] = round(time.monotonic() - start, 6)
    launch['finished_at'] = dt.datetime.now(dt.timezone.utc).isoformat()
    for key, path in (('stdout', stdout), ('stderr', stderr)):
        launch[key] = descriptor(path) if path.exists() and not path.is_symlink() else None
    launch_pin = put_json('launchers/' + name + '.json', launch)
    phase_path = OUT / 'phases' / (name + '.json')
    phase_record = {'phase': name, 'launcher': launch_pin, 'receipt': None,
                    'accepted_command_execution': False}
    PHASES.append(phase_record)
    if phase_path.exists() and not phase_path.is_symlink():
        phase_record['receipt'] = descriptor(phase_path)
    need(launch_error is None and result is not None and result.returncode == 0,
         'Preparation phase did not complete successfully: ' + name)
    raw, _ = read(phase_path)
    phase = strict(raw)
    need(phase.get('schema_version') == 1 and phase.get('phase') == name
         and phase.get('status') == 'passed' and phase.get('returncode') == 0
         and phase.get('runner_exit_code') == 0 and phase.get('argv_exact') is True
         and phase.get('argv') == child and phase.get('cwd') == str(TARGET)
         and phase.get('timeout_seconds') == seconds
         and phase.get('interruption_signal') is None,
         'Complete unchanged phase-runner success evidence is absent: ' + name)
    log = descriptor(OUT / 'phases' / (name + '.log'))
    recorded = phase.get('log', {})
    need(recorded.get('path') == name + '.log' and recorded.get('bytes') == log['bytes']
         and recorded.get('sha256') == log['sha256']
         and recorded.get('stream_bytes') == log['bytes']
         and recorded.get('stream_sha256') == log['sha256']
         and recorded.get('file_fsync_succeeded') is True
         and recorded.get('finalization') == 'completed',
         'Complete raw phase log does not match its terminal receipt: ' + name)
    phase_record.update(receipt=descriptor(phase_path), log=log, accepted_command_execution=True)
    guard()

def files_under(root):
    need(root.resolve(strict=True) == root and root.is_dir() and not root.is_symlink(),
         'Prepared output root is absent or redirected: ' + str(root))
    records = []
    for current, directories, files in os.walk(root, followlinks=False):
        parent = Path(current)
        need(parent.resolve(strict=True) == parent, 'Prepared directory redirected')
        for name in directories:
            path = parent / name
            need(not path.is_symlink() and path.is_dir() and path.resolve(strict=True) == path,
                 'Prepared output contains a redirected directory')
        for name in sorted(files):
            records.append(descriptor(parent / name))
    return sorted(records, key=lambda record: record['path'])

def review_file_list(collected, capture_seal_pin, port_pin, documents_pin, report_pin):
    selected = []
    large_custody = []
    report_selected = {
        'preparation-receipt.json', 'control_v2/apply.py',
        'packet/application.json', 'packet/preservation-operations.json',
        'packet/input-identities.json', 'review/map-splices.json',
        'review/prepared-source-pin-spans.json',
    }
    for row in collected:
        path = Path(row['path'])
        role = None
        if path.is_relative_to(CAPTURE):
            role = 'actual capture, prior/original source, selected-row and support custody'
        elif path.is_relative_to(BUILDER_PORT):
            role = 'preliminary constant-only6154 derivative and exact substitutions/inverse; not executable integration approval'
        elif path.is_relative_to(DOC_WORK / 'packet') or path.is_relative_to(DOC_WORK / 'control'):
            role = 'actual three-document before/after/original bodies, spans, rows, pins and prepared control'
        elif path.is_relative_to(REPORT_COMPONENT):
            name = path.relative_to(REPORT_COMPONENT).as_posix()
            if name in {'review/map.before', 'review/map.after-unapplied', 'review/index.before'}:
                large_custody.append({**row,
                    'review_representation': 'Identity and genuine full artifact path only; complete bytes remain in the outer source artifact.'})
            if name in report_selected or name.startswith('packet/provenance/'):
                role = 'actual170 prepared control, preservation operations, source pins and genuine original-input proof'
        if role:
            selected.append({**row, 'review_role': role, 'complete_body_embedded': False})
    value = {
        'schema': 'p196.source-preparation.bounded-review-file-list.v1',
        'status': 'ACTUAL_PREPARED_INPUTS_AWAITING_INDEPENDENT_REVIEW',
        'capture_seal': capture_seal_pin, 'constant_port': port_pin,
        'three_document_receipt': documents_pin, 'report170_receipt': report_pin,
        'files': selected, 'file_count': len(selected),
        'full_map_and_raw_index_custody': large_custody,
        'representation': 'This is a bounded file list, not a complete-body review carrier. Every listed file has a genuine full path, size, mode, SHA256 and Git blob. The outer workflow retains the entire fresh workspace. Transport must read complete bytes from those actual artifacts; no truncation or descriptor is a substitute for a body.',
        'review_focus': [
            'Actual NEW capture preserves historical34cc support. The constant-only builder derivative remains preliminary and cannot be executed before a separately reviewed stage-profile/Fresh4 successor.',
            'Three actual source replacements and original517 preservation compositions; prepared transaction remains unapplied.',
            'Actual170 payload/control bindings, appended preservation rows, original11 context proof and source pins; prepared transaction remains unapplied.',
        ],
        'accepted_data_reuse': 'The159 complete UTF-8 bodies and11 original opaque bodies are bound by the prepared170 manifest/input pins and complete outer artifact; their earlier DATA review is not repeated here.',
        'actual_independent_component_acceptance': None,
    }
    raw = encoded(value)
    need(len(raw) < 450000, 'Review file list exceeded its declared bound; preserve full outputs without truncation')
    return put(OUT / 'bounded-review-files.json', raw)

def bind_json(path):
    raw = watch(path)
    return strict(raw), descriptor(path)

def bind_materializer_sources(recovery):
    need(recovery.get('input_files_unchanged') is True,
         'Materializer did not recheck its exact original extracted inputs')
    request_pin = recovery.get('request')
    need(type(request_pin) is dict
         and set(request_pin) == {'path', 'bytes', 'sha256', 'git_blob'}
         and type(request_pin['path']) is str, 'Actual materializer request descriptor is absent')
    request_path = Path(request_pin['path'])
    need(request_path.is_absolute() and request_path.is_relative_to(R)
         and not request_path.is_relative_to(TARGET) and not request_path.is_relative_to(OUT),
         'Materializer request custody overlaps a protected output')
    request = strict(watch(request_path, request_pin))
    need(request.get('schema') == 'p196.genuine-source-artifact-materialization.request.v1'
         and request.get('repository') == 'taco-jpg/p196-algorithm'
         and type(request.get('extracted_root')) is str,
         'Actual materializer request interface differs')
    extracted = Path(request['extracted_root'])
    need(extracted.is_absolute() and extracted.resolve(strict=True) == extracted
         and extracted.is_dir() and extracted.is_relative_to(SOURCE_ARTIFACT_MEMBERS),
         'Materializer source root is outside the original extracted artifact')
    pins = recovery.get('extracted_input_pins')
    need(type(pins) is dict and pins == request.get('files'),
         'Materializer receipt and exact request disagree on original input custody')
    result = {}
    bindings = {
        'source_spec': ('inputs/' + C.PINS['source_spec']['blob'], C.PINS['source_spec']),
        'native_inventory': ('inputs/native-inventory.json', C.PINS['inventory']),
    }
    for name, (relative, expected) in bindings.items():
        record = pins.get(name)
        need(type(record) is dict and set(record) == {'path', 'bytes', 'sha256', 'git_blob'}
             and type(record['path']) is str, 'Missing actual source descriptor: ' + name)
        path = Path(record['path'])
        need(path == extracted / relative, 'Original materializer-relative member differs: ' + name)
        raw = watch(path, record)
        need(identity(raw) == {'bytes': expected['bytes'], 'sha256': expected['sha256'],
                               'git_blob': expected['blob']},
             'Original materialized source identity differs: ' + name)
        result[name] = path
    return request_path, result['source_spec'], result['native_inventory']

def prepare():
    global OWNED, C, BEFORE, SELF_RAW
    need(sys.flags.optimize == 0 and sys.dont_write_bytecode,
         'Use nonoptimized Python with explicit -B')
    need(Path(__file__).absolute() == SELF and SELF.resolve(strict=True) == SELF,
         'Coordinator source location differs')
    SELF_RAW = watch(SELF, mode=0o644)
    for path in (R, TARGET, HERE, OUT, CAPTURE_WORK, DOC_WORK, REPORT_WORK):
        need(path.is_absolute() and path.resolve(strict=False) == path, 'Redirected fixed ancestry')
    for protected in (TARGET, INTAKE, HERE / 'materialization', CAPTURE_WORK, DOC_WORK, REPORT_WORK):
        need(not OUT.is_relative_to(protected) and not protected.is_relative_to(OUT),
             'Coordinator output overlaps another protected scope')
    for path in (OUT, CAPTURE, BUILDER_PORT, DOC_WORK / 'packet', DOC_WORK / 'control',
                 DOC_WORK / 'RECOVERY.md', REPORT_COMPONENT):
        absent(path)
    OUT.mkdir(mode=0o700)
    OWNED = True
    (OUT / 'requests').mkdir()
    (OUT / 'launchers').mkdir()
    for pin in SOURCE_PINS:
        watch(Path(pin['path']), pin, pin['filesystem_mode'])
    C = capture_module()
    recovery_raw = watch(MATERIALIZER_RECEIPT)
    recovery = strict(recovery_raw)
    need(recovery.get('schema') == 'p196.genuine-source-artifact-materialization-receipt.v1',
         'An actual genuine-source materializer receipt is required')
    for key, expected in EXPECTED_RECOVERY.items():
        value = recovery.get(key)
        need(type(value) is type(expected) and value == expected,
             'Materializer did not establish the required source cut: ' + key)
    materializer_request_path, spec_path, inventory_path = bind_materializer_sources(recovery)
    intake_raw = watch(INTAKE_RECEIPT)
    intake = strict(intake_raw)
    need(intake.get('schema') == 'p196.continuation-artifact-intake.v1'
         and intake.get('executed') is True and intake.get('status') == 'passed',
         'A genuine successful two-artifact intake is required')
    artifacts = intake.get('artifacts')
    need(type(artifacts) is list and len(artifacts) == 2
         and {item.get('label') for item in artifacts} == {'source-recovery', 'new-eleven'}
         and all(item.get('status') == 'AUTHENTICATED_BYTES_EXTRACTED_NOT_EXECUTED'
                 for item in artifacts), 'Source-only intake artifact scope differs')
    BEFORE = canonical_context()
    entries = C.index_rows()
    need(len(entries) == 19091 and entries == C.tree_rows(EXPECTED_RECOVERY['source_tree']),
         'Current complete index differs from the genuine restored89f8 tree')
    put_json('runtime-input-bindings.json', {
        'schema': 'p196.source-preparation.runtime-input-bindings.v1',
        'coordinator': identity(SELF_RAW), 'runtime_inputs': list(WATCHED.values()),
        'materializer_receipt': request_descriptor(MATERIALIZER_RECEIPT),
        'materializer_request': request_descriptor(materializer_request_path),
        'actual_extracted_source_inputs': {
            'source_spec': request_descriptor(spec_path),
            'native_inventory': request_descriptor(inventory_path)},
        'intake_receipt': request_descriptor(INTAKE_RECEIPT),
        'before': context_record(BEFORE),
        'actual_runtime_observation': True, 'actual_native_acceptance': None,
        'existing_capture_identity_recreated': False, 'existing_NAV02_identity_recreated': False})
    capture_request = {
        'schema': 'p196.native-custody-new-capture.request.v1',
        'source_spec': request_descriptor(spec_path, True),
        'recovery_receipt': request_descriptor(MATERIALIZER_RECEIPT, True),
        'receipt_field_paths': {key: [key] for key in EXPECTED_RECOVERY},
        'inventory': request_descriptor(inventory_path, True),
        'execution_profile': request_descriptor(PROFILE, True)}
    capture_request_path = OUT / 'requests/capture.json'
    capture_request_pin = put(capture_request_path, encoded(capture_request))
    watch(capture_request_path)
    run_phase('capture-new-source-inputs', CAPTURE_SOURCE,
              ['--request', str(capture_request_path), '--request-sha256', capture_request_pin['sha256']])
    capture_seal, capture_seal_pin = bind_json(CAPTURE / 'capture-seal.json')
    need(capture_seal.get('schema') == 'p196.native-custody-navigation.NEW-capture-seal.v1'
         and capture_seal.get('status') == 'COMPLETE_SOURCE_CAPTURE_ONLY'
         and capture_seal.get('source_tree') == EXPECTED_RECOVERY['source_tree']
         and capture_seal.get('source_map_index_refs_unchanged') is True
         and capture_seal.get('native_input_count') == 7665
         and capture_seal.get('canonical_writes') == 0 and capture_seal.get('native_runs') == 0
         and capture_seal.get('independent_component_acceptance') == 'PENDING',
         'Capture did not produce the required source-only seal')
    run_phase('emit-constant-only-builder-port', EMITTER,
              ['--original-builder', str(ORIGINAL_BUILDER),
               '--capture-seal-sha256', capture_seal_pin['sha256']])
    port, port_pin = bind_json(BUILDER_PORT / 'constant-port.json')
    need(port.get('schema') == 'p196.native-custody-navigation.NEW-capture-builder-port.v1'
         and port.get('status') == 'SOURCE_PORT_UNEXECUTED_PENDING_ACTUAL_COMPONENT_REVIEW'
         and port.get('complete_forward_inverse_verified') is True
         and port.get('all_other_source_bytes_unchanged') is True
         and port.get('changed_constants') == ['WORK', 'CAPTURE_SHA']
         and port.get('shared_builder_functions_changed') is False
         and port.get('transaction_source_changed') is False
         and port.get('builder_runs') == 0 and port.get('native_runs') == 0
         and port.get('canonical_writes') == 0,
         'Constant-only builder port evidence differs')
    run_phase('prepare-three-document-clarification', DOC_PREPARER, [])
    documents, documents_pin = bind_json(DOC_WORK / 'packet/receipt.json')
    need(documents.get('schema') == 'p196.navigation-snapshot-clarification.preparation.v1'
         and documents.get('status') == 'PREPARED_UNAPPLIED_PENDING_INDEPENDENT_REVIEW'
         and documents.get('source_changes') == 3 and documents.get('source_spans') == 8
         and documents.get('baseline_edit_row_replacements') == 3
         and documents.get('new_files_row_replacements') == 0
         and documents.get('canonical_guards_unchanged') is True
         and documents.get('canonical_application') is False
         and documents.get('tests_or_native_runs') == 0,
         'Three-document preparation did not remain within its accepted source scope')
    report_request = {
        'schema': 'p196.report170.preparation-request.v1',
        'source_recovery_receipt': request_descriptor(MATERIALIZER_RECEIPT),
        'intake_receipt': request_descriptor(INTAKE_RECEIPT),
        'native_inventory': request_descriptor(inventory_path)}
    report_request_path = OUT / 'requests/report170.json'
    report_request_pin = put(report_request_path, encoded(report_request))
    watch(report_request_path)
    run_phase('prepare-report170-component', REPORT_PREPARER,
              ['--request', str(report_request_path), '--request-sha256', report_request_pin['sha256']])
    report, report_pin = bind_json(REPORT_COMPONENT / 'preparation-receipt.json')
    need(report.get('schema') == 'p196.report170.actual-preparation.v1'
         and report.get('executed') is True and report.get('status') == 'PREPARED_UNAPPLIED'
         and report.get('payloads') == 170 and report.get('payload_bytes') == 6094040
         and report.get('original_reports') == 168 and report.get('new_metadata') == 2
         and report.get('native_inputs') == 7665
         and all(report.get(key) == 0 for key in
                 ('canonical_writes', 'canonical_object_imports', 'staging_calls',
                  'transaction_calls', 'native_runs', 'tests_run', 'remote_refs_changed'))
         and report.get('actual_independent_component_review') is None
         and report.get('canonical_application') is None,
         'NEW170 preparation did not remain unapplied and source-only')
    need(report.get('actual_source_recovery_receipt') == identity(recovery_raw)
         and report.get('actual_artifact_intake_receipt') == identity(intake_raw),
         'NEW170 preparation consumed different genuine input receipts')
    guard()
    output_roots = [CAPTURE, BUILDER_PORT, DOC_WORK / 'packet', DOC_WORK / 'control', REPORT_COMPONENT]
    collected = []
    for root in output_roots:
        collected.extend(files_under(root))
    collected.append(descriptor(DOC_WORK / 'RECOVERY.md'))
    need(len({row['path'] for row in collected}) == len(collected), 'Duplicate collected artifact')
    for row in collected:
        need(descriptor(Path(row['path'])) == row, 'Prepared artifact changed before collection sealing')
    collection = put_json('prepared-output-collection.json', {
        'schema': 'p196.source-preparation.prepared-output-collection.v1',
        'status': 'ACTUAL_PREPARED_OUTPUTS_UNAPPLIED',
        'roots': [str(path) for path in output_roots], 'files': collected,
        'file_count': len(collected), 'total_bytes': sum(row['bytes'] for row in collected),
        'custody': 'Complete bodies remain at the recorded local paths for the outer artifact uploader. This JSON contains identities, not reconstructed or embedded complete map/index bodies.',
        'applier_invocations': 0, 'builder_invocations': 0,
        'actual_independent_component_acceptance': None})
    review_files = review_file_list(collected, capture_seal_pin, port_pin, documents_pin, report_pin)
    guard()
    terminal = {
        'schema': 'p196.source-preparation.coordinator-receipt.v1',
        'executed': True, 'status': 'PREPARED_UNAPPLIED',
        'source': identity(SELF_RAW), 'expected_source_cut': EXPECTED_RECOVERY,
        'actual_materializer_receipt': request_descriptor(MATERIALIZER_RECEIPT),
        'actual_materializer_request': request_descriptor(materializer_request_path),
        'actual_intake_receipt': request_descriptor(INTAKE_RECEIPT),
        'phase_order': list(TIMEOUTS), 'phases': PHASES,
        'capture_seal': capture_seal_pin, 'constant_builder_port': port_pin,
        'three_document_preparation': documents_pin, 'report170_preparation': report_pin,
        'prepared_output_collection': collection,
        'bounded_review_files': review_files,
        'before': context_record(BEFORE), 'after': context_record(canonical_context()),
        'canonical_map_index_HEAD_refs_unchanged': True,
        'native_input_count': 7665,
        'native_input_evidence': 'The unchanged capture and NEW170 preparers each bind the genuine frozen inventory to current worktree/index inputs; no native run is performed.',
        'canonical_writes': 0, 'applier_invocations': 0, 'builder_invocations': 0,
        'native_runs': 0, 'fixture_runs': 0, 'ref_writes': 0,
        'artifact_downloads': 0, 'materializer_invocations': 0, 'history_collector_invocations': 0,
        'three_document_static_control_compilation': 'Performed only by the unchanged95c preparer as its existing source-port check; no transaction fixture executed.',
        'actual_independent_component_acceptance': None, 'actual_native_acceptance': None,
        'capture_profile_role': 'Exact34ccc historical support; no provider-success or native-acceptance claim.',
        'builder_port_eligibility': 'PRELIMINARY_UNUSABLE_PENDING_SEPARATELY_REVIEWED_STAGE_PROFILE_AND_FRESH4_SUCCESSOR',
        'future_stage_profile_identity': None, 'future_Fresh4_successor_identity': None,
        'original_cef7_or_NAV02_identity_claimed': False,
        'future_action_owner': 'Root obtains actual component review before any application; Organizer99 owns native continuation and final publication.',
        'P196': 'UNRESOLVED'}
    put_json('receipt.json', terminal)
    print(json.dumps({'status': terminal['status'], 'receipt': str(OUT / 'receipt.json'),
                      'receipt_identity': descriptor(OUT / 'receipt.json'),
                      'collection': collection, 'canonical_writes': 0}, sort_keys=True))

def main():
    try:
        prepare()
        return 0
    except BaseException as error:
        observed = None
        unchanged = None
        observation_error = None
        if C is not None and BEFORE is not None:
            try:
                current = canonical_context()
                observed = context_record(current)
                unchanged = current == BEFORE
            except BaseException as context_error:
                observation_error = {'type': type(context_error).__name__, 'message': str(context_error)}
        failure = {
            'schema': 'p196.source-preparation.coordinator-failure.v1',
            'executed': True, 'status': 'FAILED_UNAPPLIED',
            'error': {'type': type(error).__name__, 'message': str(error),
                      'traceback': traceback.format_exc()},
            'completed_or_attempted_phases': PHASES,
            'canonical_context_unchanged_observation': unchanged,
            'actual_after_context': observed, 'context_observation_error': observation_error,
            'partial_outputs_retained': OWNED, 'successful_preparation_claimed': False,
            'canonical_writes_requested': 0, 'applier_invocations': 0, 'builder_invocations': 0,
            'native_runs': 0, 'actual_independent_component_acceptance': None}
        if OWNED:
            try:
                put_json('failure.json', failure)
            except BaseException as capture_error:
                failure['failure_receipt_error'] = {
                    'type': type(capture_error).__name__, 'message': str(capture_error)}
        print(json.dumps(failure, sort_keys=True), file=sys.stderr)
        return 1

if __name__ == '__main__':
    raise SystemExit(main())
