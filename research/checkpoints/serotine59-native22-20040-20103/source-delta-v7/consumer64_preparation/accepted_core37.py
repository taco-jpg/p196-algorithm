#!/usr/bin/env python3
"""Restore the exact accepted OriginalCore37 pair without native execution."""
from pathlib import Path
import hashlib
import json
import re
import continuation_inputs as inputs

RECEIPT_SHA256 = '8298c260b0f779da5ed1d73b5bb668b02a800df2517405c82895692064a9016e'
SOURCE_SHA256 = '9bef19e3e24bb56ea5495e529ad2eb1d2cde9c9c95efd369b2c5f3d7b0e2b358'
OBJECT_SHA256 = 'b23a550857a0463d5638161c21e5ce23726756a4114684561804ac3dc1cee0ff'
MODULE = 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalCore37'
INTAKE_SHA256 = 'ebbe6d52172d68fc5d50c03fab25302f3558c6128a5618c70f20086d0cd00779'
RUNNER_SHA256 = 'f03d24cc0e5eeca67b199de227bf1cd300eabdaac72478a1d91bb6c844827514'
HELPER_SHA256 = 'c457f8e8ade39d7d8b1bf011634d1158f9dafd2c8d8fe169ff8c6c4c6239337c'
CHECKER_SHA256 = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
AXIOM_RECORD = re.compile(r"'([^']+)'(?: depends on axioms:\s*\[([^\]]*)\]| (does not depend on any axioms))")


def restore(package, envroot, run, dependencies, expected_limits, lean_pin):
    # The calling intake pins this descriptor before restoration/native execution.
    binding_path = Path(__file__).resolve().parent.parent / 'Core37_ACCEPTED.json'
    binding_raw = binding_path.read_bytes()
    binding = json.loads(binding_raw)
    inputs.require(binding['schema'] == 'p196-r59-core37-accepted-package-binding-v1'
                   and binding['status'] == 'ACTUAL_ACCEPTED'
                   and binding['module'] == MODULE
                   and binding['source_sha256'] == SOURCE_SHA256
                   and binding['object_sha256'] == OBJECT_SHA256
                   and binding['receipt_sha256'] == RECEIPT_SHA256
                   and binding['workflow_run_id'] == 51663458755
                   and binding['job_id'] == 159698081312
                   and binding['original_artifact_id'] == 17799133673
                   and binding['workflow_head_sha'] == 'd202dd65c38c096f74face58ab01d9eb91d5a812',
                   'Accepted Core37 descriptor has a different proof identity')
    archive = inputs.PinnedArchive(package, binding['package_sha256'], binding['package_bytes'], 'tar')
    try:
        manifest_raw = archive.read('MANIFEST.json', binding['manifest_sha256'])
        manifest = json.loads(manifest_raw)
        rows = manifest['files']
        index = {row['path']: row for row in rows}
        inputs.require(len(rows) == len(index) == binding['manifest_file_count']
                       and set(archive.records) == set(index) | {'MANIFEST.json'},
                       'Accepted Core37 package member set differs')
        inputs.require(manifest['original_run_id'] == 51663458755
                       and manifest['original_job_id'] == 159698081312
                       and manifest['original_artifact_id'] == 17799133673,
                       'Accepted Core37 original execution coordinates differ')
        for name, row in index.items():
            archive.read(name, row['sha256'], row['bytes'])

        def member(name):
            row = index[name]
            return archive.read(name, row['sha256'], row['bytes'])

        receipt_raw = archive.read('artifact/gate/receipt.json', RECEIPT_SHA256)
        receipt = json.loads(receipt_raw)
        inputs.require(receipt['schema'] == 'p196-serotine59-originalcore37-gate-v1'
                       and receipt['status'] == 'PASS' and receipt['phase'] == 'complete'
                       and receipt['module'] == MODULE,
                       'Accepted Core37 receipt has a different target or status')
        inputs.require(receipt['source_sha256'] == SOURCE_SHA256
                       and receipt['object_sha256'] == receipt['compiled_object_sha256'] == OBJECT_SHA256
                       and receipt['intake_sha256'] == INTAKE_SHA256
                       and receipt['gate_script_sha256'] == RUNNER_SHA256
                       and receipt['input_controller_sha256'] == HELPER_SHA256,
                       'Accepted Core37 input/object provenance differs')
        inputs.require(receipt['limits'] == expected_limits
                       and receipt['tools']['lean_sha256'] == lean_pin
                       and receipt['tools']['checker_sha256'] == CHECKER_SHA256
                       and receipt['checker_binding']['binary_sha256'] == CHECKER_SHA256
                       and receipt['checker_binding']['official_commit'] == CHECKER_COMMIT,
                       'Accepted Core37 tool/resource identities differ')
        inputs.require(receipt['dependencies'] == dependencies and len(dependencies) == 106,
                       'Accepted Core37 source/object dependency closure differs')
        prior = receipt['originalbindings37_prerequisite']
        inputs.require(receipt['accepted_bindings37_controller_sha256']
                       == '5ef93b2e126cf0242b99a91fa07475ca29658040fb64be34b9167f9882859fc6'
                       and prior['status'] == 'ACTUAL_ACCEPTED_OBJECT_RESTORED'
                       and prior['receipt_sha256']
                       == '93fb1c6bda7147a76e4dc719e1d1e3ad16988090afc5bb4554f749ca0f2a870b'
                       and prior['object_sha256']
                       == '30dc256def6a3b5d3ab890d1f84d8d291d1ff7690255f4250714bf157af48201'
                       and prior['new_native_calls'] == 0,
                       'Accepted Core37 original Bindings37 dependency differs')
        intake_raw = archive.read('intake/intake.json', INTAKE_SHA256)
        intake = json.loads(intake_raw)
        endpoints = intake['endpoints']
        inputs.require(len(endpoints) == len(set(endpoints)) == 3
                       and receipt['endpoint_count'] == 3
                       and receipt['endpoints'] == endpoints,
                       'Accepted Core37 exact3 endpoint inventory differs')
        endpoint_pin = hashlib.sha256(json.dumps(endpoints, separators=(',', ':')).encode()).hexdigest()
        inputs.require(endpoint_pin == intake['endpoint_sequence_sha256']
                       == receipt['endpoint_sequence_sha256'],
                       'Accepted Core37 endpoint sequence identity differs')
        expected_audit = ('import ' + MODULE + '\n\n' +
                          '\n'.join('#print axioms ' + name for name in endpoints) + '\n').encode()
        audit_raw = member('artifact/gate/ImportedAudit.lean')
        inputs.require(audit_raw == expected_audit
                       and hashlib.sha256(audit_raw).hexdigest() == receipt['audit_source_sha256'],
                       'Accepted Core37 imported audit source differs')
        rel = MODULE.replace('.', '/')
        source_raw = archive.read('artifact/gate/lean_env/' + rel + '.lean', SOURCE_SHA256, 17756)
        object_raw = archive.read('artifact/gate/lean_env/' + rel + '.olean', OBJECT_SHA256, 414656)
        stages = receipt['stages']
        inputs.require(len(stages) == 3 and [s['stage'] for s in stages] == ['compile', 'replay', 'audit'],
                       'Accepted Core37 actual stage order differs')
        old_env = Path(receipt['work_dir']) / 'lean_env'
        old_target = old_env / (rel + '.lean')
        old_object = old_env / (rel + '.olean')
        commands = {
            'compile': [receipt['tools']['lean'], '-j1', '-s65536', '-DwarningAsError=true',
                        '-o', str(old_object), str(old_target)],
            'replay': [receipt['tools']['checker'], '--verbose', MODULE],
            'audit': [receipt['tools']['lean'], '-j1', '-s65536', '-DwarningAsError=true',
                      str(Path(receipt['work_dir']) / 'ImportedAudit.lean')],
        }
        logs = {}
        for number, stage in enumerate(stages):
            name = stage['stage']
            inputs.require(stage['status'] == 'PASS' and stage['mode'] == 'EXECUTED'
                           and stage['exit_code'] == 0 and stage['timeout'] is False
                           and stage['source_unchanged'] is True
                           and stage['dependencies_unchanged'] is True
                           and stage['compiled_object_match'] is True
                           and stage['object_after'] == OBJECT_SHA256
                           and stage['object_before'] == (None if number == 0 else OBJECT_SHA256)
                           and stage['command'] == commands[name] and stage['cwd'] == str(old_env),
                           'Accepted Core37 stage continuity differs: ' + name)
            logs[name] = archive.read('artifact/gate/' + name + '.log', stage['log_sha256'])
        audit_text = logs['audit'].decode()
        matches = list(AXIOM_RECORD.finditer(audit_text))
        inputs.require([m.group(1) for m in matches] == endpoints
                       and not AXIOM_RECORD.sub('', audit_text).strip(),
                       'Accepted Core37 actual imported audit output differs')
        axioms = {m.group(1): ([] if m.group(3) else [a.strip() for a in m.group(2).split(',') if a.strip()])
                  for m in matches}
        inputs.require(axioms == receipt['axioms']
                       and all(set(values) <= {'propext', 'Classical.choice', 'Quot.sound'}
                               for values in axioms.values()),
                       'Accepted Core37 axiom evidence differs')
        for suffix, raw, pin in [('.lean', source_raw, SOURCE_SHA256), ('.olean', object_raw, OBJECT_SHA256)]:
            destination = envroot / (rel + suffix)
            destination.parent.mkdir(parents=True, exist_ok=True)
            with destination.open('xb') as stream:
                stream.write(raw)
            destination.chmod(0o444)
            dependencies[rel + suffix] = pin
        evidence = run / 'prerequisite/OriginalCore37'
        evidence.mkdir(parents=True, exist_ok=False)
        preserved = {'MANIFEST.json': manifest_raw, 'receipt.json': receipt_raw,
                     'intake.json': intake_raw, 'ImportedAudit.lean': audit_raw,
                     'Core37_ACCEPTED.json': binding_raw,
                     **{name + '.log': raw for name, raw in logs.items()}}
        pins = {}
        for name, raw in preserved.items():
            path = evidence / name
            with path.open('xb') as stream:
                stream.write(raw)
            path.chmod(0o444)
            pins[str(path)] = hashlib.sha256(raw).hexdigest()
        return {
            'record': {'status': 'ACTUAL_ACCEPTED_OBJECT_RESTORED', 'module': MODULE,
                       'package_sha256': binding['package_sha256'], 'package_bytes': binding['package_bytes'],
                       'manifest_sha256': binding['manifest_sha256'], 'receipt_sha256': RECEIPT_SHA256,
                       'source_sha256': SOURCE_SHA256, 'object_sha256': OBJECT_SHA256,
                       'endpoint_count': 3, 'original_run_id': 51663458755,
                       'original_job_id': 159698081312, 'original_artifact_id': 17799133673,
                       'new_native_calls': 0},
            'evidence_pins': pins,
        }
    finally:
        archive.archive.close()
