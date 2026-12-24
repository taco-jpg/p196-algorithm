#!/usr/bin/env python3
"""Held exact three-module original-binding gate; default source checks only."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import re
from portable_common import (ALLOWED_AXIOMS, LIMITS, PREFIX, STRICT_FLAGS, audit_text,
    file_sha, imports, pin, require, safe_member, save_json, source_endpoints, uncomment, verify)
from stage_engine import Gate as StageGate, STAGES, child_identity, link, now
from restore_inputs import restore_accepted_dependencies, restore_prerequisites, write_exact

MODULES = [PREFIX + name for name in ['SavedInitialBindings19912_19975',
    'SavedGlobalBindings19912_19975', 'SavedCoreConsequences19912_19975']]
SOURCES = ['79fcc34299502b8e5b796727cccc5cb828215656df8f5194a42dbb90a0c727a2',
           '8e6aab3bceae4ac13142f58c57bdb3fe4e610b52857ea3d168b7412a5e9feae9',
           'd16e86e83e3d7374fe3737f1d01a3ea79fc9a168d24c4fd337e3e24e91cf5ad0']

class Gate(StageGate):
    def __init__(self, args):
        super().__init__(args)
        self.input_archives = {}
        self.report.update(schema='p196-r60-original-bindings-three-module-gate-v1',
            target_endpoint_count=1120, accepted_dependencies_reexecuted=0)

    def preflight(self):
        require(__debug__, 'retained accepted-export assertions enabled')
        require(self.p['schema'] == 'p196-r60-original-bindings-held-v1', 'exact profile schema')
        require([row['module'] for row in self.p['targets']] == self.p['native_scope'] == MODULES,
                'only three original-binding modules may execute')
        require([row['source']['sha256'] for row in self.p['targets']] == SOURCES and
                [len(row['endpoints']) for row in self.p['targets']] == [605, 513, 2], 'unchanged1120 source endpoints')
        require(self.p['maximum_new_native_processes'] == 9 and self.p['target_endpoint_count'] == 1120,
                'nine-stage maximum scope')
        require(self.p['strict_flags'] == STRICT_FLAGS and self.p['resource_limits'] == LIMITS and
                self.p['allowed_axioms'] == sorted(ALLOWED_AXIOMS), 'reviewed strict controls')
        for name, expected in self.p['prepared_files'].items():
            safe_member(name)
            verify(self.bundle / name, expected)
        for spec in self.p['accepted_packages'].values():
            verify(self.bundle / spec['file'], spec)
        for spec in self.p['result_artifacts'].values():
            if spec is not None and 'file' in spec:
                verify(self.bundle / spec['file'], spec)
        self.restoration = json.loads((self.bundle / self.p['restoration_manifest']['file']).read_text())
        self.catalog = json.loads((self.bundle / self.p['import_catalog']['file']).read_text())
        require(self.catalog['new_targets'] == self.p['targets'] and
                self.catalog['pending_or_recent_prerequisites'] == self.p['prerequisites'], 'exact target/import catalog')
        require([row['module'] for row in self.catalog['accepted_custom']] == self.p['accepted_custom_modules'] and
                len(self.p['accepted_custom_modules']) == 35 and
                set(self.p['accepted_custom_modules']) == {row['module'] for row in self.restoration['modules']}
                    - {PREFIX + 'SavedRupDirect19864'}, 'only unused19864 omitted from accepted closure')
        for row in self.p['targets']:
            source = self.bundle / row['source_file']
            verify(source, row['source'])
            text = source.read_text()
            require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b|#eval|skipKernelTC',
                                  uncomment(text)), 'unchecked new source command')
            require(imports(text) == row['imports'] and source_endpoints(text) == row['endpoints'], 'source endpoint/import contract')
        for row in self.p['targets'] + self.p['prerequisites']:
            verify(self.bundle / row['audit_file'], row['audit'])
            require((self.bundle / row['audit_file']).read_text() == audit_text(row['module'], row['endpoints']),
                    'exact imported audit source')
        unresolved = [row['module'] for row in self.p['prerequisites'] if row['object'] is None]
        require(unresolved == self.p['pending_result_modules'], 'truthful unresolved prerequisite inventory')
        if self.args.execute:
            self.require_ready()

    def require_ready(self):
        require(self.args.pins_sha256 == self.pins_sha, 'explicit reviewed profile digest')
        require(not self.p['preparation_hold'] and bool(self.p['coordination_reference']), 'original-binding profile remains held')
        require(not self.p['pending_result_modules'] and len(self.p['prerequisites']) == 11 and
                all(row['object'] is not None and row['source_member'] and row['object_member']
                    for row in self.p['prerequisites']) and
                all(spec is not None for spec in self.p['result_artifacts'].values()), 'all actual prerequisite acceptances required')
        review_spec = self.p['independent_review']
        require(review_spec is not None and review_spec['status'] == 'PASS_RESOLVED_ORIGINAL_BINDINGS_STATIC_REVIEW',
                'resolved exact-profile independent review required')
        verify(self.bundle / review_spec['file'], review_spec)
        review = json.loads((self.bundle / review_spec['file']).read_text())
        require(review['status'] == review_spec['status'] and
                review['reviewed_pins_sha256'] == self.p['held_profile_sha256'] and
                review['native_processes'] == review['network_requests'] == 0, 'exact independent review scope')
        held_path = self.bundle / self.p['held_profile_file']
        require(file_sha(held_path) == self.p['held_profile_sha256'], 'original reviewed held profile')
        held = json.loads(held_path.read_text())
        changes = {'preparation_hold', 'coordination_reference', 'independent_review',
                   'held_profile_file', 'held_profile_sha256'}
        require(set(held) == set(self.p) and held['preparation_hold'] is True and
                all(held[key] == self.p[key] for key in held if key not in changes), 'release cannot alter reviewed inputs')

    def artifact_path(self, label, spec):
        if label in self.input_archives:
            return self.input_archives[label]
        if 'file' in spec:
            path = self.bundle / spec['file']
            verify(path, spec)
            require(spec['sha256'] == spec['zip_sha256'], 'same bundled actual artifact')
        else:
            metadata = self.api('/actions/artifacts/' + str(spec['artifact_id']))
            run = self.api('/actions/runs/' + str(spec['run_id']))
            require(metadata['id'] == spec['artifact_id'] and metadata['name'] == spec['artifact_name'] and
                    metadata['size_in_bytes'] == spec['bytes'] and metadata['digest'] == 'sha256:' + spec['zip_sha256'] and
                    metadata['workflow_run']['id'] == spec['run_id'] and
                    metadata['workflow_run']['head_sha'] == spec['source_commit'], 'actual accepted artifact metadata')
            require(run['id'] == spec['run_id'] and run['head_sha'] == spec['source_commit'] and
                    run['run_attempt'] == spec['run_attempt'] and run['status'] == 'completed' and
                    run['conclusion'] == spec['expected_conclusion'], 'actual whole-workflow facts')
            save_json(self.output / 'input_metadata' / (label + '.artifact.json'), metadata)
            save_json(self.output / 'input_metadata' / (label + '.run.json'), run)
            path = self.download(label, spec)
        self.input_archives[label] = path
        return path

    def execute(self):
        self.require_ready()
        self.work.mkdir(parents=True, exist_ok=True)
        self.output.mkdir(parents=True, exist_ok=True)
        require(self.work.stat().st_dev == self.output.stat().st_dev, 'one hardlink device')
        with (self.output / 'native.lock').open('a+') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            for path in self.output.glob('stages/*/*/attempt_*/receipt.json'):
                old = json.loads(path.read_text())
                if old.get('status') == 'RUNNING' and old.get('boot_id') == self.boot and old.get('native_pid'):
                    identity = child_identity(old['native_pid'])
                    require(identity is None or (old.get('native_pid_start_ticks') is not None and
                            identity != old['native_pid_start_ticks']), 'earlier native child still live')
            self.save()
            save_json(self.output / 'pins.json', self.p)
            self.first_hosted_run_only()
            self.restore_or_reuse_runtime()
            self.object_root = self.work / 'objects'
            self.object_root.mkdir(parents=True, exist_ok=True)
            require(not any(path.is_symlink() for path in [self.object_root, *self.object_root.parents]), 'one real package root')
            restore_accepted_dependencies(self)
            restore_prerequisites(self)
            require(len(self.known) == 46, '35 existing and11 accepted result imports before new proofs')
            for row in self.p['targets']:
                require(row['module'] not in self.known, 'accepted module cannot enter native schedule')
                target = (self.object_root / row['module'].replace('.', '/')).with_suffix('.lean')
                write_exact(target, (self.bundle / row['source_file']).read_bytes())
                owned, stages = None, []
                for stage in STAGES:
                    require(self.report['native_processes_started'] < 9, 'exact new native process bound')
                    owned, result = self.stage(row, stage, owned)
                    stages.append(result)
                    if stage == 'compile':
                        link(owned, target.with_suffix('.olean'))
                self.known[row['module']] = {'source': row['source'], 'object': pin(owned)}
                self.report['modules'].append({'module': row['module'], 'status': 'THREE_STAGES_PASSED',
                    'source': row['source'], 'object': pin(owned), 'endpoint_count': len(row['endpoints']), 'stages': stages})
                self.save()
            self.report['status'] = 'PASS_ORIGINAL_BINDINGS_THREE_TARGET_SCOPE'
            self.report['finished_at'] = now()
            self.save()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pins', required=True)
    parser.add_argument('--work', default='./original-bindings-work')
    parser.add_argument('--output', default='./original-bindings-result')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--pins-sha256')
    args = parser.parse_args()
    gate = Gate(args)
    try:
        gate.preflight()
        if not args.execute:
            print(json.dumps({'status': 'HELD_SOURCE_PREFLIGHT_NO_NATIVE_OR_NETWORK',
                'pins_sha256': gate.pins_sha, 'targets': 3, 'endpoints': 1120,
                'pending_prerequisites': gate.p['pending_result_modules'], 'preparation_hold': gate.p['preparation_hold'],
                'native_processes': 0, 'network_requests': 0}, indent=2))
            return
        gate.execute()
    except BaseException as error:
        gate.report.update(status='STOPPED_FIRST_FAILURE_OR_BOUND', error=repr(error), finished_at=now())
        if args.execute:
            gate.save()
        raise

if __name__ == '__main__':
    main()
