#!/usr/bin/env python3
"""Held one-module CoreHints22 gate. Default is local source preflight only.

Reuses the frozen first10 native stage engine and original peer22 accepted-export
validators. CoreData's failed whole workflow and accepted individual proof report
are recorded separately. All Lean proof bytes remain unchanged.
"""
import argparse
import fcntl
import json
import os
from pathlib import Path
import re
from accepted_export import restore_export
from portable_common import (ALLOWED_AXIOMS, LIMITS, PREFIX, STRICT_FLAGS, audit_text,
    imports, pin, require, restore_tar, save_json, source_endpoints, uncomment, verify)
from stage_engine import Gate as StageGate, STAGES, child_identity, link, now

TARGET = PREFIX + 'SavedRup19592_19719CoreHints'
SOURCE_SHA = 'f901cc656c44fe138a30f208de6fd6567b4677b68a758ae812de612b300f7542'
CORE = PREFIX + 'CoreData'
SMALL = [PREFIX + 'RupComposition', PREFIX + 'SavedRup19528_19591CoreHints']

class Gate(StageGate):
    def __init__(self, args):
        super().__init__(args)
        self.report.update(schema='p196-r60-shared360-one-module-gate-v1',
            target=TARGET, endpoint_count=1080, execution_handoff='Serotine:1304')

    def preflight(self):
        require(__debug__, 'peer22 accepted-export assertions must remain enabled')
        require(self.p['schema'] == 'p196-r60-shared360-held-candidate-v1', 'shared360 schema')
        require([r['module'] for r in self.p['targets']] == [TARGET], 'exact one-target scope')
        require(self.p['accepted_modules'] == [CORE] + SMALL, 'exact three accepted custom imports')
        require(set(self.p['accepted_imports']) == set([CORE] + SMALL), 'accepted import inventory')
        require(self.p['resource_limits'] == LIMITS and self.p['strict_flags'] == STRICT_FLAGS,
                'unchanged reviewed strict/resource controls')
        require(self.p['allowed_axioms'] == sorted(ALLOWED_AXIOMS), 'axiom policy')
        for name, expected in self.p['prepared_files'].items(): verify(self.bundle / name, expected)
        archive = self.p['dependency_archive']; verify(self.bundle / archive['file'], archive)
        row = self.p['targets'][0]
        source = self.bundle / row['source_file']; verify(source, row['source'])
        require(row['source'] == {'bytes': 289969, 'sha256': SOURCE_SHA}, 'unchanged peer22 proof bytes')
        text = source.read_text(); stripped = uncomment(text)
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b|#eval|skipKernelTC', stripped),
                'unchecked new source command')
        require(imports(text) == row['imports'] and source_endpoints(text) == row['endpoints'],
                'exact source import/endpoint contract')
        require([m for m in row['imports'] if m.startswith('P196.')] == [CORE] + SMALL,
                'original three direct imports')
        require(len(row['endpoints']) == 1080 and len(re.findall(r'^def hint\d+\s*:', stripped, re.M)) == 360,
                'original 360 hints and 1080 endpoints')
        require((self.bundle / row['audit_file']).read_text() == audit_text(TARGET, row['endpoints']),
                'imported endpoint audit text')
        ownership = self.p['execution_ownership']
        require(ownership['reference'] == 'Serotine:1304' and ownership['sole_executor'] == 60,
                'explicit sole execution handoff')
        core = self.p['coredata_artifact']
        require(core['module'] == CORE and core['expected_conclusion'] == 'failure' and
                core['run_attempt'] == 1, 'accurate original whole-workflow status')
        if self.args.execute:
            require(self.args.pins_sha256 == self.pins_sha, 'explicit reviewed pins digest')
            require(not self.p['preparation_hold'] and bool(self.p['release_reference']),
                    'shared360 preparation remains held pending parent release')

    def fetch_coredata(self):
        spec = self.p['coredata_artifact']
        metadata = self.api('/actions/artifacts/' + str(spec['id']))
        require(metadata['id'] == spec['id'] and not metadata['expired'], 'CoreData artifact identity')
        require(metadata['name'] == spec['artifact_name'] and metadata['size_in_bytes'] == spec['bytes'] and
                metadata['digest'] == 'sha256:' + spec['sha256'], 'CoreData artifact exact bytes')
        require(metadata['workflow_run']['id'] == spec['run'] and
                metadata['workflow_run']['head_sha'] == spec['head_sha'], 'CoreData workflow head identity')
        run = self.api('/actions/runs/' + str(spec['run']))
        require(run['id'] == spec['run'] and run['head_sha'] == spec['head_sha'] and
                run['run_attempt'] == spec['run_attempt'] and run['status'] == 'completed' and
                run['conclusion'] == spec['expected_conclusion'], 'CoreData original workflow facts')
        save_json(self.output / 'input_evidence/coredata_artifact_api.json', metadata)
        save_json(self.output / 'input_evidence/coredata_run_api.json', run)
        # The artifact workflow head is the transport identity. The distinct
        # accepted proof source commit remains bound by the original report.
        require(spec['name'] == 'coredata', 'exact artifact transport label')
        adapter = {'artifact_id': spec['id'], 'run_id': spec['run'],
                   'source_commit': spec['head_sha'], 'run_attempt': spec['run_attempt'],
                   'expected_conclusion': spec['expected_conclusion'],
                   'zip_sha256': spec['sha256'], 'bytes': spec['bytes']}
        archive = self.download('coredata', adapter)
        verify(archive, spec)
        transport = dict(self.report['artifacts']['coredata'])
        self.report['artifacts']['coredata'] = {'artifact_id': spec['id'], 'run_id': spec['run'],
            'run_attempt': run['run_attempt'], 'whole_workflow_conclusion': run['conclusion'],
            'workflow_head_sha': spec['head_sha'], 'accepted_proof_source_commit': spec['source_commit'],
            'archive': pin(archive), 'transport': transport,
            'individual_proof_report_status': 'PENDING_EXACT_REPORT_VALIDATION'}
        self.save(); return self.work

    def restore_dependencies(self):
        package = self.p['dependency_archive']; destination = self.work / 'accepted_dependencies'
        manifest = restore_tar(self.bundle / package['file'], destination, package, package['manifest_sha256'])
        require([r['module'] for r in manifest['modules']] == SMALL, 'exact small accepted subset')
        self.object_root = self.work / 'objects'; self.object_root.mkdir(parents=True, exist_ok=True)
        require(not any(p.is_symlink() for p in [self.object_root, *self.object_root.parents]), 'one real package root')
        for row in manifest['modules']:
            expected = self.p['accepted_imports'][row['module']]
            stem = self.object_root / row['module'].replace('.', '/')
            for suffix, field in [('.lean', 'source'), ('.olean', 'object')]:
                original = destination / row[field + '_member']
                require(verify(original, row[field]) == expected[field], 'exact accepted source/object pin')
                link(original, stem.with_suffix(suffix))
            self.known[row['module']] = expected
        inputs = self.fetch_coredata(); expected = self.p['accepted_imports'][CORE]
        restore_export(self.p['coredata_artifact'], inputs, self.object_root, self.output,
                       {'source_sha256': expected['source']['sha256'], 'object_sha256': expected['object']['sha256']})
        for suffix, field in [('.lean', 'source'), ('.olean', 'object')]:
            verify((self.object_root / CORE.replace('.', '/')).with_suffix(suffix), expected[field])
        self.known[CORE] = expected
        save_json(self.output / 'original_small_dependency_manifest.json', manifest)
        self.report['artifacts']['coredata']['individual_proof_report_status'] = 'PASSED_EXACT_ACCEPTED_REPORT'
        self.report['accepted_dependency_recompilations'] = 0
        self.report['accepted_dependency_replays'] = 0
        self.save()

    def execute(self):
        self.work.mkdir(parents=True, exist_ok=True); self.output.mkdir(parents=True, exist_ok=True)
        require(self.work.stat().st_dev == self.output.stat().st_dev, 'work/output need one hardlink device')
        with (self.output / 'native.lock').open('a+') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            for path in self.output.glob('stages/*/*/attempt_*/receipt.json'):
                old = json.loads(path.read_text())
                if old.get('status') == 'RUNNING' and old.get('boot_id') == self.boot and old.get('native_pid'):
                    identity = child_identity(old['native_pid'])
                    require(identity is None or (old.get('native_pid_start_ticks') is not None and
                            identity != old['native_pid_start_ticks']), 'earlier native child still live')
            self.save(); save_json(self.output / 'pins.json', self.p)
            self.first_hosted_run_only()
            self.restore_or_reuse_runtime(); self.restore_dependencies()
            row = self.p['targets'][0]
            require(row['module'] == TARGET and TARGET not in self.known, 'only the pending target is new')
            target = (self.object_root / TARGET.replace('.', '/')).with_suffix('.lean')
            target.parent.mkdir(parents=True, exist_ok=True)
            raw = (self.bundle / row['source_file']).read_bytes()
            if target.exists(): require(target.read_bytes() == raw, 'same source snapshot')
            else: target.write_bytes(raw)
            owned, steps = None, []
            for stage in STAGES:
                owned, step = self.stage(row, stage, owned); steps.append(step)
                if stage == 'compile': link(owned, target.with_suffix('.olean'))
            self.known[TARGET] = {'source': row['source'], 'object': pin(owned)}
            self.report['modules'].append({'module': TARGET, 'status': 'THREE_STAGES_PASSED',
                'source': row['source'], 'object': pin(owned), 'endpoint_count': 1080, 'stages': steps})
            self.report['status'] = 'PASS_SHARED360_TARGET_ONLY'
            self.report['finished_at'] = now(); self.save()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pins', required=True)
    parser.add_argument('--work', default='./shared360-work')
    parser.add_argument('--output', default='./shared360-result')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--pins-sha256')
    args = parser.parse_args(); gate = Gate(args)
    try:
        gate.preflight()
        if not args.execute:
            print(json.dumps({'status': 'SOURCE_PREFLIGHT_ONLY_NO_NATIVE_OR_NETWORK',
                'pins_sha256': gate.pins_sha, 'preparation_hold': gate.p['preparation_hold'],
                'target': TARGET, 'source_count': 1, 'endpoint_count': 1080,
                'accepted_dependency_count': 3, 'new_native_processes': 0}, indent=2))
            return
        gate.execute()
    except BaseException as error:
        gate.report['status'] = 'STOPPED_FIRST_FAILURE_OR_BOUND'
        gate.report['error'] = repr(error); gate.report['finished_at'] = now()
        if args.execute: gate.save()
        raise

if __name__ == '__main__': main()
