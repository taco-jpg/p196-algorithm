#!/usr/bin/env python3
"""Thin fixed19 adapter of the actually successful peer57 import-restoration engine.
Run only through run_fixed19.sh: one CPU, 2 GiB/process, 1200 s aggregate wall.
This restores unchanged historical outputs; it never builds the new consumer.
"""
from __future__ import annotations
import argparse, gzip, hashlib, importlib.util, json, os, resource, signal, sys, time
from pathlib import Path

HELPER_SHA = '6b5f0c4b67c49f72267640975bfb46b3b1756f3ffd7c00e7ac6afa2c1b6e58c8'
HELPER_PATH = 'evidence/peer57/shared/workflow-provenance/restore_imports.py'
AS_LIMIT = 2 * 1024**3
# Preserve the unchanged old sources' original elaboration and warning policy.
# The successful peer restoration used ordinary Lake defaults, not LEAN_FLAGS.
RECOVERY_LEAN_FLAGS = ['-j1', '-DElab.async=false']
TARGETS = ('P196.X07GuardBridge.Complement', 'P196.X07GuardBridge.Exit', 'P196.PaperX07Rigidity.Padded', 'P196.PaperX07Rigidity.Valuation', 'P196.PaperX07Rigidity.SecondStep', 'P196.PaperX07Rigidity.Scalars', 'P196.PaperX07Rigidity.Blocks', 'P196.PaperX07Rigidity.Arithmetic', 'P196.PaperX07Rigidity.ThirdStep', 'P196.PaperX07Rigidity.Canonical', 'P196.PaperX07SecondDivisors.ScalarInt', 'P196.PaperX07SecondDivisors.Scalar', 'P196.PaperX07Rigidity.UReversal', 'P196.PaperX07SecondDivisors.SignedOuter', 'P196.PaperX07SecondDivisors.Width', 'P196.PaperX07SecondDivisors.Inputs', 'P196.PaperX07SecondDivisors.Source', 'P196.PaperX07SecondDivisors.FirstExit', 'P196.PaperX07SecondDivisors.Main')
REUSED = ('P196.Foundations.LychrelDigitSums', 'P196.Drafts.Agent1CeilhalfVerification.PalindromeDigits', 'P196.X07GuardBridge.Digits', 'P196.Drafts.Agent108ModularAutonomy.AutonomyDefs', 'P196.Drafts.Agent108ModularAutonomy.LeadingWitness', 'P196.X07GuardBridge.Padding', 'P196.X07GuardBridge.Basic', 'P196.X07GuardBridge.Guard')
FREEZE_SHA = '942eb981154f4bd4519ac89ca4b3c8682a3c175d838b7fe8b7f47bf472e05a68'
MANIFEST_SHA = 'c97175ffb963e9c89db2c1d351f2b0bbff1f5577876dcbd798d305c448be40c0'
MAP_SHA = 'b3e69162085ca8b9b6a0a22ae7d61d1364f019433077a41190d6535e773751a3'
STARTED = time.monotonic()

def load_engine(packet):
    path = packet / HELPER_PATH
    if hashlib.sha256(path.read_bytes()).hexdigest() != HELPER_SHA:
        raise RuntimeError('Peer helper differs from the successful run')
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location('peer57_fixed19_engine', path)
    engine = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(engine)
    return engine

def run(args, peer):
    require, sha, read = peer.require, peer.sha, peer.read_regular
    class Fixed19(peer.Bootstrap):
        def __init__(self):
            super().__init__(args)
            self.progress.update(schema='serotine19-fixed19-recovery-v1',
                scope='19 unchanged historical modules; 8 accepted inputs reused',
                new_consumer_modules_built=[], canonical_gate=False, p196_decided=False)
            self.progress.pop('new_full_gauge_modules_built', None)
            self.deadline = STARTED + 1185
            self.target_rows, self.accepted_rows = [], []
            self.persist()

        def invoke(self, stage, command, log, cwd):
            remaining = self.deadline - time.monotonic()
            require(remaining > 0, 'Aggregate recovery deadline exhausted')
            # Rebind rather than mutate the dict retained by prior stage receipts.
            peer.LIMITS = dict(peer.LIMITS, address_space_bytes=AS_LIMIT,
                wall_seconds=min(1200, remaining), cpu_count=1, lean_jobs=1)
            return super().invoke(stage, command, log, cwd)

        def prepare(self):
            memory = resource.getrlimit(resource.RLIMIT_AS)
            cpulim = resource.getrlimit(resource.RLIMIT_CPU)
            affinity = sorted(os.sched_getaffinity(0))
            require(all(0 < n <= AS_LIMIT for n in memory), 'Use the 2 GiB guarded wrapper')
            require(all(0 < n <= 1200 for n in cpulim) and len(affinity) == 1, 'Use the one-CPU guarded wrapper')
            require(os.environ.get('P196_FIXED19_AGGREGATE_GUARD') == '1200', 'Missing aggregate timeout wrapper')
            self.cpu = affinity[0]
            self.progress['resource_limits'] = {'address_space_soft_hard_bytes': memory,
                'cpu_soft_hard_seconds': cpulim, 'cpu_affinity': affinity, 'aggregate_wall_seconds': 1200,
                'external_term_at_seconds': 1190, 'external_kill_at_seconds': 1195,
                'native_stage_deadline_seconds': 1185,
                'aggregate_supervisor': 'Linux child-subreaper with owned-descendant cleanup'}
            freeze_raw = read(args.packet / 'freeze.json', peer.MAX_JSON)
            require(sha(freeze_raw) == FREEZE_SHA, 'Fixed19 freeze mismatch')
            freeze = peer.parse_json(freeze_raw)
            raw = read(args.packet / 'recovery-manifest.json', peer.MAX_JSON)
            map_raw = read(args.packet / 'regular-file-map.json', peer.MAX_JSON)
            require(sha(raw) == MANIFEST_SHA == freeze['manifest']['sha256'], 'Fixed19 manifest mismatch')
            require(sha(map_raw) == MAP_SHA == freeze['regular_file_map']['sha256'], 'Fixed19 map mismatch')
            manifest, fmap = peer.parse_json(raw), peer.parse_json(map_raw)
            require(manifest['schema'] == 'serotine19-fixed19-old-import-recovery-packet-v1', 'Wrong schema')
            require(tuple(manifest['recovery_target_order']) == TARGETS, 'Changed target order')
            require(tuple(manifest['accepted_import_order']) == REUSED, 'Changed accepted input scope')
            require(manifest['execution_contract']['independent_of_OriginalThird_acceptance'] is True,
                    'Keep recovery separate from the consumer gate')
            entries = fmap['entries']
            require(len(entries) == len({r['package_path'] for r in entries}) == 92, 'Invalid file map')
            for row in entries:
                data = read(peer.safe_member(args.packet, row['package_path']), peer.MAX_BINARY)
                require(len(data) == row['bytes'] and sha(data) == row['sha256'], 'Packet mismatch: ' + row['package_path'])
            runtime, self.bound = peer.bind_runtime(args)
            for name, digest in [(HELPER_PATH, HELPER_SHA), ('recovery-manifest.json', MANIFEST_SHA),
                                  ('regular-file-map.json', MAP_SHA), ('freeze.json', FREEZE_SHA)]:
                self.bound[args.packet / name] = (digest, peer.MAX_JSON)
            self.bound[peer.absolute(Path(__file__))] = (sha(read(Path(__file__), peer.MAX_SOURCE)), peer.MAX_SOURCE)
            historical = manifest['historical_full92af']
            original_raw = gzip.decompress(read(args.packet / historical['report_file'], peer.MAX_JSON))
            require(len(original_raw) == historical['decompressed_report_bytes'] and
                    sha(original_raw) == historical['decompressed_report_sha256'] == peer.RECEIPT_SHA256,
                    'Historical receipt byte mismatch')
            original = peer.parse_json(original_raw)
            require(original['status'] == 'passed' and original['errors'] == [] and original['mode'] == 'full', 'Historical receipt failed')
            require(original['source_commit'] == peer.ACCEPTED_COMMIT and original['toolchain'] == peer.TOOLCHAIN, 'Historical identity mismatch')
            require(all(original['phases'][p]['status'] == 'passed' for p in ['rules','build','kernel_replay','axioms']), 'Historical phase failed')
            require(set(original['allowed_axioms']) == peer.ALLOWED_AXIOMS, 'Historical axiom policy mismatch')
            require(not args.repo.exists(), 'Use a fresh isolated staging root')
            args.repo.mkdir(parents=True)
            self.accepted_rows, self.target_rows = manifest['accepted_inputs'], manifest['recovery_targets']
            require([r['module'] for r in self.accepted_rows] == list(REUSED), 'Accepted rows out of order')
            require([r['module'] for r in self.target_rows] == list(TARGETS), 'Target rows out of order')
            seen = set()
            for row in self.accepted_rows + self.target_rows:
                module = row['module']
                require(set(row['p196_imports']) <= seen, 'Import order not closed/topological: ' + module)
                source = read(args.packet / row['source_file'], peer.MAX_SOURCE)
                require(sha(source) == original['source_modules_sha256'][module], 'Changed historical source: ' + module)
                require(row['stage_source_path'] == 'lean/' + module.replace('.', '/') + '.lean', 'Invalid source path')
                path = peer.safe_member(args.repo, row['stage_source_path'])
                peer.write_new(path, source, readonly=True)
                self.bound[path] = (sha(source), peer.MAX_SOURCE); self.sources[module] = source
                if module in REUSED:
                    self.bind_accepted(row, source, original)
                else:
                    require(sha(source) == row['source_sha256'] and len(source) == row['source_bytes'], 'Target source mismatch')
                    require(row['historical_acceptance']['accepted_replay_key'] == original['phases']['kernel_replay']['accepted_module_keys'][module], 'Historical target key mismatch')
                    future = row['future_resource_output']
                    require(future['accepted_object'] is None and future['fresh_official_replay_receipt'] is None, 'No fresh output placeholders allowed')
                    require(future['stage_object_path'] == str(Path(row['stage_source_path']).with_suffix('.olean')), 'Invalid target object path')
                seen.add(module)
            require(len(seen) == 27, 'Expected exactly 27 modules in the recovery closure')
            self.env = {'PATH': str(args.toolchain / 'bin') + ':/usr/bin:/bin', 'LC_ALL': 'C.UTF-8',
                'LEAN_SYSROOT': str(args.toolchain), 'LEAN_PATH': str(args.repo / 'lean'),
                'LD_LIBRARY_PATH': str(args.toolchain / 'lib/lean') + ':' + str(args.toolchain / 'lib'),
                'LEAN_NUM_THREADS': '1', 'KERNEL_REPLAY_JOBS': '1', 'KERNEL_REPLAY_BATCH_SIZE': '1'}
            self.progress['execution_environment'] = dict(self.env)
            self.progress['bindings'] = {'manifest_sha256': MANIFEST_SHA, 'file_map_sha256': MAP_SHA,
                'freeze_sha256': FREEZE_SHA, 'helper_sha256': HELPER_SHA, 'runtime': runtime,
                'adapter_sha256': sha(read(Path(__file__), peer.MAX_SOURCE)),
                'historical_full_receipt_sha256': peer.RECEIPT_SHA256,
                'accepted_inputs_reused': list(REUSED), 'recovery_targets': list(TARGETS)}
            self.progress['compiler_options'] = {'flags': RECOVERY_LEAN_FLAGS,
                'autoImplicit': 'original default', 'warnings': 'retained as diagnostics',
                'historical_checker_binary_sha256': manifest['toolchain']['checker_binary_sha256'],
                'historical_checker_hash_is_current_requirement': False,
                'current_checker_identity': 'actual pinned-source build bound by runtime receipt'}
            for name, data in [('recovery-manifest.json', raw), ('regular-file-map.json', map_raw),
                               ('freeze.json', freeze_raw), ('restore_fixed19.py.txt', read(Path(__file__), peer.MAX_SOURCE)),
                               ('restore_imports.py.txt', read(args.packet / HELPER_PATH, peer.MAX_SOURCE)),
                               ('runtime-receipt.json', read(args.toolchain_receipt, peer.MAX_JSON))]:
                peer.write_new(args.output / 'evidence' / name, data, readonly=True)
            self.persist()

        def bind_accepted(self, row, source, original):
            module, acceptance = row['module'], row['acceptance']
            obj = read(args.packet / row['object_file'], peer.MAX_OBJECT)
            trace = read(args.packet / row['trace_file'], 1024**2)
            key = sha(peer.TOOLCHAIN.encode() + obj + trace)
            if acceptance['kind'] == 'ACTUAL_PEER_FRESH_OFFICIAL_REPLAY':
                receipt = peer.parse_json(read(args.packet / acceptance['receipt'], peer.MAX_JSON))
                require(receipt['status'] == 'FRESH_OBJECT_OFFICIALLY_REPLAYED', 'Peer object was not replayed')
                require(receipt['source_sha256'] == sha(source) and receipt['object_sha256'] == sha(obj) and receipt['trace_sha256'] == sha(trace), 'Peer accepted byte mismatch')
                require(receipt['fresh_kernel_key'] == acceptance['fresh_replay_key'] == key, 'Peer accepted key mismatch')
                replay = receipt['replay']
                require(replay['status'] == 'PASSED' and replay['returncode'] == 0 and not replay['timed_out'] and not replay['interrupted'], 'Peer replay did not pass')
                log = read(args.packet / acceptance['replay_log'], peer.MAX_BINARY)
                require(sha(log) == replay['log_sha256'] and peer.re.findall(r'(?m)^replaying\s+(\S+)\s*$', log.decode()) == [module], 'Peer replay log mismatch')
            else:
                require(acceptance['kind'] == 'EXACT_ORIGINAL_OBJECT_TRACE_REPLAY_BINDING', 'Unknown acceptance kind')
                binding = peer.parse_json(read(args.packet / acceptance['byte_binding_receipt'], peer.MAX_JSON))
                require(binding['source_sha256'] == sha(source) and binding['object_sha256'] == sha(obj) and binding['trace_sha256'] == sha(trace), 'Foundation byte mismatch')
                require(key == acceptance['replay_key'] == original['phases']['kernel_replay']['accepted_module_keys'][module], 'Foundation accepted key mismatch')
            for kind, data, maximum, extension in [('object',obj,peer.MAX_OBJECT,'.olean'),('trace',trace,1024**2,'.trace')]:
                relative = row['stage_' + kind + '_path']
                require(relative == 'lean/' + module.replace('.', '/') + extension, 'Invalid accepted artifact path')
                path = peer.safe_member(args.repo, relative)
                peer.write_new(path, data, readonly=True); self.bound[path] = (sha(data), maximum)
            self.progress.setdefault('accepted_inputs', {})[module] = {'status':'REUSED_EXACT_ACCEPTED_BYTES',
                'source_sha256':sha(source),'object_sha256':sha(obj),'trace_sha256':sha(trace),
                'accepted_replay_key':key,'new_compile':False,'new_replay':False}

        def check_object_inventory(self, extra=()):
            expected = {str(Path(r['stage_object_path']).relative_to('lean')) for r in self.accepted_rows}
            expected.update(m.replace('.', '/') + '.olean' for m in (*self.accepted, *extra))
            actual = {p.relative_to(args.repo / 'lean').as_posix() for p in (args.repo / 'lean').rglob('*.olean')}
            require(actual == expected, 'Unexpected or missing staged object')
            self.verify_inputs()

        def collect_objects(self):
            for row in self.target_rows:
                src = args.repo / row['stage_source_path']
                if src.exists():
                    out = args.output / 'objects' / row['stage_source_path']
                    if not out.exists(): peer.write_new(out, read(src, peer.MAX_SOURCE), readonly=True)
                obj = src.with_suffix('.olean')
                if obj.exists():
                    out = args.output / 'objects' / row['future_resource_output']['stage_object_path']
                    data = read(obj, peer.MAX_OBJECT); out.parent.mkdir(parents=True, exist_ok=True)
                    temporary = out.with_name(out.name + '.pending')
                    with temporary.open('wb') as f: f.write(data); f.flush(); os.fsync(f.fileno())
                    os.replace(temporary, out)

        def execute(self):
            self.prepare()
            cwd = args.repo / 'lean'; lean = str(args.toolchain / 'bin/lean')
            self.invoke('compiler_version', [lean,'--version'], args.output / 'logs/compiler-version.log', cwd)
            require(read(args.output / 'logs/compiler-version.log', peer.MAX_JSON).decode().strip() == peer.LEAN_VERSION, 'Compiler version mismatch')
            self.progress['status'] = 'RECOVERING_19_UNCHANGED_OUTPUTS'; self.persist()
            for row in self.target_rows:
                module = row['module']; self.check_object_inventory()
                src = args.repo / row['stage_source_path']; obj = src.with_suffix('.olean')
                require(not obj.exists() and not obj.with_suffix('.trace').exists(), 'Target output must be fresh')
                record = {'module':module,'status':'PENDING_COMPILE','source_sha256':row['source_sha256'],
                    'historical_kernel_key':row['historical_acceptance']['accepted_replay_key'],
                    'historical_key_is_not_fresh_acceptance':True,'trace_sha256':None,
                    'canonical_kernel_key':None,'mathematical_credit':'unchanged established source',
                    'new_mathematical_result':False,'stages':[]}
                self.current = record; self.progress['modules'][module] = record
                receipt = args.output / 'receipts' / (module + '.json'); receipt.parent.mkdir(parents=True,exist_ok=True)
                peer.checkpoint(receipt,record); self.persist()
                self.invoke('compile:' + module, [lean,*RECOVERY_LEAN_FLAGS,'-o',str(obj.relative_to(cwd)),str(src.relative_to(cwd))],
                            args.output / 'logs' / (module + '.compile.log'), cwd)
                object_bytes = read(obj,peer.MAX_OBJECT)
                record.update(status='FRESH_OBJECT_PENDING_REPLAY',object_sha256=sha(object_bytes),object_bytes=len(object_bytes))
                peer.checkpoint(receipt,record); self.persist(); self.check_object_inventory(extra=(module,))
                replay = self.invoke('official_replay:' + module,[str(args.checker),'--verbose',module],
                                     args.output / 'logs' / (module + '.replay.log'),cwd)
                log = read(args.output / replay['log'],peer.MAX_BINARY).decode()
                require(peer.re.findall(r'(?m)^replaying\s+(\S+)\s*$',log) == [module], 'Replay scope mismatch')
                require(read(obj,peer.MAX_OBJECT) == object_bytes, 'Object changed during replay')
                require(not obj.with_suffix('.trace').exists(), 'Do not invent a trace for a direct compile')
                self.verify_inputs()
                record.update(status='FRESH_OBJECT_OFFICIALLY_REPLAYED',replay=replay,accepted_utc=peer.utc_now(),
                              checker_binary_sha256=self.progress['bindings']['runtime']['checker_binary_sha256'])
                self.accepted[module] = {'source_sha256':row['source_sha256'],'object_sha256':sha(object_bytes),
                                         'trace_sha256':None,'canonical_kernel_key':None,'receipt':'receipts/' + module + '.json'}
                self.bound[obj] = (sha(object_bytes),peer.MAX_OBJECT)
                peer.checkpoint(receipt,record); peer.checkpoint(args.output / 'accepted-objects.json',self.accepted)
                self.collect_objects(); self.current = None; self.persist()
                print(module + ': unchanged source recovered and officially replayed',flush=True)
            self.check_object_inventory(); self.collect_objects()
            require(len(self.accepted) == 19 and set(self.accepted) == set(TARGETS), 'Incomplete19 recovery')
            self.progress.update(status='FIXED19_RECOVERY_ACCEPTED',finished_utc=peer.utc_now(),
                source_count=19,official_replay_count=19,accepted_inputs_reused_without_rebuild=8,
                new_mathematical_results=[],new_consumer_modules_built=[])
            self.persist()
            peer.write_new(args.output / 'recovered-inputs.json',peer.json_bytes(self.progress),readonly=True)

    bootstrap = None
    try:
        bootstrap = Fixed19(); bootstrap.execute(); return 0
    except BaseException as error:
        if bootstrap is not None:
            bootstrap.progress['status'] = 'INCOMPLETE_FIXED19_RECOVERY'
            bootstrap.progress['errors'].append({'type':type(error).__name__,'message':str(error),'observed_utc':peer.utc_now()})
            if bootstrap.current is not None:
                bootstrap.current['status'] = 'RECOVERY_FAILED'
                peer.checkpoint(args.output / 'receipts' / (bootstrap.current['module'] + '.json'),bootstrap.current)
            try: bootstrap.collect_objects()
            except BaseException as capture_error: bootstrap.progress['errors'].append({'capture_error':repr(capture_error)})
            bootstrap.progress['finished_utc'] = peer.utc_now(); bootstrap.persist()
        print(type(error).__name__ + ': ' + str(error),file=sys.stderr,flush=True)
        return 130 if isinstance(error,KeyboardInterrupt) else 1

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ['packet','stage','output','toolchain','checker','runtime-receipt']:
        dest = {'stage':'repo','runtime-receipt':'toolchain_receipt'}.get(name,name)
        parser.add_argument('--' + name,dest=dest,type=Path,required=True)
    parser.add_argument('--expected-runtime-receipt',dest='expected_toolchain_receipt',required=True)
    args = parser.parse_args()
    args.packet = args.packet.absolute()
    peer = load_engine(args.packet)
    for key,value in vars(args).items():
        if isinstance(value,Path): setattr(args,key,peer.absolute(value))
    peer.require(not args.repo.is_relative_to(args.packet) and not args.output.is_relative_to(args.packet),
                 'Stage/output must be outside the frozen input packet')
    def interrupted(signum,frame): raise KeyboardInterrupt('Received signal ' + str(signum))
    signal.signal(signal.SIGTERM,interrupted); signal.signal(signal.SIGINT,interrupted)
    return run(args,peer)

if __name__ == '__main__':
    raise SystemExit(main())
