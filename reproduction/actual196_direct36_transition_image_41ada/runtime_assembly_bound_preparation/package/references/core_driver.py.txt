"""Single-query construction using the original full closure and safety rows.

The original learner and both exact checkers remain byte-for-byte unchanged.
Every query, candidate, and completed refinement is durable. Native SAT search
state is not serializable: an interrupted solve is UNKNOWN, never resumed by
silently restarting this driver. A saved candidate can be checked separately.
Only an independently verified Lean certificate can settle P196.
"""
import argparse
import datetime
import fcntl
import gzip
import hashlib
import importlib.metadata
import importlib.util
import json
import math
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
sys.path.insert(0, str(ROOT / 'runtime'))
from resume_protocol import atomic, enc, owned_worker_guard, put, require, sha
from direct36_transition_image_records import PROTOCOL, checked_terminal, validate_config, check_strengthened_extension_records, check_transition_image_extension_records
from sparse_dataset_journal import write_snapshot, SCHEMA as DATASET_STORAGE_SCHEMA, CHECKPOINT_INTERVAL
from warm_ice_probes import CompletedProbeCache
from compact_clause_journal_buffered import CompactClauses, write_query_fragment
import prefix_exclusion_direct36_strengthened_profile as prefix_exclusion
import incoming_profile_adapter
import incoming_profile_gate
import anchored_successor_adapter
import anchored_successor_gate
import reachable_cutoff_adapter
import reachable_cutoff_gate
import inactive_tail_adapter
import inactive_tail_gate
import inactive_profile_adapter
import inactive_collector_adapter
import inactive_profile_gate
import reverse_profile_collector_adapter
import reverse_profile_gate
import cutoff21_adapter
import profile_rc_init_only_adapter
import profile_output_projection_adapter
import profile_rc_route_projection_adapter
import profile_strengthened_gate
import profile_transition_image_adapter
import profile_transition_image_gate
import native_proof_capture

SOURCES = {
    'transition_image_adapter': ('dfa196_search/profile_transition_image_adapter.py', '47a5e27eaa5cfcc5c8dac3ec0f7278b874741581b21de4089aebcf9f10eba060'),
    'transition_image_gate_guard': ('dfa196_search/profile_transition_image_gate.py', '3b156f7ef44d67e0bdc97d7ea6fe9f61569fd806c026bd8f05ae8ac7cce8a692'),
    'transition_image_records': ('dfa196_search/direct36_transition_image_records.py', '0b40fc4fc063558212f44cad25486b9ed1ef4934d2b1094eff31e35fdd0d67eb'),
    'transition_image_binding': ('dfa196_search/direct36_transition_image_binding.unbound.json', '9f7dda5180f8889783c7a145a0d770fe980eeeea3834d7e360035068aaa689d6'),
    'cutoff21_adapter': ('dfa196_search/cutoff21_adapter.py', 'cacc65d5cd73727955db842d154a5ae6c7daa451a77890673c0b809318d80271'),
    'profile_rc_init_only_adapter': ('dfa196_search/profile_rc_init_only_adapter.py', '0da2e23ba756748a733a58cc05df25c10d0c645d34eaf54e20358019c8c181fd'),
    'profile_output_projection_adapter': ('dfa196_search/profile_output_projection_adapter.py', '9672eaa3e149edb34a311c335d5e23d3e17952b079f534ef3756479e88f19117'),
    'profile_rc_route_projection_adapter': ('dfa196_search/profile_rc_route_projection_adapter.py', '878d3134d941b736e5ac48e5f9525bb14cc1b62098b3c89a002b665b9afb244b'),
    'profile_strengthened_gate_guard': ('dfa196_search/profile_strengthened_gate.py', '2e6d6202adb0e8d3e8418d67934c2785df07de5170db812c097756f4a8af9372'),
    'reverse_profile_collector_adapter': ('dfa196_search/reverse_profile_collector_adapter.py', '5587a92235dea54683086df0dfad1d9a1e6a832888bca68393a13baff113f50b'),
    'reverse_profile_gate_guard': ('dfa196_search/reverse_profile_gate.py', '1f2843876d1588723be2359e8d904b3c6d431b08d1376a64cfb4b8563612caec'),
    'reverse_profile_retained_table': ('dfa196_search/incoming_profile_proof/quotient_table.json', '5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86'),
    'inactive_profile_adapter': ('dfa196_search/inactive_profile_adapter.py', 'b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a'),
    'inactive_collector_adapter': ('dfa196_search/inactive_collector_adapter.py', '4cb7a1c22a3e1acda364b92447dd6dd2e58f7828e1a0804005f365d802b4c948'),
    'inactive_profile_gate_guard': ('dfa196_search/inactive_profile_gate.py', '73c079b8d6648aa03a7a221ba8aef9beadfff3ccb9769656fdd25726245c6583'),
    'inactive_tail_adapter': ('dfa196_search/inactive_tail_adapter.py', 'd07ccce00a604868d498fed1dcb8329560d6a81189b1b4405cb7943a64ba6db9'),
    'inactive_tail_gate_guard': ('dfa196_search/inactive_tail_gate.py', '3694471c69bf90e8bb7c4de827379c1624566a34fdf9f84e057bb9ce139b7aa4'),
    'reachable_cutoff_adapter': ('dfa196_search/reachable_cutoff_adapter.py', '0e2f956ae6d87209153718dd79996bb477f2d2a771ed89a0c19199b8fee405b4'),
    'reachable_cutoff_gate_guard': ('dfa196_search/reachable_cutoff_gate.py', 'dcd7e774ac14731f1b8346685cce5d78a0268959652bb89d104ff2fb82e3a325'),
    'anchored_successor_adapter': ('dfa196_search/anchored_successor_adapter.py', '5f81521a2eb3f7b79a9a461b29a193afd97857f7423cc5850d3b60298b00d7ee'),
    'anchored_successor_gate_guard': ('dfa196_search/anchored_successor_gate.py', 'd8f3295e6bacdf1b98ff275ff86a82a301d0a4a00d8e23b21547327a097f8d9b'),
    'incoming_profile_gate_guard': ('dfa196_search/incoming_profile_gate.py', '2318dc35aa75ecb6a87cf3e6b46f4483dec921d3678948dfcee924f72b1c5543'),
    'source_union_gate_guard': ('dfa196_search/source_union_gate.py', 'b47f8d2f9c165de9958e45b27947c5e4c1099198d254e5728e7c7e7577e33726'),
    'direct_bound_0': ('dfa196_search/incoming_profile_adapter.py', '0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0'),
    'direct_bound_1': ('dfa196_search/native_proof_capture.py', 'a04de27d55cb72e1c87575107af25051fa6db24074f6aa12a382bb384005f3ea'),
    'direct_bound_2': ('dfa196_search/prefix_exclusion_direct36_strengthened_profile.py', '7bb2d3294ffb3bb87d7a2dad877924ecd7c12af330a569354b48568807ec7ece'),
    'direct_bound_3': ('dfa196_search/direct36_strengthened_profile_records.py', '08cc2a3bcd757828b9689a7b29e11326689e82839c1755c12b3f9527b6f274e3'),
    'direct_bound_4': ('dfa196_search/direct_query_stream.py', 'cd8705043569d198609f58cae9ca162191fb44b502f200a9da300ab1b1989df5'),
    'direct_bound_5': ('dfa196_search/direct36_strengthened_profile_binding.json', 'cf2a08644fef8fa275d2032b30cad348cb437c3458b7b3a6abf60a244d692377'),
    'direct_bound_6': ('dfa196_search/vendor/synth.py', '71c850dadc462113ff38415276a8288ef30c8e927ac924c3e9e0b4d0212a8754'),
    'direct_bound_7': ('native_artifact_recovery/continuation/actual196_after_actions4589_short19_samples.json', '2e1c52854d1b51219c3d731efc3bc835ac20eecef5ef797794ba0848ef1b47c8'),
    'prefix_exclusion_adapter': ('dfa196_search/prefix_exclusion_continuation.py',
        '3f74d57c8a58574babdd59f0d9faaca5bab042a3b23b0ab38e1b96ba5c402d11'),
    'frozen_prefix_adapter': ('dfa196_search/prefix_exclusion_adapter.py',
        '91278ccb09c1d9684c84d4162ceb918badfc133b17a8ea538e232118a890d7de'),
    'legacy_prefix_dataset': ('defect_research/actual196_after_cached3_samples.json',
        '1fc40e14e155dc7d30a359f3418862c882d5b8c8c1bbc33e1a696509e0413fcb'),
    'sparse_dataset_journal': ('dfa196_search/sparse_dataset_journal.py',
        '85e86327148f71b1e45721b4bdad244d9d2573bfe48360fab677d7ddeb53fe2c'),
    'sparse_records_checker': ('dfa196_search/warm_ice_records_sparse.py',
        '96dc25f9077d97a2a92e77316a1652d51ae4101996e6f04c587533cb74957396'),
    'prefix_exclusion_report': ('defect_research/existing_evidence_prefix_extension_after_cached3.json',
        '66cece873f348fefd09fae4582f834cd15129de43ee0958f8a4641c4352462c4'),
    'prefix_lemma_source': ('research/lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.lean',
        '2c73b5ca9de9e4357b75cf0fe3dba1f279a61e5aaacb4dce2baa318ee3f80296'),
    'prefix_lemma_object': ('research/lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.olean',
        '1accd483ae720d8ca8b3f547a3414f90bb27375f57b8de66449e714ab76707cd'),
    'prefix_lemma_receipt': ('research/verification/P196_FoldedDFAMonitor_FinitePrefixCertificate_Core/attempt_0001/receipt.json',
        '0e78f86722e3ca27b79d5450296066c279d23f42f009912dc0549dccc630a4b5'),
    'ice': ('defect_research/learner_recovery/f3d4_source/synthesis/ice_sat.py',
            '63c6e036fcb0242bc5f689f0632e91e45f73ed12070fb3223c76e1117f84c4df'),
    'folded_dfa': ('defect_research/prior_f3d4/PRO-R07-b-f3d4/checker-work/folded_dfa.py',
                   '586fe21bd503e4e2a31340a3f9c3cae456744c7f8e84cc8c12a27182395b0c89'),
    'monitor_adapter': ('defect_research/learner_recovery/export_boolean_lean.py',
                        '42e484edf6dcf2d6345e4aec3c24aeafbd2f9bd2e7d90745ff92c8d5b243802d'),
    'monitor_definition': ('research/lean/P196/Drafts/Misc/Agent104DFABadMonitor.lean',
                           '2982c8898142e1a19716c2107d818194c6d5716aba28516f9df26405de86ee0d'),
    'compact_clause_journal': ('dfa196_search/compact_clause_journal_buffered.py',
                               '1791e8da0dcb561050bae4363600f7904c021065cbedef1249058302440be54c'),
    'bounded_probe_cache': ('dfa196_search/warm_ice_probes.py',
                            '5ade449545cb859fe9d1c10f9947acfc4cff424eb2daeeef6b035a2c481ef5a5'),
}
DATASET = WORK / prefix_exclusion.BINDING['samples']['path']
DATASET_SHA = prefix_exclusion.DATASET_SHA
CERTIFICATE = WORK / 'defect_research/actual196_twenty_prefix_certificate.json'
CERTIFICATE_SHA = '50ca9bb6c4347103e1f828e462e317ffe68f5ee31b364abcd72f6d407a2ac4fb'

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def checked_bytes(path, digest):
    raw = Path(path).read_bytes()
    require(sha(raw) == digest, 'Pinned source/evidence changed: ' + str(path))
    return raw

def source_manifest():
    out = {}
    for name, (relative, digest) in SOURCES.items():
        checked_bytes(WORK / relative, digest)
        out[name] = dict(path=relative, sha256=digest)
    old = json.loads((ROOT / 'source_manifest.json').read_text())
    for entry in old['files']:
        raw = (ROOT / entry['path']).read_bytes()
        require(hashlib.sha1(('blob ' + str(len(raw)) + '\0').encode() + raw).hexdigest()
                == entry['git_blob'], 'Independent checker source changed')
    out['independent_checker'] = old
    out['incoming_profile_lean_gate'] = incoming_profile_gate.check_gate(WORK, prefix_exclusion.BINDING['incoming_profile_gate'])
    out['anchored_successor_lean_gate'] = anchored_successor_gate.check_gate(WORK, prefix_exclusion.BINDING['anchored_successor_gate'])
    out['reachable_cutoff_lean_gate'] = reachable_cutoff_gate.check_gate(WORK, prefix_exclusion.BINDING['reachable_cutoff_gate'])
    out['inactive_tail_lean_gate'] = inactive_tail_gate.check_gate(WORK, prefix_exclusion.BINDING['inactive_tail_gate'])
    out['inactive_profile_lean_gate'] = inactive_profile_gate.check_gate(WORK, prefix_exclusion.BINDING['inactive_profile_gate'])
    out['reverse_profile_lean_gate'] = reverse_profile_gate.check_gate(WORK, prefix_exclusion.BINDING['reverse_profile_gate'])
    out['profile_strengthened_lean_gate'] = profile_strengthened_gate.check_gate(WORK, prefix_exclusion.BINDING['profile_strengthened_gate'])
    out['transition_image_lean_gate'] = profile_transition_image_gate.check_gate(WORK, profile_transition_image_gate.BINDING)
    return out

def load_pinned(name, relative):
    spec = importlib.util.spec_from_file_location(name, WORK / relative)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module

def add_global_safety(learner, monitor):
    """Literal CNF of existing checkSafetyRows, with fresh raw-relation bits.

    The original DFA transition/final variables and pair/center conventions
    are unchanged. The full original independent safety checker still runs.
    """
    n = learner.k
    before_clauses, before_variables = len(learner.cnf), learner.ids.top
    raw = lambda a, m: learner.v('canonical_safety_raw', a, m)
    learner.clause([raw(0, 0)])
    for a in range(n):
        for m in range(4):
            for letter in range(1 if m == 0 else 0, 19):
                target = monitor.monitor_step(m, letter)
                for b in range(n):
                    learner.clause([-raw(a, m), -learner.d(a, letter, b), raw(b, target)])
            for slot in range(11):
                if monitor.bad_terminal(m, slot):
                    learner.clause([-raw(a, m), -learner.e(a, slot)])
    return dict(clauses=len(learner.cnf)-before_clauses,
                variables=learner.ids.top-before_variables,
                raw_relation_states=4*n, pair_states=n,
                original_check='Agent104.DFASafety.checkSafetyRows')

def worker(args):
    rd = Path(args.run_dir)
    owned_worker_guard(rd, args.lock_fd, args.owner_pid)
    resource.setrlimit(resource.RLIMIT_AS, (args.memory_mib * 2**20,) * 2)
    cfg = json.loads((rd / 'config.json').read_text())
    run = json.loads((rd / 'run.json').read_text())
    require(run['config_sha256'] == sha(enc(cfg)), 'Run/config identity mismatch')
    require(run['driver_sha256'] == sha(Path(__file__).read_bytes()), 'Driver changed after launch')
    require(run['owner_guard_sha256'] == sha((ROOT / 'resume_protocol.py').read_bytes()), 'Ownership guard changed')
    require(run['records_checker_sha256'] == sha((ROOT / 'direct36_transition_image_records.py').read_bytes()), 'Record checker changed')
    require(run['memory_mib'] == args.memory_mib, 'Worker memory limit differs from attempt')
    require(cfg['sources'] == source_manifest(), 'Source configuration mismatch')
    require(cfg['python_sat'] == importlib.metadata.version('python-sat'), 'SAT version changed')
    samples = checked_bytes(rd / 'samples.json', cfg['dataset_sha256'])
    certificate = checked_bytes(rd / 'prefix_certificate.json', cfg['prefix_certificate_sha256'])
    validate_config(cfg, json.loads(certificate)['prefixes'])
    require(cfg['incoming_profile_gate'] == prefix_exclusion.BINDING['incoming_profile_gate'], 'Universal proof gate binding differs')
    require(enc(cfg['anchored_successor_gate']) == enc(prefix_exclusion.BINDING['anchored_successor_gate'])
            and cfg.get('anchored_successor_order') == 'anchor20-symbol19-source-major-first-occurrence',
            'Anchored-successor proof gate binding differs')
    require(enc(cfg['reachable_cutoff_gate']) == enc(prefix_exclusion.BINDING['reachable_cutoff_gate'])
            and cfg.get('reachable_cutoff_order') == 'anchor20-symbol19-reachable-prefix-first-occurrence',
            'Reachable-cutoff proof gate binding differs')
    require(enc(cfg['inactive_tail_gate']) == enc(prefix_exclusion.BINDING['inactive_tail_gate'])
            and cfg.get('inactive_tail_order') == 'anchor20-symbol19-slot11-inactive-tail-reset-start0',
            'Inactive-tail proof gate binding differs')
    require(enc(cfg['inactive_profile_gate']) == enc(prefix_exclusion.BINDING['inactive_profile_gate'])
            and cfg.get('inactive_profile_order') == 'anchor20-profile27-rc-both-coordinates-raw4-active-support'
            and cfg.get('inactive_collector_order') == 'existing-pool-collector-support-left-before-right-diagonal-once',
            'Simultaneous profile-support proof binding differs')
    require(enc(cfg['reverse_profile_gate']) == enc(prefix_exclusion.BINDING['reverse_profile_gate'])
            and cfg.get('reverse_profile_order') == 'source-set-major-a-b-then-target-input-major-a-b-output-order',
            'Canonical reverse-collector proof binding differs')
    require(enc(cfg['profile_strengthened_gate']) == enc(prefix_exclusion.BINDING['profile_strengthened_gate'])
            and cfg.get('profile_strengthened_order') == 'cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection',
            'Strengthened-profile proof/control gate binding differs')
    require(enc(cfg['transition_image_gate']) == enc(profile_transition_image_gate.BINDING)
            and cfg.get('transition_image_order') == 'existing-strengthened-then-image-definitions-input-output-projections',
            'Transition-image proof/control gate binding differs')
    require(cfg['prefix_certificate_sha256'] == CERTIFICATE_SHA,
            'Attempt substituted prefix evidence pin')
    require(cfg.get('global_safety_monitor') is True and cfg.get('compressed_datasets') is True,
            'This continuation requires the global monitor and compressed snapshots')
    require(cfg.get('dataset_storage_scheme') == DATASET_STORAGE_SCHEMA
            and cfg.get('dataset_checkpoint_interval') == CHECKPOINT_INTERVAL,
            'Sparse storage protocol differs')
    require(cfg.get('memoized_negative_probes') is True,
            'This continuation must reuse completed bounded probes')
    checked_bytes(rd / 'initial_probe_cache.json', cfg['probe_cache_sha256'])
    require(cfg.get('compact_clause_storage') is True, 'Compact clause storage not declared')
    require(cfg.get('prefix_exclusions') == 'explicit_new_common_suffix_213'
            and cfg.get('prefix_exclusion_report_sha256') == prefix_exclusion.REPORT_SHA
            and cfg.get('prefix_exclusion_core_receipt_sha256') == prefix_exclusion.CORE_RECEIPT_SHA,
            'Prefix extension evidence pins differ')
    require(cfg.get('recovery_mode') == 'new_process_from_saved_constraints_with_full_original_closure'
            and cfg.get('native_search_state_reused') is False
            and cfg.get('native_learned_clauses_restored') is False
            and cfg.get('parent_logical_query_sha256') == prefix_exclusion.PARENT_QUERY_SHA
            and cfg.get('retained_completed_refinements') == 6805, 'Recovery provenance differs')
    prefix_report = checked_bytes(rd / 'prefix_exclusion_report.json', prefix_exclusion.REPORT_SHA)
    checked_bytes(rd / 'prefix_exclusion_core_receipt.json', prefix_exclusion.CORE_RECEIPT_SHA)
    prefix_rows = prefix_exclusion.validate_inputs(samples, certificate, prefix_report, cfg)[0]
    prefix_exclusion.check_core_gate(WORK)
    require(cfg.get('full_original_closure') is True and cfg.get('four_case_constraints') is False
            and cfg.get('native_proof_logging') is True, 'Full closure or four-case proof pin differs')
    # Preload the runtime-owned modules before the immutable historical learner
    # inserts its historical /tmp search path. No alternative package is allowed.
    import pysat
    import pysat.formula
    import pysat.solvers
    for module in (pysat, pysat.formula, pysat.solvers):
        require(Path(module.__file__).resolve().is_relative_to((ROOT/'runtime').resolve()),
                'SAT module was loaded outside the pinned local runtime')
    backend = sys.modules.get('pysolvers')
    require(backend is not None and Path(backend.__file__).resolve().is_relative_to((ROOT/'runtime').resolve()),
            'Native SAT backend was loaded outside the local runtime')
    fd = load_pinned('folded_dfa', SOURCES['folded_dfa'][0])
    search_path = list(sys.path)
    try:
        ice = load_pinned('warm_ice_original', SOURCES['ice'][0])
    finally:
        sys.path[:] = search_path
    require(Path(fd.__file__).resolve() == (WORK / SOURCES['folded_dfa'][0]).resolve(),
            'Wrong folded checker imported')
    monitor = load_pinned('warm_ice_monitor_adapter', SOURCES['monitor_adapter'][0])
    for source, digest in monitor.SOURCE_PINS.items():
        checked_bytes(source, digest)
    sys.path.insert(0, str(ROOT / 'vendor'))
    import check as independent
    import folded as independent_folded
    require(Path(independent.__file__).resolve() == (ROOT/'vendor/check.py').resolve()
            and Path(independent_folded.__file__).resolve() == (ROOT/'vendor/folded.py').resolve(),
            'Independent checker loaded from another path')
    probes = CompletedProbeCache(rd, rd/'initial_probe_cache.json',
        cfg['probe_cache_sha256'], sha(enc(cfg)), ice.chain_to_pal)

    def status(phase, **extra):
        put(rd / 'status.json', dict(utc=now(), unix=time.time(), monotonic=time.monotonic(), pid=os.getpid(),
                                    phase=phase, **extra))

    status('ENCODING')
    learner = native_proof_capture.new_learner(ice, cfg['states'], 196, cfg['solver'])
    learner.cnf = CompactClauses(learner.cnf)
    learner.load_dataset(rd / 'samples.json')
    for label, prefix in enumerate(cfg['prefix_labels']):
        learner.prefix(prefix)
        learner.clause([learner.s(prefix, label)])
    require(cfg['prefix_labels'][0] == [], 'Start label is not zero')
    anchored_extension = anchored_successor_adapter.add_anchored_successor_order(learner)
    require(anchored_extension['clauses'] == 23956
            and anchored_extension['new_variables'] == 6096,
            'Anchored-successor row-family accounting differs')
    reachable_extension = reachable_cutoff_adapter.add_reachable_cutoff_order(learner, anchored_extension)
    require(reachable_extension['clauses'] == 12951
            and reachable_extension['new_variables'] == 16
            and reachable_extension['literals'] == 2460166
            and reachable_extension['maximum_clause_length'] == 685,
            'Reachable-cutoff row-family accounting differs')
    inactive_extension = inactive_tail_adapter.add_inactive_tail_canonicalization(learner, reachable_extension)
    require(inactive_extension['clauses'] == 480
            and inactive_extension['new_variables'] == 0
            and inactive_extension['literals'] == 960
            and inactive_extension['maximum_clause_length'] == 2,
            'Inactive-tail row-family accounting differs')
    extension = add_global_safety(learner, monitor)
    require(extension['clauses'] == 75 * cfg['states']**2 + 12 * cfg['states'] + 1,
            'Global safety clause count differs from the canonical row families')
    prefix_extension = prefix_exclusion.apply_prefix_exclusions(learner, cfg, samples, certificate,
        prefix_report, WORK, rd / 'prefix_exclusion_witnesses.json')
    four_extension = {'applied': False, 'reason': '21-state theorem is inapplicable at36'}
    status('ENCODING_FULL_CLOSURE', clauses_before=len(learner.cnf), variables_before=learner.ids.top)
    closure_extension = incoming_profile_adapter.add_source_union_closure(learner, ROOT/'vendor')
    require(closure_extension['closure_clauses'] == 15247441, 'Verified source-set closure block is incomplete')
    profile_support = inactive_profile_adapter.add_inactive_profile_guards(
        learner, ROOT/'vendor', reachable_extension, inactive_extension, closure_extension, extension)
    require(profile_support['clauses'] == 30736 and profile_support['new_variables'] == 0
            and profile_support['literals'] == 61472 and profile_support['maximum_clause_length'] == 2,
            'Rc/raw support accounting differs')
    collector_support = inactive_collector_adapter.add_inactive_collector_guards(
        learner, ROOT/'vendor', profile_support)
    require(collector_support['clauses'] == 361552 and collector_support['new_variables'] == 0
            and collector_support['literals'] == 723104 and collector_support['maximum_clause_length'] == 2,
            'Collector support accounting differs')
    reverse_collectors = reverse_profile_collector_adapter.add_reverse_profile_collectors(
        learner, ROOT/'vendor', ROOT/'incoming_profile_proof/quotient_table.json',
        closure_extension, collector_support)
    require(reverse_collectors['clauses'] == 90720 and reverse_collectors['new_variables'] == 0
            and reverse_collectors['literals'] == 524880 and reverse_collectors['maximum_clause_length'] == 12,
            'Reverse collector accounting differs')
    # Genuine proof/control binding is independently reviewed before entry.
    # Check the complete evidence gate before emitting any new family.
    profile_strengthened_gate.check_gate(WORK, cfg['profile_strengthened_gate'])
    strengthened_before_clauses = len(learner.cnf)
    strengthened_before_variables = learner.ids.top
    require(strengthened_before_clauses == 25080963
            and strengthened_before_variables == 638502,
            'The exact inherited full-query accounting differs')
    cutoff21_extension = cutoff21_adapter.add_cutoff21_lower_bound(
        learner, reachable_extension)
    init_only_extension = profile_rc_init_only_adapter.add_profile_rc_init_only(
        learner, ROOT/'vendor', closure_record=closure_extension)
    output_projection_extension = profile_output_projection_adapter.add_profile_output_projection(
        learner, ROOT/'vendor', ROOT/'incoming_profile_proof/quotient_table.json',
        closure_record=closure_extension)
    rc_projection_extension = profile_rc_route_projection_adapter.add_profile_rc_route_projection(
        learner, ROOT/'vendor', ROOT/'incoming_profile_proof/quotient_table.json',
        closure_record=closure_extension)
    strengthened_records = dict(
        cutoff21_lower_bound=cutoff21_extension,
        profile_rc_init_only=init_only_extension,
        profile_output_projection=output_projection_extension,
        profile_rc_route_projection=rc_projection_extension,
        profile_strengthened_accounting=dict(
            schema='p196-original-profile-strengthened-observed-accounting-v1',
            states=36, order='cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection',
            clauses_before=strengthened_before_clauses,
            variables_before=strengthened_before_variables,
            clauses_after=len(learner.cnf), variables_after=learner.ids.top,
            added_clauses=len(learner.cnf)-strengthened_before_clauses,
            added_variables=learner.ids.top-strengthened_before_variables,
            added_literal_occurrences=(cutoff21_extension['literals']
                + init_only_extension['literal_occurrences']
                + output_projection_extension['literals']
                + rc_projection_extension['literal_occurrences']),
            maximum_added_clause_length=max(
                cutoff21_extension['maximum_clause_length'],
                init_only_extension['max_clause_length'],
                output_projection_extension['maximum_clause_length'],
                rc_projection_extension['max_clause_length']),
            all_four_records_complete=True))
    check_strengthened_extension_records(strengthened_records, len(learner.cnf), learner.ids.top)
    # Append only the reviewed new image family after the exact old boundary.
    profile_transition_image_gate.check_gate(WORK, cfg['transition_image_gate'])
    image_before_clauses = len(learner.cnf)
    image_before_variables = learner.ids.top
    image_extension = profile_transition_image_adapter.add_profile_transition_image(
        learner, ROOT/'vendor', ROOT/'incoming_profile_proof/quotient_table.json',
        closure_record=closure_extension)
    image_records = dict(profile_transition_image=image_extension,
        profile_transition_image_accounting=dict(
            schema='p196-transition-image-observed-accounting-v1',
            states=36, order='existing-strengthened-then-image-definitions-input-output-projections',
            clauses_before=image_before_clauses, variables_before=image_before_variables,
            clauses_after=len(learner.cnf), variables_after=learner.ids.top,
            added_clauses=len(learner.cnf)-image_before_clauses,
            added_variables=learner.ids.top-image_before_variables,
            added_literal_occurrences=image_extension['literal_occurrences'],
            maximum_added_clause_length=image_extension['max_clause_length']))
    check_transition_image_extension_records(dict(strengthened_records, **image_records),
                                              len(learner.cnf), learner.ids.top)
    put(rd / 'encoding_extensions.json', dict(config_sha256=sha(enc(cfg)),
        global_safety=extension, prefix_exclusions=prefix_extension, four_cases=four_extension,
        anchored_successor_order=anchored_extension,
        reachable_cutoff_order=reachable_extension,
        inactive_tail_order=inactive_extension,
        inactive_profile_support=profile_support,
        inactive_collector_support=collector_support,
        reverse_profile_collectors=reverse_collectors,
        full_closure=closure_extension, encoding_complete=True, **strengthened_records, **image_records))
    clause_cursor = variable_cursor = 0
    parent = None
    iteration = 0
    last_journal = None

    def save_query():
        nonlocal clause_cursor, variable_cursor, parent
        fragment = dict(iteration=iteration, config_sha256=sha(enc(cfg)), parent_sha256=parent,
            clauses=learner.cnf.view(clause_cursor),
            variables=[[i, learner.ids.obj(i)] for i in range(variable_cursor+1, learner.ids.top+1)],
            total_clauses=len(learner.cnf), total_variables=learner.ids.top)
        query_receipt = write_query_fragment(rd / 'queries' / (f'{iteration:06d}.json.gz'), fragment)
        query_hash = query_receipt['sha256']
        data = learner.dataset()
        data.update(config_sha256=sha(enc(cfg)), query_sha256=query_hash,
                    cumulative_refinements=iteration, native_search_state_saved=False,
                    bounded_probe_summary=probes.summary())
        storage_receipt = write_snapshot(rd, iteration, data, last_journal)
        clause_cursor, variable_cursor = len(learner.cnf), learner.ids.top
        parent = query_hash
        commit = dict(utc=now(), iteration=iteration, config_sha256=sha(enc(cfg)),
            query_sha256=parent, dataset_sha256=sha(enc(data)+b'\n'),
            total_clauses=clause_cursor, total_variables=variable_cursor,
            dataset_storage=storage_receipt,
            exact_native_resume_available=False, lean_theorem=False)
        put(rd / 'query_commits' / f'{iteration:06d}.json', commit)
        put(rd / 'checkpoint.json', commit)

    try:
        while True:
            require(iteration == 0, 'Full-closure constructor must not refine or restart')
            status('SAVING_QUERY', iteration=iteration, total_clauses=len(learner.cnf), total_variables=learner.ids.top)
            save_query()
            status('SOLVING', iteration=iteration, query_sha256=parent)
            tic = time.monotonic()
            sat = learner.solver.solve()
            solve_seconds = time.monotonic() - tic
            saved_model = learner.solver.get_model() if sat else None
            if not sat:
                status('SEALING_NATIVE_PROOF', iteration=iteration, satisfiable=False)
                proof = native_proof_capture.seal_native_proof(learner.solver, rd, sha(enc(cfg)), parent, sat)
                put(rd / 'terminal.json', dict(utc=now(), outcome='UNSAT_COMPUTED_UNFORMALIZED',
                    config_sha256=sha(enc(cfg)), query_sha256=parent,
                    iteration=iteration, total_clauses=clause_cursor,
                    total_variables=variable_cursor, native_proof_sha256=proof['sha256'], lean_theorem=False))
                status('UNSAT_COMPUTED_UNFORMALIZED', iteration=iteration)
                return
            automaton = learner.automaton(saved_model)
            model = dict(base=10, k=cfg['states'], delta=automaton.trans, accept=automaton.ends)
            candidate = dict(utc=now(), model=model, model_sha256=sha(enc(model)),
                config_sha256=sha(enc(cfg)), query_sha256=parent, iteration=iteration,
                solve_seconds=solve_seconds)
            candidate_path = rd / 'candidates' / f'{iteration:06d}.json'
            put(candidate_path, candidate)
            candidate_hash = sha(candidate_path.read_bytes())
            status('SEALING_NATIVE_PROOF', iteration=iteration, satisfiable=True, candidate_sha256=candidate_hash)
            proof = native_proof_capture.seal_native_proof(learner.solver, rd, sha(enc(cfg)), parent, sat)
            status('VALIDATING', iteration=iteration, model_sha256=candidate['model_sha256'])
            require(learner.ids.top == variable_cursor,
                    'Model decoding allocated variables after the saved query')
            require(automaton.accepts(fd.fold_integer(196)), 'Actual196 seed rejected')
            require(independent.run(model, (7, independent_folded.C(9))), 'Independent seed mismatch')
            require(all(automaton.accepts(w) for w in learner.positive),
                    'Candidate violates a forced-positive sample')
            require(all(not automaton.accepts(w) for w in learner.negative),
                    'Candidate violates a proved-negative sample')
            require(all(not automaton.accepts(u) or automaton.accepts(v)
                        for u, v in learner.implications),
                    'Candidate violates a physical closure sample')
            for label, prefix in enumerate(cfg['prefix_labels']):
                state = 0
                for letter in prefix:
                    state = automaton.trans[state][letter]
                require(state == label, 'Prefix label constraint violated')
            for row in prefix_rows:
                state = 0
                for letter in row['candidate_prefix']:
                    state = automaton.trans[state][letter]
                require(state != row['fixed_label'], 'Candidate violates an implied prefix exclusion')
            safety_stats, closure_stats = {}, {}
            bad = fd.safety_counterexample(automaton, stats=safety_stats)
            validation = dict(iteration=iteration, config_sha256=sha(enc(cfg)), query_sha256=parent,
                candidate_sha256=candidate_hash, safety_complete=True, safety_witness=bad,
                safety_stats=safety_stats, closure_complete=False, independent_check_complete=False)
            put(rd / 'validation' / f'{iteration:06d}.json', validation)
            require(bad is None,
                    'Global safety encoding disagrees with the original exact checker; inspect saved candidate')
            edge = fd.closure_counterexample(automaton, stats=closure_stats)
            validation.update(closure_complete=True, closure_witness=edge, closure_stats=closure_stats)
            put(rd / 'validation' / f'{iteration:06d}.json', validation)
            require(edge is None, 'Full original closure encoding disagrees with the exact checker; inspect saved candidate')
            if bad is None and edge is None:
                okay, info = independent.exact_check(model)
                validation.update(independent_check_complete=True, independent_result=okay,
                                  independent_info=info)
                put(rd / 'validation' / f'{iteration:06d}.json', validation)
                require(okay, 'Independent full check disagrees: ' + repr(info))
                put(rd / 'terminal.json', dict(utc=now(), outcome='CANDIDATE_EXACT_CHECK_PASSED',
                    config_sha256=sha(enc(cfg)), query_sha256=parent, iteration=iteration,
                    model_sha256=candidate['model_sha256'], independent_product_states=info,
                    candidate_sha256=candidate_hash, total_clauses=clause_cursor,
                    total_variables=variable_cursor, safety_stats=safety_stats, closure_stats=closure_stats,
                    native_proof_sha256=proof['sha256'], lean_theorem=False))
                status('CANDIDATE_EXACT_CHECK_PASSED', iteration=iteration)
                return
            raise AssertionError('Complete safety and closure checks did not return a verdict')
    finally:
        learner.solver.delete()

def supervise(args):
    rd = Path(args.run_dir).resolve()
    rd.mkdir(parents=True, exist_ok=True)
    with (rd / 'run.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        require(not any(path.name != 'run.lock' for path in rd.iterdir()),
                'Existing complete or partial attempt retained: no overwrite or silent native restart')
        require(args.samples is not None and args.samples_sha256 is not None,
                'An explicit reviewed continuation sample file and hash are required')
        require(len(args.samples_sha256) == 64 and
                all(c in '0123456789abcdef' for c in args.samples_sha256), 'Invalid sample hash')
        samples = checked_bytes(Path(args.samples), args.samples_sha256)
        require(args.probe_cache is not None and args.probe_cache_sha256 is not None,
                'A reviewed cache of previously completed bounded probes is required')
        require(len(args.probe_cache_sha256) == 64 and
                all(c in '0123456789abcdef' for c in args.probe_cache_sha256), 'Invalid cache hash')
        probe_cache = checked_bytes(Path(args.probe_cache), args.probe_cache_sha256)
        certificate = checked_bytes(CERTIFICATE, CERTIFICATE_SHA)
        prefix_report = checked_bytes(WORK / prefix_exclusion.REPORT_PATH, prefix_exclusion.REPORT_SHA)
        prefix_core_receipt = checked_bytes(WORK / prefix_exclusion.CORE_RECEIPT,
                                           prefix_exclusion.CORE_RECEIPT_SHA)
        prefix_proof = prefix_exclusion.check_core_gate(WORK)
        prefix_exclusion.check_binding()
        prefixes = json.loads(certificate)['prefixes']
        labels = [[]] + [p for p in prefixes if p]
        require(len(labels) == 20 and len({tuple(p) for p in labels}) == 20,
                'Twenty-prefix evidence malformed')
        require(args.states >= len(labels), 'State bound below recovered finite certificate')
        cfg = dict(protocol=PROTOCOL, base=10, seed=196,
            states=args.states, states_include_all_pair_reading_states=True,
            required_sink=False, prefix_labels=labels,
            prefix_pin_scope='State relabeling using reviewed twenty-prefix evidence; no UNSAT theorem claimed',
            solver='cadical195', python_sat=importlib.metadata.version('python-sat'),
            sources=source_manifest(), dataset_sha256=args.samples_sha256,
            prefix_certificate_sha256=CERTIFICATE_SHA,
            global_safety_monitor=True, compressed_datasets=True,
            full_original_closure=True, four_case_constraints=False, native_proof_logging=True,
            closure_representation='shared-native-incoming-profile-source-sets-before-output',
            incoming_profile_gate=prefix_exclusion.BINDING['incoming_profile_gate'],
            anchored_successor_gate=prefix_exclusion.BINDING['anchored_successor_gate'],
            anchored_successor_order='anchor20-symbol19-source-major-first-occurrence',
            reachable_cutoff_gate=prefix_exclusion.BINDING['reachable_cutoff_gate'],
            reachable_cutoff_order='anchor20-symbol19-reachable-prefix-first-occurrence',
            inactive_tail_gate=prefix_exclusion.BINDING['inactive_tail_gate'],
            inactive_tail_order='anchor20-symbol19-slot11-inactive-tail-reset-start0',
            inactive_profile_gate=prefix_exclusion.BINDING['inactive_profile_gate'],
            inactive_profile_order='anchor20-profile27-rc-both-coordinates-raw4-active-support',
            inactive_collector_order='existing-pool-collector-support-left-before-right-diagonal-once',
            reverse_profile_gate=prefix_exclusion.BINDING['reverse_profile_gate'],
            reverse_profile_order='source-set-major-a-b-then-target-input-major-a-b-output-order',
            profile_strengthened_gate=prefix_exclusion.BINDING['profile_strengthened_gate'],
            profile_strengthened_order='cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection',
            transition_image_gate=profile_transition_image_gate.BINDING,
            transition_image_order='existing-strengthened-then-image-definitions-input-output-projections',
            direct_closure_binding_sha256=sha(prefix_exclusion.BINDING_PATH.read_bytes()),
            dataset_storage_scheme=DATASET_STORAGE_SCHEMA, dataset_checkpoint_interval=CHECKPOINT_INTERVAL,
            memoized_negative_probes=True, probe_cache_sha256=args.probe_cache_sha256,
            compact_clause_storage=True,
            prefix_exclusions='explicit_new_common_suffix_213',
            prefix_exclusion_report_sha256=prefix_exclusion.REPORT_SHA,
            prefix_exclusion_core_receipt_sha256=prefix_exclusion.CORE_RECEIPT_SHA,
            recovery_mode='new_process_from_saved_constraints_with_full_original_closure',
            native_search_state_reused=False, native_learned_clauses_restored=False,
            parent_logical_query_sha256=prefix_exclusion.PARENT_QUERY_SHA,
            retained_completed_refinements=6805,
            sample_provenance=json.loads(samples).get('continuation_provenance'))
        validate_config(cfg, prefixes)
        prefix_exclusion.validate_inputs(samples, certificate, prefix_report, cfg)
        started = time.time()
        started_monotonic = time.monotonic()
        record = dict(started_utc=now(), config_sha256=sha(enc(cfg)),
            driver_sha256=sha(Path(__file__).read_bytes()),
            owner_guard_sha256=sha((ROOT / 'resume_protocol.py').read_bytes()),
            records_checker_sha256=sha((ROOT / 'direct36_transition_image_records.py').read_bytes()),
            memory_mib=args.memory_mib, total_seconds=args.total_seconds,
            storage_reserve_bytes=args.storage_reserve_mib * 2**20,
            storage_available_bytes=None, storage_minimum_available_bytes=None,
            storage_checks=0, storage_check_interval_seconds=0.5,
            single_solve_seconds=args.solve_seconds, native_restart=False,
            native_restart_field_scope='No in-place restart of this attempt; a new process uses saved constraints.',
            recovery_mode=cfg['recovery_mode'], native_search_state_reused=False,
            native_learned_clauses_restored=False, parent_logical_query_sha256=prefix_exclusion.PARENT_QUERY_SHA,
            retained_completed_refinements=6805, prefix_exclusion_lemma=prefix_proof,
            mathematical_status='UNRESOLVED', lean_theorem=False, outcome='UNKNOWN',
            phase='PREPARING', worker_log='worker.log', exact_native_resume_available=False)
        def storage_reserve_reached():
            volume = os.statvfs(rd)
            available = volume.f_bavail * volume.f_frsize
            record['storage_available_bytes'] = available
            previous_minimum = record['storage_minimum_available_bytes']
            record['storage_minimum_available_bytes'] = (available if previous_minimum is None
                                                        else min(previous_minimum, available))
            record['storage_checks'] += 1
            return available <= record['storage_reserve_bytes']

        def stop_before_worker_for_storage():
            if not storage_reserve_reached():
                return False
            record.update(finished_utc=now(), phase='FINISHED',
                wall_seconds=time.monotonic()-started_monotonic,
                stop_reason='storage_reserve', outcome='UNKNOWN', worker_started=False)
            put(rd / 'run.json', record)
            print(json.dumps(record, indent=2), flush=True)
            return True

        if stop_before_worker_for_storage():
            return
        put(rd / 'run.json', record)
        put(rd / 'config.json', cfg)
        atomic(rd / 'samples.json', samples)
        atomic(rd / 'initial_probe_cache.json', probe_cache)
        atomic(rd / 'prefix_certificate.json', certificate)
        atomic(rd / 'prefix_exclusion_report.json', prefix_report)
        atomic(rd / 'prefix_exclusion_core_receipt.json', prefix_core_receipt)
        incoming_profile_gate.copy_gate_receipts(WORK, rd, cfg['incoming_profile_gate'])
        anchored_successor_gate.copy_gate_receipts(WORK, rd, cfg['anchored_successor_gate'])
        reachable_cutoff_gate.copy_gate_receipts(WORK, rd, cfg['reachable_cutoff_gate'])
        inactive_tail_gate.copy_gate_receipts(WORK, rd, cfg['inactive_tail_gate'])
        inactive_profile_gate.copy_gate_receipts(WORK, rd, cfg['inactive_profile_gate'])
        reverse_profile_gate.copy_gate_receipts(WORK, rd, cfg['reverse_profile_gate'])
        profile_strengthened_gate.copy_gate_receipts(WORK, rd, cfg['profile_strengthened_gate'])
        profile_transition_image_gate.copy_gate_receipts(WORK, rd, cfg['transition_image_gate'])
        for name in ('queries', 'query_commits', 'datasets', 'candidates', 'refinements',
                     'validation', 'discovered_evidence'):
            (rd / name).mkdir(exist_ok=True)
        if stop_before_worker_for_storage():
            return
        log = (rd/'worker.log').open('wb', buffering=0)
        try:
            proc = subprocess.Popen([sys.executable, '-u', str(Path(__file__).resolve()), '--worker',
                '--run-dir', str(rd), '--memory-mib', str(args.memory_mib),
                '--lock-fd', str(lock.fileno()), '--owner-pid', str(os.getpid())],
                pass_fds=(lock.fileno(),), stdout=log, stderr=subprocess.STDOUT)
        except BaseException as exc:
            log.close()
            record.update(finished_utc=now(), phase='FINISHED', stop_reason='worker_start_failed:'+type(exc).__name__)
            put(rd/'run.json',record)
            raise
        record.update(phase='RUNNING',worker_pid=proc.pid,worker_started=True)
        put(rd/'run.json',record)
        reason, caught = None, None
        try:
            while proc.poll() is None:
                status_path = rd / 'status.json'
                state = json.loads(status_path.read_text()) if status_path.exists() else {}
                if storage_reserve_reached():
                    reason = 'storage_reserve'
                elif time.monotonic() - started_monotonic >= args.total_seconds:
                    reason = 'total_wall_limit'
                elif (state.get('pid') == proc.pid and state.get('phase') == 'SOLVING'
                      and time.monotonic() - state['monotonic'] >= args.solve_seconds):
                    reason = 'single_solve_wall_limit'
                if reason:
                    proc.kill()
                    proc.wait()
                    break
                time.sleep(0.5)
        except BaseException as exc:
            reason, caught = 'supervisor_exception:' + type(exc).__name__, exc
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
            os.fsync(log.fileno())
            log.close()
        terminal_path = rd / 'terminal.json'
        terminal = None
        if terminal_path.exists():
            try:
                terminal = checked_terminal(rd,cfg)
            except (ValueError,KeyError,TypeError,OSError) as exc:
                if reason == 'storage_reserve':
                    record['terminal_record_validation_error'] = repr(exc)
                else:
                    reason = 'terminal_record_validation_failed:' + repr(exc)
        record.update(finished_utc=now(), wall_seconds=time.monotonic()-started_monotonic,
            exit_code=proc.returncode, stop_reason=reason,
            outcome=terminal['outcome'] if terminal is not None and not reason and not proc.returncode else 'UNKNOWN',
            phase='FINISHED', worker_log_sha256=sha((rd/'worker.log').read_bytes()),
            peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        put(rd / 'run.json', record)
        print(json.dumps(record, indent=2), flush=True)
        if caught is not None:
            raise caught

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Validation assertions in pinned original sources must remain enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--worker', action='store_true')
    parser.add_argument('--run-dir', required=True)
    parser.add_argument('--states', type=int, default=36)
    parser.add_argument('--samples')
    parser.add_argument('--samples-sha256')
    parser.add_argument('--probe-cache')
    parser.add_argument('--probe-cache-sha256')
    parser.add_argument('--storage-reserve-mib', type=int, default=32)
    parser.add_argument('--memory-mib', type=int, default=384)
    parser.add_argument('--total-seconds', type=float, default=300)
    parser.add_argument('--solve-seconds', type=float, default=60)
    parser.add_argument('--lock-fd', type=int)
    parser.add_argument('--owner-pid', type=int)
    args = parser.parse_args()
    require(args.memory_mib >= 128 and args.storage_reserve_mib > 0 and args.states == 36 and
            all(math.isfinite(x) and x > 0 for x in (args.total_seconds, args.solve_seconds)),
            'Invalid resource/query bounds')
    if args.worker:
        worker(args)
    else:
        supervise(args)
