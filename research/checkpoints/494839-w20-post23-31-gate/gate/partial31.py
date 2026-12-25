#!/usr/bin/env python3
"""Restore thirty actual, still-unreplayed outputs; never write the replay ledger."""
import importlib.util
import math
import os
import runpy
import sys
from pathlib import Path

ORIGINAL = "8e165dad8cc74bd72eeed0a65a3774179d53b483"
RECENT_ORIGINAL = "69ac5ed6ceccfd04adc85028034ec61e5da1b9fb"
PREVIOUS_ORIGINAL = "f7116d7c7f766c17a8cb2c17b2ae3c9c198814a9"
EARLIER_ORIGINAL = "f2a638d144d56461ba2560e07eda7134eb601baf"
FIRST_ORIGINAL = "c1358f81037671b62473cb23d9722cb4cc7863ca"
STATUS = "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
REPORT = "w20-partial31-intake.json"
LEDGER = ".lake/kernel-replay-ok.json"
REUSED = {
    'P196.W20ScalarT240.Head45EarlierSeconds',
    'P196.W20ScalarT240.Head9Third43Cut',
    'P196.W20ScalarT240.Terminal42B14Boundary',
    'P196.W20ScalarT240.Terminal42FifthBounds',
    'P196.W20ScalarT240.Terminal43B14Control',
    'P196.W20ScalarT240.Terminal43FifthFinite',
    'P196.W20ScalarT240.Terminal43NineCut',
    'P196.W20ScalarT240.Terminal44B14Boundary',
    'P196.W20ScalarT240.Terminal48B14Back',
    'P196.W20ScalarT240.Terminal48B14BackFinite',
    'P196.W20ScalarT240.Terminal48B14EarlierProfile',
    'P196.W20ScalarT240.Terminal48B14FifthProfile',
    'P196.W20ScalarT240.Terminal48B14FiveProfile',
    'P196.W20ScalarT240.Terminal48B14Head',
    'P196.W20ScalarT240.Terminal48B14HeadProfile',
    'P196.W20ScalarT240.Terminal48C14Back',
    'P196.W20ScalarT240.Terminal48C14BackFinite',
    'P196.W20ScalarT240.Terminal48C5Back',
    'P196.W20ScalarT240.Terminal48C5BackFinite',
    'P196.W20ScalarT240.Terminal48D14Back',
    'P196.W20ScalarT240.Terminal48D14BackFinite',
    'P196.W20ScalarT240.Terminal48D5Back',
    'P196.W20ScalarT240.Terminal48D5BackFinite',
    'P196.W20ScalarT240.Terminal53B13FifthChain',
    'P196.W20ScalarT240.Terminal53B13FifthChainFinite',
    'P196.W20ScalarT240.Terminal53B13NineControl',
    'P196.W20ScalarT240.Terminal53B13Profile',
    'P196.W20ScalarT240.Terminal53B13Target',
    'P196.W20ScalarT240.Terminal53B13WindowControl',
    'P196.W20ScalarT240.Terminal53SixProfile',
}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def outputs(module):
    stem = module.replace(".", "/")
    return {".lake/build/lib/lean/" + stem + x for x in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")} | {
            ".lake/build/ir/" + stem + x for x in (".c", ".c.hash")}


def cost(value):
    need(type(value) in (int, float) and math.isfinite(value)
         and 0 <= value <= 1200, "Invalid retained resource cost")
    return value


def runtime():
    root = Path(os.environ["GATE_ROOT"])
    spec = importlib.util.spec_from_file_location("fixed31_foundation", root / "gate/foundation23.py")
    foundation = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(foundation)
    cfg, root, gate, _, safe, temp = foundation.runtime()
    relative = str(root / "gate/partial31.py")
    raw = safe["read_regular"](Path.cwd(), relative)
    safe["check_pin"](raw, cfg["support_files"]["gate/partial31.py"], relative)
    need(raw == gate["git_file"](os.environ["GITHUB_SHA"], relative),
         "Selective helper differs from the current source")
    return cfg, root, gate, foundation, safe, temp


def repair_map(cfg, gate, safe):
    pin = cfg["repair_map"]
    raw = safe["read_regular"](Path.cwd(), pin["path"])
    safe["check_pin"](raw, pin, "single reviewed repair map")
    need(raw == gate["git_file"](os.environ["GITHUB_SHA"], pin["path"]),
         "Repair map differs from current Git bytes")
    value = safe["json_data"](raw)
    need(value["source_changes_ready"] is True
         and (value["frozen_selected_modules"], value["frozen_groups"],
              value["frozen_endpoints"]) == (31, 21, 63), "Repair scope differs")
    revisions = {row["module"]: row for row in value["revisions"]}
    need(len(revisions) == len(value["revisions"]) == 1 and not set(revisions) & REUSED,
         "Repair or reuse union differs")
    for module, row in revisions.items():
        need(row["path"] == "lean/" + module.replace(".", "/") + ".lean"
             and row["verification_status"] ==
                 "PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED"
             and row["all_public_statements_imports_options_and_endpoint_audits_unchanged"] is True,
             "Unreviewed source replacement")
    return value, revisions


def authenticate(raw, pins, cfg, revisions, foundation, safe, temp):
    need((pins['schema'], pins['status'], pins['source_commit'], pins['run_id'],
          pins['job_id'], pins['run_attempt'], pins['artifact_id']) ==
         ('p196-fixed31-thirty-unreplayed-intake-v1', STATUS, ORIGINAL,
          51695751830, 159804876888, 1, 17813307544), 'Previous failed prebuild identity differs')
    need(set(pins['reuse_modules']) == REUSED and len(pins['reuse_modules']) == 30,
         'Selective thirty-object scope differs')
    files = foundation.zip_members(raw, pins['zip'], safe)
    for name, pin in pins['raw_pins'].items():
        safe['check_pin'](files[name], pin, name)
    meta = safe['json_data'](files['artifact-source.json'])
    need(meta['status'] == STATUS and meta['source_commit'] == ORIGINAL
         and meta['acceptance_inferred'] is False and meta['ledger_modified'] is False,
         'Original partial label differs')
    env = meta['environment']
    need((env['GITHUB_RUN_ID'], env['GITHUB_RUN_ATTEMPT'], env['GITHUB_SHA'],
          env['CANONICAL_OUTCOME']) == ('51695751830', '1', ORIGINAL, 'failure'),
         'Actual previous run binding differs')
    need(len(files) == 202 and len(meta['preserved_files']) == 200
         and set(files) == set(meta['preserved_files']) | {'artifact-source.json','lake.tar.zst'},
         'Exact previous ZIP inventory differs')
    for name, pin in meta['preserved_files'].items():
        safe['check_pin'](files[name], pin, name)
    safe['check_pin'](files['lake.tar.zst'], pins['archive'], 'Original inner archive')
    need(meta['archive_sha256'] == pins['archive']['sha256']
         and meta['archive_bytes'] == pins['archive']['bytes'], 'Inner archive binding differs')
    cache = safe['json_data'](files['cache-files.json'])
    need(cache['schema'] == 1 and cache['status'] == STATUS
         and cache['archive_kind'] == 'partial-import-closure-builds-and-actual-ledger'
         and cache['ledger'] == LEDGER and len(cache['files']) == 996, 'Exact996 cache inventory differs')
    temporary = 'w20-partial31-original.tar.zst'
    safe['atomic_write'](temp, temporary, files['lake.tar.zst'],
                         safe['read_regular'](temp, temporary, missing=True))
    members = foundation.scan_archive(temp / temporary, cache, safe)
    need(sum(map(len,members.values())) == 113934859, 'Expanded archive size differs')
    old = safe['json_data'](files['evidence/INPUTS.json'])
    binding = safe['json_data'](files['evidence/w20-downstream-input-binding.json'])
    bound = safe['json_data'](files['evidence/w20-downstream-cache-binding.json'])
    receipt = safe['json_data'](files['evidence/w20-prebuild-verification.json'])
    resource = safe['json_data'](files['evidence/w20-resource-monitor.json'])
    old_intake = safe['json_data'](files['evidence/w20-partial31-intake.json'])
    recent_resource = safe['json_data'](files['evidence/w20-partial31-prior-resource.json'])
    prior_resource = safe['json_data'](files['evidence/w20-partial31-previous-prebuild-resource.json'])
    earlier_resource = safe['json_data'](files['evidence/w20-partial31-earlier-prebuild-resource.json'])
    original_resource = safe['json_data'](files['evidence/w20-partial31-original-resource.json'])
    historical = pins['historical_partial_retry']
    previous_historical = historical['historical_partial_retry']
    earlier_historical = previous_historical['historical_partial_retry']
    first_historical = earlier_historical['historical_partial_retry']
    need(historical == old['partial_retry'] and historical['source_commit'] == RECENT_ORIGINAL
         and historical['run_id'] == 51691965354
         and previous_historical['source_commit'] == PREVIOUS_ORIGINAL
         and previous_historical['run_id'] == 51688092432
         and earlier_historical['source_commit'] == EARLIER_ORIGINAL
         and earlier_historical['run_id'] == 51682979957
         and first_historical['source_commit'] == FIRST_ORIGINAL
         and first_historical['run_id'] == 51673925052
         and pins['diagnostic'] == first_historical['diagnostic'],
         'Original twenty-six-object and earlier seven-plus-seven-plus-ten provenance differs')
    for current_name, old_name, original_pins in [
        ('evidence/w20-partial31-prior-resource.json','evidence/w20-resource-monitor.json',historical),
        ('evidence/w20-partial31-prior-prebuild.json','evidence/w20-prebuild-verification.json',historical),
        ('evidence/w20-partial31-previous-prebuild-resource.json','evidence/w20-resource-monitor.json',previous_historical),
        ('evidence/w20-partial31-previous-prebuild-verification.json','evidence/w20-prebuild-verification.json',previous_historical),
        ('evidence/w20-partial31-earlier-prebuild-resource.json','evidence/w20-resource-monitor.json',earlier_historical),
        ('evidence/w20-partial31-earlier-prebuild-verification.json','evidence/w20-prebuild-verification.json',earlier_historical),
        ('evidence/w20-partial31-original-resource.json','evidence/w20-resource-monitor.json',first_historical),
        ('evidence/w20-partial31-prior-verification.json','evidence/w20-downstream-verification.json',first_historical)]:
        safe['check_pin'](files[current_name], original_pins['raw_pins'][old_name], current_name)
    old_map_raw = files['evidence/retry-support/REPAIR9_MAP.json']
    safe['check_pin'](old_map_raw, historical['raw_pins']['evidence/retry-support/REPAIR9_MAP.json'],
                      'Unchanged original nine-repair map')
    old_map = safe['json_data'](old_map_raw)
    old_revisions = {x['module']:x for x in old_map['revisions']}
    need(len(old_revisions) == 9 and old_map['source_changes_ready'] is True,
         'Historical original repair scope differs')
    prior_map_raw = files['evidence/retry-support/REPAIR5_MAP.json']
    safe['check_pin'](prior_map_raw, historical['raw_pins']['evidence/retry-support/REPAIR5_MAP.json'],
                      'Unchanged five-repair map')
    prior_map = safe['json_data'](prior_map_raw)
    prior_revisions = {x['module']:x for x in prior_map['revisions']}
    earlier_failed = safe['json_data'](files['evidence/w20-partial31-earlier-prebuild-failed-history.json'])
    earlier_prebuild = safe['json_data'](files['evidence/w20-partial31-earlier-prebuild-verification.json'])
    need(len(prior_revisions) == 5 and prior_map['source_changes_ready'] is True
         and earlier_failed['source_commit'] == earlier_resource['source_commit'] == EARLIER_ORIGINAL
         and earlier_failed['run_id'] == 51682979957
         and earlier_failed['canonical_started'] is False and earlier_failed['acceptance_inferred'] is False
         and earlier_failed['resource_sha256'] == safe['digest'](files['evidence/w20-partial31-earlier-prebuild-resource.json'])
         and earlier_failed['modules'] == old_intake['earlier_failed_prebuild_source_history']
         and set(earlier_failed['modules']) == set(prior_revisions)
         and earlier_prebuild['source_commit'] == EARLIER_ORIGINAL
         and earlier_prebuild['canonical_started'] is False and earlier_prebuild['prebuild_ledger_modified'] is False,
         'Earlier five failed-source history differs')
    for module, row in prior_revisions.items():
        seconds = cost(earlier_resource['module_totals_seconds'][module])
        expected_history = dict(source_pin=row['original'], observed_failed_compile_seconds=seconds,
            stdout=row['diagnostic']['stdout'], stderr=row['diagnostic']['stderr'],
            canonical_started=False, accepted_object_cost_claimed=False)
        need(earlier_failed['modules'][module] == expected_history
             and seconds == row['diagnostic']['actual_source_cost_seconds'],
             'Earlier failed-source cost or complete-log identity differs')
    previous_map_raw = files['evidence/retry-support/REPAIR2_MAP.json']
    safe['check_pin'](previous_map_raw, historical['raw_pins']['evidence/retry-support/REPAIR2_MAP.json'], 'Unchanged two-repair map')
    previous_map = safe['json_data'](previous_map_raw)
    previous_revisions = {x['module']:x for x in previous_map['revisions']}
    previous_failed = safe['json_data'](files['evidence/w20-partial31-previous-prebuild-failed-history.json'])
    previous_prebuild = safe['json_data'](files['evidence/w20-partial31-previous-prebuild-verification.json'])
    need(len(previous_revisions) == 2 and previous_map['source_changes_ready'] is True
         and previous_failed['source_commit'] == prior_resource['source_commit'] == PREVIOUS_ORIGINAL
         and previous_failed['run_id'] == 51688092432
         and previous_failed['canonical_started'] is False and previous_failed['acceptance_inferred'] is False
         and previous_failed['resource_sha256'] == safe['digest'](files['evidence/w20-partial31-previous-prebuild-resource.json'])
         and previous_failed['modules'] == old_intake['previous_failed_prebuild_source_history']
         and set(previous_failed['modules']) == set(previous_revisions)
         and previous_prebuild['source_commit'] == PREVIOUS_ORIGINAL
         and previous_prebuild['canonical_started'] is False and previous_prebuild['prebuild_ledger_modified'] is False,
         'Previous two failed-source history differs')
    for module, row in previous_revisions.items():
        seconds = cost(prior_resource['module_totals_seconds'][module])
        expected_history = dict(source_pin=row['original'], observed_failed_compile_seconds=seconds,
            stdout=row['diagnostic']['stdout'], stderr=row['diagnostic']['stderr'],
            canonical_started=False, accepted_object_cost_claimed=False)
        need(previous_failed['modules'][module] == expected_history
             and seconds == row['diagnostic']['actual_source_cost_seconds'],
             'Previous failed-source cost or complete-log identity differs')
    recent_map_raw = files['evidence/retry-support/REPAIR1_MAP.json']
    safe['check_pin'](recent_map_raw, old['repair_map'], 'Unchanged previous one-repair map')
    recent_map = safe['json_data'](recent_map_raw)
    recent_revisions = {x['module']:x for x in recent_map['revisions']}
    recent_failed = safe['json_data'](files['evidence/w20-partial31-prebuild-failed-history.json'])
    recent_prebuild = safe['json_data'](files['evidence/w20-partial31-prior-prebuild.json'])
    need(len(recent_revisions) == 1 and recent_map['source_changes_ready'] is True
         and recent_failed['source_commit'] == recent_resource['source_commit'] == RECENT_ORIGINAL
         and recent_failed['run_id'] == 51691965354
         and recent_failed['canonical_started'] is False and recent_failed['acceptance_inferred'] is False
         and recent_failed['resource_sha256'] == safe['digest'](files['evidence/w20-partial31-prior-resource.json'])
         and recent_failed['modules'] == old_intake['failed_prebuild_source_history']
         and set(recent_failed['modules']) == set(recent_revisions)
         and recent_prebuild['source_commit'] == RECENT_ORIGINAL
         and recent_prebuild['canonical_started'] is False and recent_prebuild['prebuild_ledger_modified'] is False,
         'Recent one failed-source history differs')
    for module, row in recent_revisions.items():
        seconds = cost(recent_resource['module_totals_seconds'][module])
        expected_history = dict(source_pin=row['original'], observed_failed_compile_seconds=seconds,
            stdout=row['diagnostic']['stdout'], stderr=row['diagnostic']['stderr'],
            canonical_started=False, accepted_object_cost_claimed=False)
        need(recent_failed['modules'][module] == expected_history
             and seconds == row['diagnostic']['actual_source_cost_seconds'],
             'Recent failed-source cost or complete-log identity differs')
    closure = meta['current_import_closure_sha256']
    need(len(closure) == 143 and closure == old['preservation_import_closure_sha256']
         == binding['current_import_closure_sha256'] == bound['current_import_closure_sha256']
         and set(cache['modules']) == set(closure), 'Original full source closure differs')
    selected = {m for p in old['projects'].values() for m in p['modules']}
    need(len(selected) == 31 and REUSED | set(revisions) <= selected
         and old['projects'] == cfg['projects'] and old['registry_files'] == cfg['registry_files'],
         'Frozen31 registration differs')
    prior = set(historical['reuse_modules']); added = REUSED - prior
    need(len(prior) == 26 and len(added) == 4 and prior <= REUSED, 'Actual twenty-six-plus-four origin split differs')
    need(receipt['source_commit'] == ORIGINAL
         and receipt['status'] == 'PREBUILD_FAILED_CANONICAL_NOT_RUN'
         and receipt['canonical_started'] is False and receipt['canonical_returncode'] is None
         and receipt['mathematical_acceptance_inferred'] is False
         and receipt['prebuild_ledger_modified'] is False
         and 'evidence/w20-downstream-verification.json' not in files,
         'Unexpected canonical acceptance or invocation')
    rows = {x['module']:x for x in receipt['rows']}
    need(len(rows) == len(receipt['rows']) == 5
         and {m for m,x in rows.items() if x['status']=='built-unreplayed'} == added
         and {m for m,x in rows.items() if x['status']=='prebuild-failed'} == set(revisions)
         and {m for m,x in rows.items() if x['status']=='blocked-not-invoked'} == selected-REUSED-set(revisions)
         and set(receipt['preserved_unreplayed_modules']) == prior,
         'Exact actual4 success/1 failure/0 blocked scope differs')
    need(all(rows[m]['returncode']==0 for m in added)
         and all(rows[m]['returncode']==1 for m in revisions)
         and all(rows[m]['returncode'] is None for m in selected-REUSED-set(revisions)),
         'Actual compiler exits differ')
    need(resource['source_commit'] == ORIGINAL and resource['status'] == 'failed'
         and resource['canonical_returncode'] == resource['driver_returncode'] == 1
         and resource['actual_canonical_returncode'] is None and resource['canonical_was_started'] is False
         and resource['violations'] == [] and resource['replay_ledger_modified_by_monitor'] is False
         and resource['invocation_limit_seconds'] == resource['module_limit_seconds'] == 1200
         and resource['memory_limit_bytes'] == 6442450944,
         'Previous failed prebuild resource boundary differs')
    need(resource['monitor_sha256'] == old['support_files']['gate/resource_monitor.py']['sha256']
         and resource['scope_adapter_sha256'] == old['support_files']['gate/prebuild_monitor.py']['sha256']
         and resource['scope_driver_sha256'] == old['support_files']['gate/prebuild_verify.py']['sha256']
         and resource['canonical_command'] == receipt['canonical_command']
         and resource['driver_receipt_sha256'] == safe['digest'](files['evidence/w20-prebuild-verification.json']),
         'Previous continuous monitor/driver binding differs')
    compiled = added | set(revisions)
    need(len(resource['invocations']) == 5 and set(resource['module_totals_seconds']) == compiled
         and {x['module'] for x in resource['invocations']} == compiled
         and all(x['kind']=='compile' for x in resource['invocations']),
         'Unexpected prior compiler/replay invocation scope')
    for module in compiled:
        observed = sum(x['elapsed_seconds'] for x in resource['invocations'] if x['module']==module)
        need(math.isclose(observed, cost(resource['module_totals_seconds'][module]), abs_tol=1e-9),
             'Actual invocation cost differs')
    ledger_raw = members[LEDGER]
    safe['check_pin'](ledger_raw, pins['ledger'], 'Actual untouched serialized ledger')
    ledger = safe['ledger_data'](ledger_raw)
    need(len(ledger) == 6560 and selected.isdisjoint(ledger)
         and ledger_raw == files['evidence/w20-foundation31-prebuild-ledger.json']
         and safe['digest'](ledger_raw) == receipt['ledger_before_sha256']
             == bound['prebuild_ledger_sha256'], 'Actual saved ledger differs')
    available = set(cfg['expected_existing112_sha256']) | REUSED
    need(len(available) == 142, 'Previous142-object union differs')
    exact_members = {LEDGER}
    for module, expected_hash in closure.items():
        source_name = 'sources/lean/'+module.replace('.','/')+'.lean'
        need(safe['digest'](files[source_name]) == expected_hash, 'Archived source hash differs')
        expected = outputs(module) if module in available else (
            {'.lake/build/lib/lean/'+module.replace('.','/')+'.ilean'} if module in revisions else set())
        need(set(cache['modules'][module]) == expected, 'Actual module output scope differs: '+module)
        exact_members |= expected
    need(set(members) == exact_members, 'Unexpected original output or missing member')
    toolchain = files['evidence/lean-toolchain'].decode().strip()
    objects, costs = {}, {}
    for module in sorted(available):
        info = safe['object_info'](members,module,toolchain)
        obj = dict(actual_object_key=info['computed_key'], olean_sha256=info['.olean']['sha256'],
                   trace_sha256=info['.trace']['sha256'], source_sha256=closure[module])
        if module not in REUSED:
            expected_foundation = dict(obj)
            if module in cfg['fourth2']['selected_sources']:
                expected_foundation['accepted_key'] = obj['actual_object_key']
            need(expected_foundation == bound['authenticated_foundation_objects'][module]
                 and ledger.get(module) == bound['foundation_ledger_entries'][module],
                 'Actual foundation identity or ledger entry differs')
            continue
        objects[module] = obj
        if module in prior:
            need(obj == historical['objects'][module] == old_intake['objects'][module]
                 == bound['unreplayed_reused_objects'][module], 'Original twenty-six object identities differ')
            prior_row = old_intake['prior_object_resources'][module]
            origin = prior_row['original_source_commit']
            if module in first_historical['reuse_modules']:
                need(origin == FIRST_ORIGINAL, 'First seven-object origin differs')
                seconds = cost(original_resource['module_totals_seconds'][module])
                resource_pin = first_historical['raw_pins']['evidence/w20-resource-monitor.json']['sha256']
            elif module in earlier_historical['reuse_modules']:
                need(origin == EARLIER_ORIGINAL, 'Second seven-object origin differs')
                seconds = cost(earlier_resource['module_totals_seconds'][module])
                resource_pin = earlier_historical['raw_pins']['evidence/w20-resource-monitor.json']['sha256']
            elif module in previous_historical['reuse_modules']:
                need(origin == PREVIOUS_ORIGINAL, 'Third ten-object origin differs')
                seconds = cost(prior_resource['module_totals_seconds'][module])
                resource_pin = previous_historical['raw_pins']['evidence/w20-resource-monitor.json']['sha256']
            else:
                need(origin == RECENT_ORIGINAL, 'Fourth two-object origin differs')
                seconds = cost(recent_resource['module_totals_seconds'][module])
                resource_pin = historical['raw_pins']['evidence/w20-resource-monitor.json']['sha256']
        else:
            prior_row = None
            seconds = cost(resource['module_totals_seconds'][module])
            origin, resource_pin = ORIGINAL, pins['raw_pins']['evidence/w20-resource-monitor.json']['sha256']
        costs[module] = dict(obj,known_same_object_compile_replay_seconds=seconds,
            original_source_commit=origin,original_resource_sha256=resource_pin,
            cost_kind='ACTUAL_UNREPLAYED_OBJECT_COMPILATION',acceptance_inferred=False)
        if prior_row is not None:
            need(costs[module] == prior_row == bound['prior_unreplayed_object_resources'][module]
                 == historical['prior_object_resources'][module],
                 'Original twenty-six actual cost lineage differs')
        need(seconds == resource['known_prior_plus_current_module_seconds'][module],
             'Original same-object cost was reset')
    for name,pin in bound['foundation_output_files'].items():
        safe['check_pin'](members[name],pin,'Preserved foundation output')
    for name,pin in bound['unreplayed_output_files'].items():
        safe['check_pin'](members[name],pin,'Preserved original twenty-six output')
    need(len(bound['foundation_output_files']) == 784 and len(bound['unreplayed_output_files']) == 182,
         'Prior966 output scope differs')
    expected_outputs = set().union(*(outputs(m) for m in REUSED))
    need(objects == pins['objects'] and costs == pins['prior_object_resources']
         and len(expected_outputs) == 210 and set(pins['output_files']) == expected_outputs,
         'Thirty actual object/cost/output pins differ')
    for name,pin in pins['output_files'].items():
        need(pin == cache['files'][name], 'Pinned output record differs')
        safe['check_pin'](members[name],pin,name)
    failed_history = {}
    for module,row in revisions.items():
        need(cost(resource['module_totals_seconds'][module]) == row['diagnostic']['actual_source_cost_seconds'],
             'Actual failed source cost differs from root repair map')
        for stream in ('stdout','stderr'):
            name = 'evidence/w20-prebuild-logs/'+module+'.'+stream+'.log'
            safe['check_pin'](files[name],row['diagnostic'][stream],'Complete actual failed-target '+stream)
        failed_history[module] = dict(source_pin=row['original'],
            observed_failed_compile_seconds=resource['module_totals_seconds'][module],
            stdout=row['diagnostic']['stdout'],stderr=row['diagnostic']['stderr'],
            canonical_started=False,accepted_object_cost_claimed=False)
    return dict(files=files,members=members,cache=cache,closure=closure,old=old,
        receipt=receipt,resource=resource,ledger_raw=ledger_raw,toolchain=toolchain,
        objects=objects,costs=costs,selected=selected,original_resource=original_resource,
        old_revisions=old_revisions,failed_prebuild_history=failed_history,
        earlier_failed_prebuild_history=earlier_failed['modules'],
        previous_failed_prebuild_history=previous_failed['modules'],
        recent_failed_prebuild_history=recent_failed['modules'],
        protected_files_sha256=binding['preserved_files_sha256'])


def diagnostics(cfg, pins, revisions, gate, safe, bundle):
    diagnostic = pins["diagnostic"]
    need((diagnostic["source_commit"], diagnostic["compiled_source"], diagnostic["run_id"],
          diagnostic["job_id"]) == ("b8ad289152513256eb96ea352cafe565d27785bc", FIRST_ORIGINAL,
          51677375801, 159744143644), "Actual diagnostic identity differs")
    raw = {}
    for name, pin in diagnostic["files"].items():
        path = diagnostic["retention_root"] + "/raw/" + name
        raw[name] = safe["read_regular"](Path.cwd(), path)
        safe["check_pin"](raw[name], pin, path)
        need(raw[name] == gate["git_file"](os.environ["GITHUB_SHA"], path)
             == gate["git_file"](diagnostic["retention_commit"], path),
             "Diagnostic evidence differs from original retained bytes")
    resource = safe["json_data"](raw["resource-monitor.json"])
    result = safe["json_data"](raw["results.json"])
    history = safe["json_data"](raw["failed-source-cost-history.json"])
    done = safe["json_data"](raw["COMPLETION.json"])
    intake = safe["json_data"](raw["intake.json"])
    need(resource["source_commit"] == FIRST_ORIGINAL and resource["violations"] == []
         and resource["status"] == "passed" and resource["canonical_returncode"] == 0
         and resource["workflow_source_commit"] == diagnostic["source_commit"]
         and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200
         and resource["memory_limit_bytes"] == 6442450944
         and resource["replay_ledger_modified_by_monitor"] is False
         and set(resource["module_totals_seconds"]) == set(revisions)
         and all(x["kind"] == "compile" and x["module"] in revisions
                 for x in resource["invocations"]), "Diagnostic resource record differs")
    need(result["status"] == "ALL_NINE_DIAGNOSTICS_RECORDED"
         and result["compiled_source_commit"] == FIRST_ORIGINAL
         and result["workflow_source_commit"] == diagnostic["source_commit"]
         and result["acceptance_claimed"] is False and result["official_replays"] == 0
         and result["all_restored_outputs_unchanged"] is True and result["ledger_unchanged"] is True,
         "Diagnostic collection must not imply mathematical acceptance")
    rows = {x["module"]: x for x in result["results"]}
    need(len(rows) == len(result["results"]) == 9 and set(rows) == set(revisions)
         and all(x["returncode"] == 1 for x in rows.values()), "Nine actual failed exits differ")
    need(done["status"] == "DIAGNOSTIC_COLLECTION_COMPLETED"
         and done["acceptance_claimed"] is False and done["ledger_modified"] is False
         and done["accepted_foundations_recompiled"] is False and done["official_replays"] == 0
         and done["target_exit_codes"] == {m: 1 for m in revisions}
         and done["resource_sha256"] == safe["digest"](raw["resource-monitor.json"])
         and done["results_sha256"] == safe["digest"](raw["results.json"]),
         "Diagnostic completion binding differs")
    need(intake["source_commit"] == FIRST_ORIGINAL and intake["ledger_entries"] == 6560
         and intake["ledger_sha256"] == pins["ledger"]["sha256"]
         and intake["acceptance_inferred"] is False and intake["ledger_entries_created"] is False,
         "Diagnostic original ledger binding differs")
    need(history["acceptance_claimed"] is False and history["official_replays"] == 0
         and set(history["modules"]) == set(revisions)
         and history["original_resource_sha256"] ==
             pins["raw_pins"]["evidence/w20-resource-monitor.json"]["sha256"]
         and history["diagnostic_resource_sha256"] == safe["digest"](raw["resource-monitor.json"]),
         "Failed-source resource history differs")
    for module, row in revisions.items():
        item, declared = history["modules"][module], row["diagnostic"]
        prior = cost(bundle["resource"]["module_totals_seconds"][module])
        current = cost(resource["module_totals_seconds"][module])
        need(item["source_pin"] == row["original"] and item["accepted_object_cost_claimed"] is False
             and item["prior_failed_canonical_compile_seconds"] == prior
             and item["diagnostic_compile_seconds"] == current
             and item["cumulative_failed_source_compile_seconds"] == prior + current
             and declared["original_compile_seconds"] == prior
             and declared["diagnostic_compile_seconds"] == current
             and declared["cumulative_original_source_seconds"] == prior + current,
             "Original-source cost lineage differs: " + module)
        cost(prior + current)
        for stream in ("stdout", "stderr"):
            need(rows[module][stream + "_bytes"] == declared[stream]["bytes"]
                 and rows[module][stream + "_sha256"] == declared[stream]["sha256"],
                 "Actual complete diagnostic output binding differs")
    return dict(raw=raw, history=history["modules"])


def bind_current(cfg, root, gate, safe, temp, bundle, revisions):
    repo = Path.cwd()
    need(set(cfg["preservation_import_closure_sha256"]) == set(bundle["closure"]),
         "Current retained import closure differs")
    for module in bundle["closure"]:
        path = "lean/" + module.replace(".", "/") + ".lean"
        old, current = bundle["files"]["sources/" + path], safe["read_regular"](repo, path)
        need(current == gate["git_file"](os.environ["GITHUB_SHA"], path), "Uncommitted source")
        if module in revisions:
            safe["check_pin"](old, revisions[module]["original"], "Original failed source")
            safe["check_pin"](current, revisions[module]["replacement"], "Reviewed proof-only repair")
        else:
            need(current == old, "An unchanged source differs: " + module)
        need(safe["digest"](current) == cfg["preservation_import_closure_sha256"][module],
             "Current source closure fingerprint differs")
    spec = importlib.util.spec_from_file_location("partial31_lean_source", "tools/lean_source.py")
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)
    seen, todo = set(), list(REUSED)
    while todo:
        module = todo.pop()
        if module == "Std" or module in seen:
            continue
        need(module in bundle["closure"] and module not in revisions,
             "A reused object depends on a repaired source")
        seen.add(module)
        todo.extend(parser.imports(safe["read_regular"](repo,
                    "lean/" + module.replace(".", "/") + ".lean").decode()))
    need(safe["read_regular"](repo, "lean/lean-toolchain") == bundle["files"]["evidence/lean-toolchain"],
         "Pinned toolchain differs")
    for path, fingerprint in [("tools/verify.py", bundle["protected_files_sha256"]["tools/verify.py"]),
        ("tools/lean_source.py", bundle["protected_files_sha256"]["tools/lean_source.py"])]:
        need(gate["sha"](path) == fingerprint, "Protected verification tool differs")
    ledger_raw = safe["read_regular"](repo / "lean", LEDGER)
    need(ledger_raw == bundle["ledger_raw"], "Current actual serialized ledger differs")
    intake_raw = safe["read_regular"](temp, "w20-fourth2-intake.json")
    intake = safe["json_data"](intake_raw)
    need(intake["status"] == "TWO_AUTHENTIC_ACCEPTED_FOURTH53_ENTRIES_MERGED"
         and intake["source_commit"] == os.environ["GITHUB_SHA"]
         and intake["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and intake["ledger_after_sha256"] == safe["digest"](ledger_raw),
         "Selective restore must follow this source's genuine Fourth2 intake")
    for module in cfg["expected_existing112_sha256"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name) == bundle["members"][name],
                 "Actual foundation output differs: " + name)
    for module in bundle["selected"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name, missing=True) is None,
                 "Unexpected unbound selected output: " + name)
    return dict(ledger_raw=ledger_raw, fourth_intake_sha256=safe["digest"](intake_raw),
                reused_import_closure=sorted(seen))


def installed_objects(repo, bundle, safe):
    result = {}
    for module in sorted(REUSED):
        actual = {name: safe["read_regular"](repo / "lean", name) for name in outputs(module)}
        info = safe["object_info"](actual, module, bundle["toolchain"])
        result[module] = dict(actual_object_key=info["computed_key"],
            olean_sha256=info[".olean"]["sha256"], trace_sha256=info[".trace"]["sha256"],
            source_sha256=bundle["closure"][module])
    need(result == bundle["objects"], "Restored actual object identity differs")
    return result


def install_outputs(repo, pins, bundle, plan, safe):
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"],
         "Actual ledger changed before selective restore")
    for name in pins["output_files"]:
        need(safe["read_regular"](repo / "lean", name, missing=True) is None,
             "A restore target appeared after planning")
    actions = {}
    for name in sorted(pins["output_files"]):
        actions[name] = safe["atomic_write"](repo / "lean", name, bundle["members"][name], None)
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"],
         "Selective restore changed actual ledger bytes")
    installed_objects(repo, bundle, safe)
    return actions


def main():
    need(sys.argv[1:] == ["install"], "usage: partial31.py install")
    cfg, root, gate, foundation, safe, temp = runtime()
    pins, repo = cfg["partial_retry"], Path.cwd()
    need(safe["read_regular"](temp, REPORT, missing=True) is None, "Intake receipt already exists")
    _, revisions = repair_map(cfg, gate, safe)
    raw = safe["read_regular"](temp, "w20-partial31-original/closure.zip")
    bundle = authenticate(raw, pins, cfg, revisions, foundation, safe, temp)
    diagnostic = diagnostics(cfg, pins["historical_partial_retry"]["historical_partial_retry"]["historical_partial_retry"]["historical_partial_retry"], bundle["old_revisions"],
                             gate, safe, {"resource": bundle["original_resource"]})
    plan = bind_current(cfg, root, gate, safe, temp, bundle, revisions)
    for name, data in [
        ("w20-partial31-prior-resource.json", bundle["files"]["evidence/w20-resource-monitor.json"]),
        ("w20-partial31-prior-verification.json", bundle["files"]["evidence/w20-partial31-prior-verification.json"]),
        ("w20-partial31-original-resource.json", bundle["files"]["evidence/w20-partial31-original-resource.json"]),
        ("w20-partial31-earlier-prebuild-resource.json", bundle["files"]["evidence/w20-partial31-earlier-prebuild-resource.json"]),
        ("w20-partial31-earlier-prebuild-verification.json", bundle["files"]["evidence/w20-partial31-earlier-prebuild-verification.json"]),
        ("w20-partial31-earlier-prebuild-failed-history.json", bundle["files"]["evidence/w20-partial31-earlier-prebuild-failed-history.json"]),
        ("w20-partial31-previous-prebuild-resource.json", bundle["files"]["evidence/w20-partial31-previous-prebuild-resource.json"]),
        ("w20-partial31-recent-prebuild-resource.json", bundle["files"]["evidence/w20-partial31-prior-resource.json"]),
        ("w20-partial31-previous-prebuild-verification.json", bundle["files"]["evidence/w20-partial31-previous-prebuild-verification.json"]),
        ("w20-partial31-recent-prebuild-verification.json", bundle["files"]["evidence/w20-partial31-prior-prebuild.json"]),
        ("w20-partial31-previous-prebuild-failed-history.json", bundle["files"]["evidence/w20-partial31-previous-prebuild-failed-history.json"]),
        ("w20-partial31-recent-prebuild-failed-history.json", bundle["files"]["evidence/w20-partial31-prebuild-failed-history.json"]),
        ("w20-partial31-prior-prebuild.json", bundle["files"]["evidence/w20-prebuild-verification.json"]),
        ("w20-partial31-diagnostic-resource.json", diagnostic["raw"]["resource-monitor.json"]),
        ("w20-partial31-failed-source-history.json", diagnostic["raw"]["failed-source-cost-history.json"])]:
        foundation.store_exact(temp, name, data, safe)
    failed_history = dict(schema="p196-fixed31-failed-prebuild-source-history-v1",
        source_commit=ORIGINAL, run_id=pins["run_id"], canonical_started=False,
        resource_sha256=pins["raw_pins"]["evidence/w20-resource-monitor.json"]["sha256"],
        modules=bundle["failed_prebuild_history"], acceptance_inferred=False)
    foundation.store_exact(temp, "w20-partial31-prebuild-failed-history.json",
                           safe["json_bytes"](failed_history), safe)
    actions = install_outputs(repo, pins, bundle, plan, safe)
    for module in cfg["expected_existing112_sha256"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name) == bundle["members"][name],
                 "A foundation output changed during selective restore")
    ledger_after = safe["read_regular"](repo / "lean", LEDGER)
    need(ledger_after == plan["ledger_raw"], "Ledger changed after selective restore")
    receipt = dict(
        schema="p196-fixed31-thirty-unreplayed-intake-receipt-v1",
        status="UNACCEPTED_THIRTY_OBJECTS_RESTORED",
        source_commit=os.environ["GITHUB_SHA"], inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=gate["sha"](root / "gate/partial31.py"),
        original_source_commit=ORIGINAL, original_run_id=pins["run_id"],
        original_job_id=pins["job_id"], original_canonical_status="not-invoked",
        original_prebuild_status="PREBUILD_FAILED_CANONICAL_NOT_RUN",
        retention_commit=pins["retention_commit"], raw_evidence=pins["raw_pins"],
        repair_map=cfg["repair_map"],
        objects=installed_objects(repo, bundle, safe), output_files=pins["output_files"],
        outputs=actions, restored_module_count=30, restored_output_count=210,
        prior_object_resources=bundle["costs"], failed_source_history=diagnostic["history"],
        diagnostic_evidence=pins["diagnostic"],
        failed_prebuild_source_history=bundle["failed_prebuild_history"],
        earlier_failed_prebuild_source_history=bundle["earlier_failed_prebuild_history"],
        previous_failed_prebuild_source_history=bundle["previous_failed_prebuild_history"],
        recent_failed_prebuild_source_history=bundle["recent_failed_prebuild_history"],
        ledger_before_sha256=safe["digest"](plan["ledger_raw"]),
        ledger_after_sha256=safe["digest"](ledger_after), ledger_entries=6560,
        fourth_intake_sha256=plan["fourth_intake_sha256"],
        reused_import_closure=plan["reused_import_closure"],
        all_foundation_outputs_unchanged=True, archived_ledger_installed=False,
        acceptance_inferred=False, ledger_modified=False, new_replay_entries=0,
        compiler_or_checker_executed=False,
        cost_policy="Carry actual thirty-object compilation costs from their five original runs into first official replay; retain all failed-source and diagnostic histories separately.")
    safe["atomic_write"](temp, REPORT, safe["json_bytes"](receipt), None)
    print("Thirty actual unreplayed objects restored;210 outputs exact;112 foundations and saved ledger unchanged.")


if __name__ == "__main__":
    main()
