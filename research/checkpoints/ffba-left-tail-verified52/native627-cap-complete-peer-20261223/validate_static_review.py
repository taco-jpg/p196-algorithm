#!/usr/bin/env python3
"""Independent metadata, byte-identity and AST review; never imports subject code.

This program reads text/JSON only. It does not open an artifact, proof object,
runtime ZIP or original log, and does not run any provider, installer or proof.
"""
from pathlib import Path, PurePosixPath
import ast
import hashlib
import json
import re

BASE = Path('/workspace/scratch/ffba608bf883/ffba_recovery91')
SUBJECT = BASE / 'native627'
OUTPUT = BASE / 'native627_cap_peer'
checks = []
readbacks = {}


def check(name, value, detail=None):
    row = {'name': name, 'passed': bool(value)}
    if detail is not None:
        row['detail'] = detail
    checks.append(row)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def identity(raw):
    return {'bytes': len(raw), 'sha256': digest(raw),
            'computed_git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def read(path):
    raw = path.read_bytes()
    readbacks[str(path.relative_to(BASE))] = identity(raw)
    return raw


def text(path):
    return read(path).decode('utf-8')


def data(path):
    return json.loads(read(path))


def pin(path, expected, name):
    raw = read(path)
    found = identity(raw)
    check(name + ': complete bytes and SHA256',
          found['bytes'] == expected['bytes'] and found['sha256'] == expected['sha256'])
    if expected.get('git_blob'):
        check(name + ': computed Git blob', found['computed_git_blob'] == expected['git_blob'])
    return raw


def constants(source):
    result = {}
    for node in ast.parse(source).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                result[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                pass
    return result


def functions(source):
    return {node.name: ast.get_source_segment(source, node)
            for node in ast.parse(source).body if isinstance(node, ast.FunctionDef)}


def tuple_of(row):
    return {k: row[k] for k in ('module', 'imports', 'source_sha256', 'object_sha256')}


def provider_checks():
    p = SUBJECT / 'provider'
    source = text(p / 'copy_original624_selected291.py')
    old = text(p / 'history/copy_original621_selected288.py')
    spec = data(p / 'copy624_spec.json')
    check('provider current fixed source', digest(source.encode()) ==
          '5c114145a8cd9e46b1846ade94716d0923b78b03eaf1e3859a4937c314e1b5b1')
    check('provider actual executed predecessor', digest(old.encode()) ==
          'ca2114b447fa86166ad35207655dd1a7f6255221c1a960041ac6dbeb2fe2b170')
    check('provider spec fixed bytes', digest((p / 'copy624_spec.json').read_bytes()) ==
          '92ce7815d0e423794660ac5da90dd5bdf9b2883c63c46919779879a527edba91')
    for name, row in spec['input_pins'].items():
        pin(p / name, row, 'provider input ' + name)
    core = data(p / 'core626.json')
    accepted = data(p / 'original624_acceptance.json')
    retained = data(p / 'retained_artifact_metadata.json')
    old_plan = data(p / 'original624_target_plan.json')
    prior = data(p / 'prior_selected288_pairs.json')
    selected = data(p / 'selected291_pairs.json')
    auth = data(p / 'transport_bound_authorization.json')
    check('current core626 cardinality/uniqueness', core['accepted_count'] == len(core['pairs']) ==
          len({x['module'] for x in core['pairs']}) == 626)
    check('Root original prefix only', accepted['status'] == 'ACCEPTED_EXACT_THREE_ORIGINAL_PREFIX_BATCH_FAILED'
          and accepted['previous_accepted_count'] == 623 and accepted['accepted_count'] == 626
          and accepted['accepted_ordinals'] == [624, 625, 626]
          and accepted['whole_batch_passed'] is False and accepted['whole_batch_acceptance'] is None
          and accepted['accepted_prefix_unchanged'] is True)
    check('Root three appended tuples exact', accepted['new_pairs'] == core['pairs'][623:626])
    check('original run/job/attempt/candidate',
          (accepted['run'], accepted['job'], accepted['attempt'], accepted['original_candidate']) ==
          (51994212083, 160759202976, 1, '1dab08287d846de6d5e32665ffb211034b12651f'))
    artifact = retained['artifacts'][0]
    check('one exact original624 artifact', len(retained['artifacts']) == 1 and
          artifact['id'] == 17929338815 and artifact['size_in_bytes'] == 3864514010 and
          artifact['digest'] == 'sha256:a1d503acbffa6b6f7a9c98f831751d61581ae92a34ffca1c1bf7a032e992b9bf'
          and artifact['workflow_run']['id'] == 51994212083 and
          artifact['workflow_run']['head_sha'] == accepted['original_candidate'])
    check('specific Root expanded-bound authorization', auth['artifact_id'] == artifact['id'] and
          auth['artifact_bytes'] == auth['expanded_member_total_bound'] == 3864514010 and
          auth['max_members'] == 10000 and auth['max_selected_proof_member_bytes'] == 67108864 and
          auth['native_rlimit_as_bytes'] == 8589934592 and
          auth['native_rlimit_cpu_seconds'] == auth['native_subprocess_wall_seconds'] == 1200)
    check('original upload roots', old_plan['paths']['new_target_work_child'] ==
          'p196_native624_three_same_j_remaining' and
          old_plan['paths']['provider_work_children']['original621'] == 'p196_native624_original621_copy288')
    check('old30/117 plan retained', len(old_plan['targets']) == 30 and
          sum(len(t['expected_audits']) for t in old_plan['targets']) == 117)
    original_workflow = text(p / 'evidence/original_workflow.yml.txt')
    check('executed original upload compression and hidden files',
          '          compression-level: 0\n' in original_workflow and
          '          include-hidden-files: true\n' in original_workflow)
    check('old288 and selected291 cardinality', len(prior) == 288 and len(selected) == 291)
    check('selected ordinals strict', [r['ordinal'] for r in selected] ==
          sorted({r['ordinal'] for r in selected}))
    by_prior = {r['module']: r for r in prior}
    original = {r['module']: r for r in accepted['successful_targets']}
    old_targets = {r['module']: r for r in old_plan['targets'][:3]}
    check('selected exact union', {r['module'] for r in selected} == set(by_prior) | set(original)
          and set(by_prior).isdisjoint(original))
    check('failed target absent from selected accepted inputs',
          accepted['failed_target']['module'] not in {r['module'] for r in selected})
    total = 0
    emitted = set()
    suffixes = []
    for row in selected:
        module, ordinal = row['module'], row['ordinal']
        check('accepted tuple ' + module, tuple_of(row) == core['pairs'][ordinal - 1])
        check('accepted topological order ' + module,
              all(not d.startswith('P196.') or d in emitted for d in row['imports']))
        emitted.add(module)
        new = module in original
        if new:
            saved = original[module]
            check('new accepted prefix position ' + module,
                  ordinal == 623 + saved['position'] and saved['position'] in (1, 2, 3)
                  and row['source_sha256'] == saved['source_sha256']
                  and row['object_sha256'] == saved['object_sha256']
                  and row['imports'] == old_targets[module]['direct_imports'])
        else:
            saved = by_prior[module]
            check('unchanged prior tuple ' + module, all(row[k] == saved[k] for k in
                  ('ordinal', 'module', 'imports', 'source_sha256', 'object_sha256')))
        check('provenance ' + module, row['provenance'] ==
              ('ORIGINAL624_ACCEPTED_PREFIX_TARGET' if new else 'ORIGINAL624_SELECTED288_INPUT'))
        for kind, extension in [('source', '.lean'), ('object', '.olean')]:
            item = row[kind]
            relative = module.replace('.', '/') + extension
            suffix = 'p196_native624_three_same_j_remaining/lean/' + relative
            expected_size = (old_targets[module]['source_bytes'] if kind == 'source'
                             else saved['object_bytes']) if new else saved[kind]['bytes']
            check(kind + ' original member identity ' + module,
                  item['relative'] == relative and item['archive_suffix'] == suffix and
                  item['original_absolute_path'] == '/home/runner/work/_temp/' + suffix and
                  item['bytes'] == expected_size and 0 < expected_size <= 67108864 and
                  item['sha256'] == row[kind + '_sha256'] and item['mode'] == '0444' and
                  item['full_archive_member'] is None and str(PurePosixPath(relative)) == relative)
            if new:
                command = saved['original_builder_result']['steps'][0]['command']
                check(kind + ' new original command location ' + module,
                      item['original_absolute_path'] == command[-1 if kind == 'source' else -2])
            total += item['bytes']
            suffixes.append(suffix)
    runtime = spec['auxiliary_runtime_archive']
    check('selected proof bytes and unique members', total == 180314958 and len(suffixes) == len(set(suffixes)) == 582)
    check('runtime exact body and executed enclosing root', runtime['bytes'] == 560416578 and
          runtime['sha256'] == '52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38' and
          runtime['archive_suffix'] == 'p196_native624_original621_copy288/runtime/P196_Completion36_Runtime_51818078399.zip'
          and runtime['original_absolute_path'] == '/home/runner/work/_temp/' + runtime['archive_suffix']
          and runtime['mode'] == '0444' and runtime['full_archive_member'] is None)
    check('583 selected bodies / exact total', total + runtime['bytes'] == spec['selected_total_bytes'] ==
          auth['selected_bytes'] == 740731536 and spec['opened_member_body_limit'] == 583)
    check('first observation claims remain pending', spec['member_identity']['full_zip_prefix_observed'] is False
          and spec['member_identity']['crc32_observed'] is False and auth['prefix_and_crc_previously_observed'] is False)
    check('complete enclosing ZIP metadata bound only explicitly raised',
          spec['guards']['max_archive_expanded_bytes'] == 3864514010 and
          spec['guards']['max_archive_members'] == 10000 and
          spec['guards']['max_accepted_source_or_object_member_bytes'] == 67108864 and
          spec['guards']['transport_disk_free_minimum_bytes'] == 4672354410)
    check('nested original621 body excluded',
          spec['explicit_transport_bound_delta']['nested_original621_zip']['body_open_or_extraction_allowed'] is False)
    delta = data(p / 'source_delta.json')
    current = old
    for i, stage in enumerate(delta['stages']):
        if stage['kind'] == 'literal':
            check('provider delta occurrence ' + str(i + 1), current.count(stage['before']) == stage['count'])
            current = current.replace(stage['before'], stage['after'])
        else:
            mapping, matches = stage['mapping'], []
            def substitute(match):
                token = match.group(0)
                if token in mapping:
                    matches.append({'before': token, 'after': mapping[token]})
                return mapping.get(token, token)
            current = re.sub(r'\b\d+\b', substitute, current)
            check('provider simultaneous token stage ' + str(i + 1), matches == stage['matches'])
    check('complete24-stage forward identity', len(delta['stages']) == 24 and current == source)
    for stage in reversed(delta['stages']):
        if stage['kind'] == 'literal':
            current = current.replace(stage['after'], stage['before'])
        else:
            mapping = {v: k for k, v in stage['mapping'].items()}
            current = re.sub(r'\b\d+\b', lambda m: mapping.get(m.group(0), m.group(0)), current)
    check('complete24-stage inverse identity', current == old)
    old_functions, new_functions = functions(old), functions(source)
    utilities = ['require', 'sha', 'encoded', 'file_sha', 'canonical_local', 'member_name', 'read_pinned_json', 'safe_error']
    check('exact12 provider functions/no addition', len(old_functions) == len(new_functions) == 12 and
          set(new_functions) == (set(old_functions) - {'copy621'}) | {'copy624'})
    for name in utilities:
        check('literal provider utility ' + name, new_functions[name] == old_functions[name])
    check('provider no subject subprocess or proof import', not any(isinstance(n, (ast.Import, ast.ImportFrom)) and
          any(a.name in ('subprocess', 'lean', 'lake') for a in n.names) for n in ast.walk(ast.parse(source))))
    check('provider only reviewed downloader dispatch', source.count('module.download_artifact(') == 1 and
          'spec_from_file_location(\n            "p196_existing_artifact_downloader", helper)' in source)
    check('provider only fixed member body opener', source.count('archive.open(') == 1 and
          'receipt["opened_archive_member_bodies"] <= 583' in source)
    check('provider correct acceptance/runtime/download binding',
          'acceptance["accepted_ordinals"] == [624, 625, 626]' in source and
          'P196_Original624_51994212083.zip' in source and
          'p196_native624_original624_copy288' not in source)
    return core, selected, old_plan


def controls_checks(core, selected, old_plan):
    p = SUBJECT / 'controls'
    predecessor = BASE / 'native624/controls'
    plan_raw = read(p / 'target_plan.json')
    plan = json.loads(plan_raw)
    manifest_raw = read(p / 'controls_manifest.json')
    manifest = json.loads(manifest_raw)
    for row in manifest['files']:
        pin(p / row['path'], row, 'control manifest ' + row['path'])
    for name in manifest['python_asts']:
        ast.parse(text(p / name), filename=name)
        check('Python AST only ' + name, True)
    check('control authority literal provider core', data(p / 'core626.json') == core)
    check('authority input hash', digest(read(p / plan['authority']['core_file_in_packet'])) ==
          plan['authority']['core_sha256'] == '7a9efb1ea99e1d1fa7fcdff3f9368c1ba9cd7b2ec7f9277b959e4dde6f99b1dd')
    check('single provider original624', len(plan['providers']) == 1 and plan['providers'][0]['id'] == 'original624')
    provider = plan['providers'][0]
    input_raw = read(p / provider['input_manifest_file'])
    check('provider input manifest pin', digest(input_raw) == provider['input_manifest_sha256'])
    input_manifest = json.loads(input_raw)
    for row in input_manifest['files']:
        pin(SUBJECT / 'provider' / row['path'], row, 'control provider input ' + row['path'])
    for name in input_manifest['python_asts']:
        ast.parse(text(SUBJECT / 'provider' / name), filename=name)
        check('provider Python AST only ' + name, True)
    check('provider source identity in executable plan', provider['script_sha256'] ==
          provider['source_identity']['sha256'] ==
          '5c114145a8cd9e46b1846ade94716d0923b78b03eaf1e3859a4937c314e1b5b1')
    closure_raw = read(p / plan['authority']['closure_file'])
    closure = json.loads(closure_raw)
    check('accepted closure pin', digest(closure_raw) == plan['authority']['closure_sha256'])
    check('closure exact selected291 tuples', closure['pairs'] ==
          [dict(ordinal=r['ordinal'], **tuple_of(r)) for r in selected])
    catalog_raw = read(p / plan['provider_catalog']['file'])
    catalog = json.loads(catalog_raw)
    check('provider catalog pin', digest(catalog_raw) == plan['provider_catalog']['sha256'])
    check('provider catalog exact291 and no superset', catalog['providers'] == {'original624': selected}
          and catalog['union_pairs'] == catalog['selected_pairs'] == 291
          and catalog['excluded_superset_modules'] == [])
    check('fixed27/109 cohort', len(plan['targets']) == 27 and
          len({r['module'] for r in plan['targets']}) == 27 and
          sum(len(r['expected_audits']) for r in plan['targets']) == 109)
    check('literal old5 through old30 target records', plan['targets'][1:] == old_plan['targets'][4:])
    first = plan['targets'][0]
    check('first target is only old4 proof repair', first['module'] == old_plan['targets'][3]['module'] and
          first['source_sha256'] == 'fe300fd4fa623a20b4cb59e1cb044d81856d90f19ac1b282ac8ad93f1c5f2fdb' and
          first['source_bytes'] == 15963 and first['direct_imports'] == old_plan['targets'][3]['direct_imports'] and
          first['expected_audits'] == old_plan['targets'][3]['expected_audits'])
    check('first proof repair full peer pin', first['source_review']['sha256'] ==
          '32a63a0d0820d27787585c37e091584afc7a83efd2bb4259c76394d0f11f3af4')
    check('whole previous native624 Tail4772 peer literal',
          digest(read(p / 'adopted_peers/native624_complete_tail_peer.json')) ==
          digest(read(SUBJECT / 'provider/adopted_peers/native624_tail_full_review.json')) ==
          'c3f1bc801393db193de44be1f9b6363b818afa2835729e28f73af0ed1ce0c99c')
    accepted = {r['module']: r for r in core['pairs']}
    previous = set()
    reachable = set()
    def visit(module):
        if not module.startswith('P196.') or module in reachable:
            return
        check('reachable accepted dependency ' + module, module in accepted)
        if module not in accepted:
            return
        reachable.add(module)
        for child in accepted[module]['imports']:
            visit(child)
    total = 0
    source_order = []
    for i, target in enumerate(plan['targets'], 1):
        raw = pin(p / target['source_file'],
                  {'sha256': target['source_sha256'], 'bytes': target['source_bytes'],
                   'git_blob': target['source_git_blob']}, 'target ' + str(i))
        source = raw.decode()
        imports = re.findall(r"^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$", source, re.M)
        audits = re.findall(r"^#print axioms ([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$", source, re.M)
        check('target import contract ' + str(i), imports == target['direct_imports'])
        check('target exact audit requests ' + str(i), len(audits) == len(target['expected_audits']) and
              all(sum(e == a or e.endswith('.' + a) for e in target['expected_audits']) == 1 for a in audits))
        check('target fixed local guards ' + str(i), target['autoImplicit_false'] is True and
              target['max_heartbeats'] == '4000000' and 'set_option autoImplicit false' in source and
              re.findall(r'^set_option maxHeartbeats ([0-9]+)', source, re.M) == ['4000000'])
        check('target not accepted or repeated ' + str(i), target['module'] not in accepted and
              target['module'] not in previous)
        for dependency in imports:
            if dependency.startswith('P196.') and dependency not in previous:
                visit(dependency)
        previous.add(target['module'])
        total += len(raw)
        source_order.append({'position': i, 'module': target['module'], 'sha256': target['source_sha256'],
                             'bytes': len(raw), 'audits': len(audits)})
    check('exact transitive closure of fixed27', reachable == {r['module'] for r in selected})
    check('fixed source total', total == 355404)
    check('no accepted old1-3 replay', not ({t['module'] for t in old_plan['targets'][:3]} & previous))
    check('native resource record completely unchanged', plan['resources'] == old_plan['resources'])
    r = plan['resources']
    check('fixed memory/time/thread/heartbeat guards', r['rlimit_as_bytes'] == 8589934592 and
          r['rlimit_cpu_seconds'] == r['subprocess_wall_timeout_seconds'] == 1200 and
          r['lean_threads'] == r['cpu_affinity_slots'] == 1 and r['lean_flag'] == '-j1' and
          r['max_heartbeats'] == 4000000 and r['guards_changed'] is False)
    check('unchanged pinned runtime with only transport metadata replaced',
          {k: v for k, v in plan['runtime'].items() if k != 'transport'} ==
          {k: v for k, v in old_plan['runtime'].items() if k != 'transport'})
    check('new runtime transport points at original624', plan['runtime']['transport'] == {
          'kind': 'ORIGINAL624_PROVIDER_SAVED_RUNTIME_ZIP', 'provider_id': 'original624',
          'archive_relative': 'runtime/P196_Completion36_Runtime_51818078399.zip',
          'transport_artifact_id': 17929338815,
          'transport_zip_sha256': 'a1d503acbffa6b6f7a9c98f831751d61581ae92a34ffca1c1bf7a032e992b9bf',
          'additional_downloads': 0})
    check('no automatic acceptance or old targets', plan['acceptance']['automatic_catalog_append'] is False and
          plan['acceptance']['accepted_compile_or_checker_targets'] == [] and
          plan['acceptance']['recompile_accepted'] is False and plan['acceptance']['replay_accepted'] is False)
    delta = data(p / 'control_delta.json')
    for row in delta['unchanged_files']:
        raw = pin(p / row['path'], row, 'unchanged control ' + row['path'])
        check('literal executed624 control ' + row['path'], raw == read(predecessor / row['path']))
    harness = text(p / 'run_new_targets.py')
    runtime = text(p / 'restore_runtime36.py')
    builder = text(p / 'trusted_build.py')
    preflight = text(p / 'validate_static.py')
    old_harness = text(p / 'history/original624_run_new_targets.py.txt')
    old_runtime = text(p / 'history/original624_restore_runtime36.py.txt')
    check('actual predecessor harness evidence pin', digest(old_harness.encode()) ==
          'e4abfd6f37fb046cc2d48ebd56ea298cdeec771fceb916644d34ed8f2998d404')
    check('actual predecessor runtime evidence pin', digest(old_runtime.encode()) ==
          '1a42900a0791624ff362f618b1a7e5469002a10c14ba246564710a3b1b1f19eb')
    check('current harness plan/core constants', constants(harness)['PLAN_SHA'] == digest(plan_raw) and
          constants(harness)['CORE_SHA'] == plan['authority']['core_sha256'])
    check('current runtime plan constant', constants(runtime)['PLAN_SHA'] == digest(plan_raw))
    check('harness source/object staging byte guard corrected',
          'selected_bytes == plan["provider_catalog"]["selected_bytes"] == 180314958' in harness)
    check('harness582 staged-file guard corrected',
          'actual_staged == expected_staged and len(actual_staged) == 582' in harness)
    check('runtime artifact custody corrected', 'rec["transport_artifact_id"] = 17929338815' in runtime and
          'rec["runtime_transport"] = "ORIGINAL624_PROVIDER_SAVED_RUNTIME_ZIP"' in runtime and
          'runtime["runtime_transport"] == "ORIGINAL624_PROVIDER_SAVED_RUNTIME_ZIP"' in harness)
    check('correct27-target final status', 'PASS_27_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING' in harness and
          'PASS_30_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING' not in harness)
    check('unchanged complete harness function set', set(functions(harness)) == set(functions(old_harness)))
    check('unchanged complete runtime function set', set(functions(runtime)) == set(functions(old_runtime)))
    for name in ['require', 'sha', 'canonical', 'read_json', 'write', 'copy_new', 'inspect_pairs',
                 'memory_available', 'tools_unchanged', 'original_receipt', 'verify_success',
                 'inspect_sources', 'inspect_completed']:
        check('literal unchanged harness function ' + name, functions(harness)[name] == functions(old_harness)[name])
    for name in ['require', 'sha', 'canonical', 'safe_error', 'write']:
        check('literal unchanged runtime function ' + name, functions(runtime)[name] == functions(old_runtime)[name])
    check('builder unchanged8GiB/1200s wall and CPU',
          'resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))' in builder and
          'resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))' in builder and
          'preexec_fn=limits, timeout=1200' in builder)
    check('builder import prevented from reading arbitrary argv targets',
          'sys.argv = [str(helper_path)]' in harness and 'sys.argv = saved_argv' in harness and
          'builder.build(target["module"])' in harness)
    check('native child secret removal unchanged',
          'builder.ENV.pop("P196_GITHUB_TOKEN", None)' in harness and
          'builder.ENV.pop("GITHUB_TOKEN", None)' in harness and
          'env.pop("P196_GITHUB_TOKEN", None)' in runtime and 'env.pop("GITHUB_TOKEN", None)' in runtime)
    check('preflight remains AST-only project handling', 'ast.parse(' in preflight and
          not re.search(r'^import (subprocess|importlib)', preflight, re.M))
    workflow = text(p / 'workflow.template.yml.txt')
    check('workflow pinned preflight manifest', '--manifest-sha ' + digest(manifest_raw) in workflow)
    check('workflow exact branch and original attempt',
          'ci/ffba-trailing-pairs-repair627-20261223' in workflow and
          "github.run_attempt == 1" in workflow and 'cancel-in-progress: false' in workflow)
    check('workflow readonly token permissions', '  contents: read\n  actions: read\n' in workflow and
          '          persist-credentials: false\n' in workflow and
          workflow.count('P196_GITHUB_TOKEN: ${{ github.token }}') == 1)
    check('workflow exact action pins',
          'uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262' in workflow and
          'uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02' in workflow)
    check('workflow current scripts and copy624 arguments',
          'copy_original624_selected291.py' in workflow and workflow.count('--copy624-work') == 2 and
          '--copy621-work' not in workflow and 'Run27 fixed new targets' in workflow)
    check('workflow always preserves partial evidence',
          '        if: always()\n' in workflow and '          include-hidden-files: true\n' in workflow and
          '          compression-level: 0\n' in workflow and '          retention-days: 90\n' in workflow)
    for child in [plan['paths']['preflight_work_child'], plan['paths']['provider_work_children']['original624'],
                  plan['paths']['runtime_work_child'], plan['paths']['new_target_work_child']]:
        check('workflow executed and retained work child ' + child,
              '$RUNNER_TEMP/' + child in workflow and '${{ runner.temp }}/' + child in workflow)
    workflow_timeouts = re.findall(r'^\s*timeout-minutes: ([0-9]+)', workflow, re.M)
    old_workflow = text(SUBJECT / 'provider/evidence/original_workflow.yml.txt')
    check('workflow fixed job and step timeouts', workflow_timeouts ==
          re.findall(r'^\s*timeout-minutes: ([0-9]+)', old_workflow, re.M))
    check('two independent sparse input siblings',
          '            research/checkpoints/ffba-left-tail-verified52/native627-trailing-pairs-runtime-controls-20261223\n' in workflow and
          '            research/checkpoints/ffba-left-tail-verified52/original624-selected291-byte-provider-20261223\n' in workflow)
    (OUTPUT / 'target_order.json').write_text(json.dumps(source_order, indent=2, sort_keys=True) + '\n')


def author_binding_checks():
    binding_raw = read(SUBJECT / 'LOCAL_BINDING.json')
    recovery_raw = read(SUBJECT / 'COMPLETE_RECOVERY_MAP.json')
    check('final author binding exact pin', len(binding_raw) == 48650 and digest(binding_raw) ==
          '3ba4aa7f21193adfded88c80f709861f22dcf6dda47be483d8c6388798f507bb')
    check('final author complete map exact pin', len(recovery_raw) == 4280431 and digest(recovery_raw) ==
          '1ada7c5a33d0440f252742520f91debef33e612542e08941b90fc57fe7121b7f')
    binding, recovery = json.loads(binding_raw), json.loads(recovery_raw)
    check('complete map embeds literal final binding', recovery['binding_text'].encode() == binding_raw
          and recovery['binding'] == binding and recovery['binding_identity'] == identity(binding_raw))
    pairs = {(r['section'], r['path']) for r in binding['files']}
    check('108 unique final author paths', len(binding['files']) == len(pairs) == binding['exact_file_count'] == 108)
    total = 0
    for row in binding['files']:
        path = SUBJECT / row['section'] / row['path']
        raw = read(path)
        check('author full-byte readback ' + row['section'] + '/' + row['path'],
              identity(raw) == {k: row[k] for k in ('bytes', 'sha256', 'computed_git_blob')})
        check('author exact actual local path ' + row['section'] + '/' + row['path'], str(path) == row['local_path'])
        check('author complete recovery text ' + row['section'] + '/' + row['path'],
              recovery['sections'][row['section']]['files'][row['path']].encode() == raw)
        total += len(raw)
    check('author exact file total', total == binding['exact_file_bytes'] == 3911565)
    actual = {(section, str(p.relative_to(SUBJECT / section))) for section in recovery['sections']
              for p in (SUBJECT / section).rglob('*') if p.is_file()}
    check('author actual section inventory exact', actual == pairs)
    map_paths = {(section, path) for section, value in recovery['sections'].items() for path in value['files']}
    check('author map path inventory exact', map_paths == pairs)
    validation = data(SUBJECT / 'preparation/author_validation.json')
    check('author2734 record retained as metadata only', validation['status'] == 'PASS' and
          validation['check_count'] == len(validation['checks']) == 2734 and validation['failed'] == []
          and all(v == 0 for v in validation['execution'].values()))
    migration = data(SUBJECT / 'preparation/scope_migration_checklist.json')
    check('author field migration matrix exact', migration['status'] == 'PASS' and
          all(r['actual'] == r['expected'] and r['pass'] is True for r in migration['fields']))
    attach = data(SUBJECT / 'preparation/sparse_checkout_attachment_readback.json')
    check('text-only sparse attachment explicit scope', attach['status'] == 'PASS' and
          attach['subject_import_or_execution'] is False and attach['workflow_activated'] is False and
          attach['verified_text_files'] == len(attach['files']) == 82)
    prefixes = {s: v['prefix'] for s, v in recovery['sections'].items()}
    for row in attach['files']:
        path = Path(attach['preview_root']) / prefixes[row['section']] / row['path']
        raw = read(path)
        check('actual sparse sibling full readback ' + row['section'] + '/' + row['path'],
              identity(raw) == {k: row[k] for k in ('bytes', 'sha256', 'computed_git_blob')} and
              raw == read(SUBJECT / row['section'] / row['path']))
    expected = {(s, p) for s, p in pairs if s in ('provider', 'controls') and p != 'SECTION_MANIFEST.json'}
    check('sparse preview covers every execution-section body',
          {(r['section'], r['path']) for r in attach['files']} == expected)
    check('future candidate is separately recorded and unactivated',
          binding['candidate']['parent'] == '8e3f25244dc76f673518143e9bf99d45d92d9d40' and
          binding['candidate']['tree'] == '18057429e56778b7c59a165c7dbacb65c702c05a' and
          binding['candidate']['ref_created'] is False and
          binding['candidate']['final_candidate_activation_intake_owner'] == 'Root')
    check('current author section Git identities not claimed published',
          binding['section_git_ids_are_computed_not_claimed_published'] is True)


def main():
    core, selected, old_plan = provider_checks()
    controls_checks(core, selected, old_plan)
    author_binding_checks()
    OUTPUT.mkdir(exist_ok=True)
    result = {'schema': 'p196-native627-cap-independent-static-review/v1',
              'status': 'PASS' if all(x['passed'] for x in checks) else 'FAIL',
              'checks': checks, 'check_count': len(checks),
              'failed': [x for x in checks if not x['passed']],
              'subject_imports': 0, 'subject_executions': 0, 'artifact_calls': 0,
              'archive_body_reads': 0, 'original_log_reads': 0, 'native_calls': 0}
    (OUTPUT / 'validation.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    (OUTPUT / 'input_readbacks.json').write_text(json.dumps(readbacks, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': result['status'], 'checks': len(checks), 'failed': result['failed']}))


if __name__ == '__main__':
    main()
