#!/usr/bin/env python3
"""Freeze only saved20289's reviewed first-gate sources; never invoke proof tools."""
import argparse
import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OLD = ROOT / 'post_v13_defect_delta/saved20283_20288_binding/packet'
OUT = HERE / 'packet'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
DECL = 'Agent104.DFASafety.Native22Refutation.'
MODULES = [PREFIX + 'SavedRup20289Literal', PREFIX + 'SavedRup20289Original']
SOURCE_COMMIT = 'e51fb6a2421681f59996c78202e5e902e05b178a'
SOURCE_MANIFEST_SHA = '78cd1004ead1249ad196b8cc60b8d85559df5c315dc76c7f09f5175645dfd443'
OLD_PLAN_SHA = 'bab59e65046c478e1f47e8d3364de2816fdb57f38be6e9d244c4873dd062d4ac'
OLD_RUNNER_SHA = 'f5efeb216146d0321d5466723de381a31c5946b1fa55fab9ff211a515203e76c'
OLD_PREFLIGHT_SHA = '523765e975275ece0e252b5bbafd45b0c72a0af88cf066412871b377446e3d12'
OLD_WORKFLOW_SHA = '08b11cd02e39cc333c9c671ae006b32a2b83a202195df21f4c8c157ed3fba504'
OLD_REVIEW_SHA = '5c1cf147f783cfee158c0fcd180af70f9568a303a656274de11439d5b1431393'
OLD_PACKAGE_SHA = 'e4c08f33212419318c1602bfe04d53202dc1dacdd84f9a9c851d764631de8d8a'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path, relative=None):
    raw = path.read_bytes()
    return {'path': str(relative if relative is not None else path.relative_to(OUT)),
            'bytes': len(raw), 'sha256': sha(raw)}


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = value if isinstance(value, bytes) else (value.encode() if isinstance(value, str)
          else (json.dumps(value, indent=2, sort_keys=True) + '\n').encode())
    with path.open('xb') as stream:
        stream.write(raw)


def retain(source, relative):
    target = OUT / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    need(source.is_file() and not source.is_symlink() and not target.exists(),
         'Exact regular source and fresh destination required: ' + str(source))
    try:
        os.link(source, target)
    except OSError as error:
        if error.errno != 18:
            raise
        with source.open('rb') as src, target.open('xb') as dst:
            shutil.copyfileobj(src, dst)
    need(source.read_bytes() == target.read_bytes(), 'Retained bytes differ')


def transform(original, edits):
    """Record offsets so existing target numbers never make inverse replacement ambiguous."""
    current, recorded = original, []
    for before, after, count in edits:
        need(before != after and current.count(before) == count and count > 0,
             'Forward edit count: ' + before[:120])
        offsets = []
        pos = 0
        while True:
            pos = current.find(before, pos)
            if pos == -1:
                break
            offsets.append(pos)
            pos += len(before)
        after_offsets = [p + i * (len(after) - len(before)) for i, p in enumerate(offsets)]
        for p in reversed(offsets):
            current = current[:p] + after + current[p + len(before):]
        recorded.append({'before': before, 'after': after, 'occurrences': count,
                         'before_offsets': offsets, 'after_offsets': after_offsets})
    inverse = current
    for row in reversed(recorded):
        for p in reversed(row['after_offsets']):
            need(inverse[p:p + len(row['after'])] == row['after'], 'Exact inverse offset differs')
            inverse = inverse[:p] + row['before'] + inverse[p + len(row['after']):]
    need(inverse == original, 'Exact inverse source recovery')
    return current, {'before_sha256': sha(original.encode()), 'after_sha256': sha(current.encode()),
                     'changes': recorded, 'inverse_recovery': 'EXACT'}


def main():
    need(__debug__, 'Optimized Python is unsupported')
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-review', type=Path, required=True)
    parser.add_argument('--source-review-sha256', required=True)
    args = parser.parse_args()
    need(not OUT.exists(), 'Preserve every existing preparation attempt')
    for name, expected in [
        ('gate_plan.json', OLD_PLAN_SHA), ('run_gate.py', OLD_RUNNER_SHA),
        ('preflight.py', OLD_PREFLIGHT_SHA), ('workflow.yml', OLD_WORKFLOW_SHA),
        ('independent_review.json', OLD_REVIEW_SHA), ('package_manifest.json', OLD_PACKAGE_SHA)]:
        need(sha((OLD / name).read_bytes()) == expected, 'Reviewed predecessor differs: ' + name)
    old_plan = json.loads((OLD / 'gate_plan.json').read_text())
    for row in old_plan['files']:
        need(pin(OLD / row['path'], row['path']) == row, 'Original payload differs: ' + row['path'])
    raw_manifest = (HERE / 'source_manifest.json').read_bytes()
    need(sha(raw_manifest) == SOURCE_MANIFEST_SHA, 'Exact 20289 source manifest required')
    manifest = json.loads(raw_manifest)
    need([r['module'] for r in manifest['modules']] == MODULES and manifest['endpoint_count'] == 6 and
         manifest['saved_action_ids'] == [20289] and manifest['learned_indices'] == [826],
         'Exact single saved action and two-source scope required')
    raw_review = args.source_review.read_bytes()
    need(len(args.source_review_sha256) == 64 and sha(raw_review) == args.source_review_sha256 and
         'PASS' in json.loads(raw_review)['status'], 'Exact independent mathematical source review required')
    need(SOURCE_COMMIT in raw_review.decode(), 'Source review must bind the immutable exact source packet')
    for row in manifest['modules']:
        need(pin(HERE / row['source'], row['source']) ==
             {'path': row['source'], 'bytes': row['bytes'], 'sha256': row['sha256']} and
             row['sha256'] in raw_review.decode(), 'Reviewed new source differs')
    need(len(old_plan['accepted_imports']) == 47 and len(old_plan['logical_imports']) == 37 and
         old_plan['accepted_successor_literal']['source_sha256'] ==
         manifest['accepted_literal_dependency']['source_sha256'] and
         old_plan['accepted_successor_literal']['object_sha256'] ==
         manifest['accepted_literal_dependency']['object_sha256'] and
         old_plan['accepted_successor_literal']['official_receipt_sha256'] ==
         manifest['accepted_literal_dependency']['official_receipt_sha256'],
         'Unchanged accepted donor and complete import boundary required')
    publication = json.loads((HERE / 'publication_manifest.json').read_text())
    source_rows = publication['files']
    for row in source_rows:
        need(pin(HERE / row['path'], row['path']) ==
             {k: row[k] for k in ['path', 'bytes', 'sha256']}, 'Frozen source publication differs')
    OUT.mkdir()
    active = {'download_bootstrap_artifacts.py', 'bootstrap_steps.sh', 'original_bootstrap_plan.json',
              'restore_donor.py', 'restore_accepted_pattern.py', 'restore_accepted_literal.py',
              'restore_accepted_successor_literal.py'}
    unchanged_active = []
    for row in old_plan['files']:
        name = row['path']
        if name.startswith(('accepted/', 'helpers/')) or name in active:
            retain(OLD / name, name)
            unchanged_active.append(row)
        else:
            retain(OLD / name, 'history/predecessor_payloads/' + name)
    for name in ['run_gate.py', 'preflight.py', 'workflow.yml', 'gate_plan.json', 'README.md',
                 'registry.json', 'package_manifest.json', 'gate_derivation.json', 'independent_review.json']:
        retain(OLD / name, 'history/predecessor.' + name + '.txt')
    for row in source_rows:
        retain(HERE / row['path'], 'source_preparation/' + row['path'])
    for name in ['publication_manifest.json', 'publication_readback.json', 'library_receipt.json']:
        retain(HERE / name, 'source_preparation/' + name)
    retain(Path(__file__), 'prepare_packet.py')
    write(OUT / 'reviews/source_independent_review.json', raw_review)
    plan = copy.deepcopy(old_plan)
    plan.update(schema='p196-saved20289-two-module-first-gate-plan-v1',
                owned_saved_action_ids=[20289], learned_indices=[826], endpoints=6,
                source_preparation_commit=SOURCE_COMMIT, source_manifest_sha256=SOURCE_MANIFEST_SHA,
                source_review_sha256=args.source_review_sha256,
                claim_comment_id=None,
                ownership='Parent-assigned exact action20289; original issue intake retained in source_preparation',
                protected_input_count=47, logical_import_count=37)
    for old_module in [PREFIX + 'SavedRup20283Literal', PREFIX + 'SavedRup20283_20288Original']:
        plan['all_source_pins'].pop(old_module)
    plan['modules'] = []
    endpoints = []
    for row in manifest['modules']:
        short = row['module'].rsplit('.', 1)[1]
        literal = short == 'SavedRup20289Literal'
        eps = ([DECL + 'SavedRup20289Literal.literal_unsat'] if literal else
               [DECL + 'SavedRup20289Original.' + e for e in
                ['formula_exact', 'local_unsat', 'hint_indices_exact', 'hint_indices_initial',
                 'compactCore_entails']])
        need(eps == row['endpoints'], 'Exact six endpoint declarations required')
        endpoints.extend(eps)
        rel = 'sources/' + str(Path(*row['module'].split('.')).with_suffix('.lean'))
        write(OUT / rel, (HERE / row['source']).read_bytes())
        plan['all_source_pins'][row['module']] = row['sha256']
        plan['modules'].append({'module': row['module'],
            'compile_group': 'saved20289_' + short.lower() + '_verification',
            'saved_ids': [20289], 'endpoints': eps, 'source': pin(OUT / rel),
            'new_RUP_check': False, 'new_application_specific_literal_proof': False,
            'new_application_specific_donor_transport': literal, 'new_unit_consequence': literal})
    need(plan['accepted_imports'] == old_plan['accepted_imports'] and
         plan['logical_imports'] == old_plan['logical_imports'] and
         len(plan['all_source_pins']) == 39 and len(endpoints) == 6,
         'No accepted dependency or logical closure change is permitted')
    write(OUT / 'README.md', '''# Original saved action20289

Two new modules / six endpoints bind exactly saved action20289/index826,
all185 ordered initial hints, the learned clause[-5773,-3844], and the separate
deletion18219. The accepted20282 literal theorem is reused directly through
the fixed two-label rename. Only the missing unit is deduced from original
clauses5301/5302/9583; no20283–20288 theorem is an import.

All47 accepted protected source/object pairs,37 logical imports and39-source
union are retained. Original runtime/compiler/checker, all four restorers,
compile helper and accepted batch-audit helper are unchanged. Only the new
two modules may compile, receive first same-object replay and six ordered
audits. Limits remain8GiB/1200s; all attempts and tmpfs failure products are
retained. Historical Part022 is protected without execution.
Status: PREPARED_UNCOMPILED. Full saved refutation UNPROVED; P196 UNRESOLVED.
''')
    plan['files'] = [pin(p) for p in sorted(OUT.rglob('*')) if p.is_file()]
    write(OUT / 'gate_plan.json', plan)
    plan_sha = sha((OUT / 'gate_plan.json').read_bytes())
    changes = {}
    old_runner = (OLD / 'run_gate.py').read_text()
    runner, changes['run_gate.py'] = transform(old_runner, [
        ('20283_20288', '20289', old_runner.count('20283_20288')),
        ('20283Literal', '20289Literal', old_runner.count('20283Literal')),
        ('research/41ada-saved20283-20288', 'research/41ada-saved20289', 1),
        (OLD_PLAN_SHA, plan_sha, 1),
        ("plan['endpoints'] == 31", "plan['endpoints'] == 6", 1),
        ("review['endpoints'] == 31", "review['endpoints'] == 6", 1),
        ('PASS_TWO_NEW_MODULES_31_ENDPOINTS_SIX_ORIGINAL_BINDINGS',
         'PASS_TWO_NEW_MODULES_SIX_ENDPOINTS_ONE_ORIGINAL_BINDING', 1),
        ('modules=2, endpoints=31, saved_local_instances=6, owned_saved_ids=list(range(20283,20289))',
         'modules=2, endpoints=6, saved_local_instances=1, owned_saved_ids=[20289]', 1)])
    write(OUT / 'run_gate.py', runner)
    runner_sha = sha(runner.encode())
    old_preflight = (OLD / 'preflight.py').read_text()
    preflight, changes['preflight.py'] = transform(old_preflight, [
        ('20283_20288', '20289', old_preflight.count('20283_20288')),
        ('20283Literal', '20289Literal', old_preflight.count('20283Literal')),
        ('research/41ada-saved20283-20288', 'research/41ada-saved20289', 1),
        (OLD_PLAN_SHA, plan_sha, 1), (OLD_RUNNER_SHA, runner_sha, 1),
        ("review['endpoints'] == 31", "review['endpoints'] == 6", 1),
        ("plan['endpoints'] == 31", "plan['endpoints'] == 6", 1),
        ("plan['owned_saved_action_ids'] == list(range(20283,20289)) and plan['learned_indices'] == list(range(820,826))",
         "plan['owned_saved_action_ids'] == [20289] and plan['learned_indices'] == [826]", 1),
        ('Six-action proof scope differs', 'Exact single-action proof scope differs', 1),
        ("'new_modules':2,'new_endpoints':31", "'new_modules':2,'new_endpoints':6", 1)])
    write(OUT / 'preflight.py', preflight)
    old_workflow = (OLD / 'workflow.yml').read_text()
    workflow, changes['workflow.yml'] = transform(old_workflow, [
        ('20283_20288', '20289', old_workflow.count('20283_20288')),
        ('20283Literal', '20289Literal', old_workflow.count('20283Literal')),
        ('20283literal', '20289literal', old_workflow.count('20283literal')),
        ('research/41ada-saved20283-20288', 'research/41ada-saved20289', 1),
        ('and31 endpoint audits', 'and six endpoint audits', 1)])
    write(OUT / 'workflow.yml', workflow)
    registry = json.loads((OLD / 'registry.json').read_text())
    registry.update(project='Native22Saved20289OriginalBinding', modules=MODULES,
                    endpoints=endpoints, owned_saved_ids=[20289], learned_indices=[826])
    write(OUT / 'registry.json', registry)
    write(OUT / 'gate_derivation.json', {
        'schema': 'p196-saved20289-exact-first-gate-adaptation-v1',
        'status': 'SOURCE_ONLY_NOT_EXECUTED',
        'predecessor_prepared_commit': 'b790e0938dc5e94fd8d4075f94dc3b4ea3208da1',
        'predecessor_operational_review_sha256': OLD_REVIEW_SHA,
        'predecessor_plan_sha256': OLD_PLAN_SHA, 'predecessor_runner_sha256': OLD_RUNNER_SHA,
        'predecessor_workflow_sha256': OLD_WORKFLOW_SHA,
        'source_preparation_commit': SOURCE_COMMIT, 'files': changes,
        'all47_prior_protected_inputs_identical': True, 'new_accepted_input_pairs': 0,
        'logical_imports': 37, 'source_union': 39, 'new_modules': 2, 'endpoints': 6,
        'compile_helper_identical': True, 'batch_replay_helper_identical': True,
        'all_four_restorers_identical': True, 'old_proof_replays': 0, 'new_proof_calls': 0})
    for row in unchanged_active:
        need(pin(OUT / row['path'], row['path']) == row, 'An inherited execution input changed')
    for p in OUT.glob('*.py'):
        ast.parse(p.read_text(), filename=str(p))
    import yaml
    document = yaml.safe_load(workflow)
    blocks = [s['run'] for j in document['jobs'].values() for s in j['steps'] if 'run' in s]
    for block in blocks:
        result = subprocess.run(['bash', '-n'], input=block, text=True, capture_output=True)
        need(result.returncode == 0, result.stderr)
    write(OUT / 'package_manifest.json', {
        'schema': 'p196-saved20289-frozen-first-gate-packet-v1',
        'status': 'PREPARED_REVIEW_PENDING', 'source_parent': plan['bootstrap_commit'],
        'files': [pin(p) for p in sorted(OUT.rglob('*')) if p.is_file()],
        'proof_calls': 0, 'old_proof_replays': 0, 'old_import_builds': 0, 'new_sdk_copies': 0})
    receipt = {'status': 'PASS_SOURCE_SYNTAX_AND_EXACT_INVERSES_ONLY',
        'plan_sha256': plan_sha, 'runner_sha256': runner_sha, 'workflow_sha256': sha(workflow.encode()),
        'modules': MODULES, 'endpoints': 6, 'protected_accepted_inputs': 47,
        'logical_imports': 37, 'source_union': 39, 'unchanged_runtime_payloads': len(unchanged_active),
        'shell_blocks': len(blocks), 'old_proof_replays': 0, 'compiler_calls': 0,
        'controls_repeated': False, 'target_execution': False}
    write(HERE / 'packet_source_preflight.json', receipt)
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
