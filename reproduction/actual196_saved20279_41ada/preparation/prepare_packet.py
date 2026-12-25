#!/usr/bin/env python3
"""Prepare only the first two-module verification of original saved action20279."""
import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / 'saved20170_binding/packet'
OUT = HERE / 'packet'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
OLD_TARGET = PREFIX + 'SavedRup20170Original'
TARGETS = [PREFIX + 'SavedRup20279Literal', PREFIX + 'SavedRup20279Original']
OLD_PLAN_SHA = 'c18398f6383ef643311e922191f6ae089fbf726ae2b79cb4e3c0d154042762e5'
OLD_RUNNER_SHA = 'adf5ea47316f22acdcee60c8ea039d4fcdc2abdce8a69f8b7dbe2efda5691204'
SOURCE_REVIEW = HERE.parent.parent / 'post_v13_environment_delta/saved20279_source_review/independent_review.json'
REVIEW_SHA = 'c5a7bda99f750ce3009672187e05683fc4f17bde46129df1bcaa747d03dc2c85'
EXTRA_PROTECTED = {
    PREFIX + name for name in [
        'FiniteClauseBinding', 'Pattern19502Reuse', 'SignedRenaming',
        'SavedRup20040_20103Local37', 'SavedRupDirect19853', 'SavedRupDirect19857',
        'SavedRupDirect19863', 'SavedRupDirect19864', 'SavedRupDirect19871',
        'SavedRupDirect19873']}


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
    raw = value if isinstance(value, bytes) else (
        value.encode() if isinstance(value, str) else
        (json.dumps(value, indent=2, sort_keys=True) + '\n').encode())
    with path.open('xb') as handle:
        handle.write(raw)


def link(source, relative):
    target = OUT / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    os.link(source, target)


def transform(original, edits):
    current, recorded = original, []
    for before, after, count in edits:
        need(current.count(before) == count, 'Forward edit count differs: ' + before[:100])
        current = current.replace(before, after)
        recorded.append({'before': before, 'after': after, 'occurrences': count})
    inverse = current
    for row in reversed(recorded):
        need(inverse.count(row['after']) == row['occurrences'],
             'Inverse edit count differs: ' + row['after'][:100])
        inverse = inverse.replace(row['after'], row['before'])
    need(inverse == original, 'Inverse source bytes differ')
    return current, {'before_sha256': sha(original.encode()),
                     'after_sha256': sha(current.encode()),
                     'changes': recorded, 'inverse_recovery': 'EXACT'}


def main():
    need(not OUT.exists(), 'Preserve an existing packet')
    need(sha((OLD / 'gate_plan.json').read_bytes()) == OLD_PLAN_SHA, 'Prior plan differs')
    need(sha((OLD / 'run_gate.py').read_bytes()) == OLD_RUNNER_SHA, 'Prior runner differs')
    old_plan = json.loads((OLD / 'gate_plan.json').read_text())
    for row in old_plan['files']:
        need(pin(OLD / row['path'], row['path']) == row, 'Prior payload differs: ' + row['path'])
    manifest = json.loads((HERE / 'source_manifest.json').read_text())
    need([r['module'] for r in manifest['modules']] == TARGETS and
         manifest['endpoint_count'] == 6 and manifest['action'] == 20279 and
         manifest['learned_index'] == 816, 'Exact two-source scope required')
    review_raw = SOURCE_REVIEW.read_bytes()
    need(sha(review_raw) == REVIEW_SHA, 'Independent source review differs')
    review = json.loads(review_raw)
    need(review['status'] == 'PASS_SAVED20279_APPLICATION_SPECIFIC_SOURCE_REVIEW' and
         review['modules'] == manifest['modules'], 'Reviewed source pins differ')
    for row in manifest['modules']:
        need(pin(HERE / row['path'], row['path']) ==
             {k: row[k] for k in ['path', 'bytes', 'sha256']}, 'Frozen source differs')
    OUT.mkdir()
    skip = {'README.md', 'ownership_readback.json', 'reproduce_source.py',
            'source_derivation.json', 'selected_saved_inputs.json',
            'reviews/source_independent_review.json', 'reviews/source_independent_review_script.py',
            'sources/' + str(Path(*OLD_TARGET.split('.')).with_suffix('.lean'))}
    for row in old_plan['files']:
        if row['path'] not in skip:
            link(OLD / row['path'], row['path'])
    for name in ['run_gate.py', 'preflight.py', 'workflow.yml', 'gate_plan.json', 'README.md',
                 'registry.json', 'package_manifest.json', 'independent_review.json']:
        link(OLD / name, 'history/saved20170.' + name + '.txt')
    for name in ['generate_exact20279.py', 'original_intake.json', 'ownership_intake.json',
                 'source_manifest.json', 'source_publication_readback.json']:
        link(HERE / name, name)
    write(OUT / 'reviews/source_independent_review.json', review_raw)
    write(OUT / 'reviews/source_independent_review_script.py',
          SOURCE_REVIEW.with_name('review.py').read_bytes())
    for row in manifest['modules']:
        write(OUT / 'sources' / Path(*row['module'].split('.')).with_suffix('.lean'),
              (HERE / row['path']).read_bytes())
    write(OUT / 'README.md', '''# Original saved action20279

This packet prepares the first verification of two new modules and six endpoints.
The literal module states the exact187-clause local formula: all185 original hints
in their original order, followed by the two negated learned literals. Its explicit
Boolean argument uses the four original22-way rows, their exclusions, five links,
and the original closing clause. The second module binds that literal formula to
the unchanged saved trace at learned index816, then exposes original compactCore
entailment through the accepted initial-clause and local-consequence interfaces.
The separate original deletion is preserved as data. Only action20279 is claimed.

This is a new application-specific proof, not a new RUP checker or a new SAT query.
No shape census, trajectory, generic pattern-family claim, or original proof replay
occurs. Full Native22 refutation remains UNPROVED and P196 remains UNRESOLVED.

The unchanged restoration boundary protects45 previously accepted source/object
pairs. Of these,35 are logical imports of this proof; the other10 remain protected
to preserve the already reviewed donor/pattern restoration unchanged. The literal
module has one P196 source in its closure. The binding module and the two-target
union have37 P196 sources. These counts are checked against actual source imports
before either new proof runs. Historical Part022 is protected and never executed.

The original compile and official replay helpers, compiler/checker,8GiB/1200s
per-stage limits, explicit sysroot, first-attempt guards, complete closure checks,
and interrupted-output retention remain unchanged. Only the two new targets are
compiled, replayed, and audited. The only dispatch is a reviewed single child of
the unchanged bootstrap. No main update, ledger mutation, or old import build.

Status: PREPARED_UNCOMPILED; independent operational review and first gate pending.
''')
    plan = copy.deepcopy(old_plan)
    plan.update(schema='p196-saved20279-two-module-first-gate-plan-v1',
                owned_saved_action_ids=[20279], learned_index=816, endpoints=6,
                application_specific_literal_proof=True,
                logical_import_count=35, protected_input_count=45,
                additional_protected_modules=sorted(EXTRA_PROTECTED))
    logical = {m: r for m, r in old_plan['accepted_imports'].items() if m not in EXTRA_PROTECTED}
    need(len(logical) == 35 and len(EXTRA_PROTECTED) == 10 and
         EXTRA_PROTECTED <= set(old_plan['accepted_imports']), 'Logical import partition differs')
    plan['logical_imports'] = sorted(logical)
    plan['all_source_pins'] = {m: r['source'] for m, r in logical.items()}
    plan['modules'] = []
    for row in manifest['modules']:
        relative = 'sources/' + str(Path(*row['module'].split('.')).with_suffix('.lean'))
        plan['modules'].append({
            'module': row['module'],
            'compile_group': 'saved20279_' + row['module'].removeprefix(PREFIX).lower() + '_verification',
            'saved_ids': [20279], 'endpoints': row['endpoints'],
            'source': pin(OUT / relative), 'new_RUP_check': False,
            'new_application_specific_literal_proof': row['module'] == TARGETS[0]})
        plan['all_source_pins'][row['module']] = row['sha256']
    need(len(plan['all_source_pins']) == 37 and
         plan['accepted_imports'] == old_plan['accepted_imports'] and
         plan['accepted_pattern'] == old_plan['accepted_pattern'], 'Protected accepted inputs changed')
    plan['files'] = [pin(f) for f in sorted(OUT.rglob('*')) if f.is_file()]
    write(OUT / 'gate_plan.json', plan)
    plan_sha = sha((OUT / 'gate_plan.json').read_bytes())
    gate_rows = {}
    old_runner = (OLD / 'run_gate.py').read_text()
    runner, gate_rows['run_gate.py'] = transform(old_runner, [
        ('20170', '20279', old_runner.count('20170')),
        ('First verification of one original saved20279 consequence using an accepted donor.',
         'First verification of the original saved20279 literal proof and trace binding.', 1),
        ("MODULES = [MODULE_PREFIX + 'SavedRup20279Original']",
         "MODULES = [MODULE_PREFIX + 'SavedRup20279Literal', MODULE_PREFIX + 'SavedRup20279Original']", 1),
        ('found, pending = {}, [MODULES[-1]]', 'found, pending = {}, list(MODULES)', 1),
        ('Exact forty-six-source closure differs', 'Exact thirty-seven-source union differs', 1),
        ("plan['endpoints'] == 5", "plan['endpoints'] == 6", 1),
        ("len(plan['all_source_pins']) == 46", "len(plan['all_source_pins']) == 37", 1),
        ('One-module proof scope differs', 'Two-module proof scope differs', 1),
        ('PASS_SAVED20279_ONE_MODULE_HOSTED_PACKET', 'PASS_SAVED20279_TWO_MODULE_HOSTED_PACKET', 1),
        ("review['endpoints'] == 5", "review['endpoints'] == 6", 1),
        ("record['new_RUP_checks'] = 0", "record['new_RUP_checks'] = 0\n"
         "        record['new_application_specific_literal_proofs'] = 1\n"
         "        record['logical_imports'] = 35\n"
         "        record['protected_accepted_inputs'] = 45", 1),
        ('PASS_ONE_NEW_MODULE_FIVE_ENDPOINTS_ONE_ORIGINAL_BINDING',
         'PASS_TWO_NEW_MODULES_SIX_ENDPOINTS_ONE_ORIGINAL_BINDING', 1),
        ('modules=1, endpoints=5, saved_local_instances=1',
         'modules=2, endpoints=6, saved_local_instances=1', 1),
        (OLD_PLAN_SHA, plan_sha, 1)])
    write(OUT / 'run_gate.py', runner)
    runner_sha = sha(runner.encode())
    old_preflight = (OLD / 'preflight.py').read_text()
    preflight, gate_rows['preflight.py'] = transform(old_preflight, [
        ('20170', '20279', old_preflight.count('20170')),
        ('before the one saved20279 first verification', 'before the two-module saved20279 first verification', 1),
        ("MODULES = ['P196.FoldedDFAMonitor.Native22Refutation.SavedRup20279Original']",
         'MODULES = ' + repr(TARGETS), 1),
        ('PASS_SAVED20279_ONE_MODULE_HOSTED_PACKET', 'PASS_SAVED20279_TWO_MODULE_HOSTED_PACKET', 1),
        ("review['endpoints'] == 5", "review['endpoints'] == 6", 1),
        ("plan['learned_index'] == 707", "plan['learned_index'] == 816", 1),
        ("plan['endpoints'] == 5", "plan['endpoints'] == 6", 1),
        ("len(plan['all_source_pins']) == 46", "len(plan['all_source_pins']) == 37", 1),
        ("'new_modules':1,'new_endpoints':5,'accepted_imports':45",
         "'new_modules':2,'new_endpoints':6,'protected_accepted_inputs':45,'logical_imports':35", 1),
        (OLD_PLAN_SHA, plan_sha, 1), (OLD_RUNNER_SHA, runner_sha, 1)])
    write(OUT / 'preflight.py', preflight)
    old_workflow = (OLD / 'workflow.yml').read_text()
    workflow_edits = [
        ('20170', '20279', old_workflow.count('20170')),
        ('name: Original saved20279 donor transport', 'name: Original saved20279 literal proof and binding', 1),
        ('First compile, identical-object official replay, and five endpoint audits',
         'First two compiles, identical-object official replays, and six endpoint audits', 1)]
    prefix = '/workspace/scratch/41adaf5a294f/post_v13_defect_delta/'
    old_paths = [prefix + 'saved20279_savedrup20279original_verification',
                 prefix + 'transport_kernel_verification/SavedRup20279Original',
                 prefix + 'local_lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20279Original.lean',
                 prefix + 'local_lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20279Original.olean',
                 '/dev/shm/p196_41ada_rup_new_module_attempts/saved20279_savedrup20279original_verification']
    for path in old_paths:
        literal = path.replace('savedrup20279original', 'savedrup20279literal').replace('SavedRup20279Original', 'SavedRup20279Literal')
        workflow_edits.append(('            ' + path + '\n',
                               '            ' + literal + '\n            ' + path + '\n', 1))
    workflow, gate_rows['workflow.yml'] = transform(old_workflow, workflow_edits)
    write(OUT / 'workflow.yml', workflow)
    write(OUT / 'registry.json', {
        'project': 'Native22Saved20279LiteralAndOriginalBinding',
        'status': 'PREPARED_UNCOMPILED', 'modules': TARGETS,
        'endpoints': [e for r in manifest['modules'] for e in r['endpoints']],
        'owned_saved_ids': [20279], 'learned_index': 816,
        'accepted_interfaces': ['SavedLocalBindings.localFormula',
                                'SavedTraceAssembly.savedClause_initial_entailed',
                                'RupComposition.entails_of_local_unsat'],
        'full_saved_refutation': 'UNPROVED', 'p196_status': 'UNRESOLVED'})
    write(OUT / 'gate_derivation.json', {
        'schema': 'p196-saved20279-exact-gate-adaptation-v1',
        'status': 'SOURCE_ONLY_NOT_EXECUTED',
        'predecessor_accepted_commit': 'fb06eaf4d8cb0405c0ec3ba42ad2b90ef1afc739',
        'predecessor_plan_sha256': OLD_PLAN_SHA, 'predecessor_runner_sha256': OLD_RUNNER_SHA,
        'files': gate_rows, 'compile_and_replay_helpers_identical': True,
        'all45_protected_accepted_inputs_identical': True,
        'logical_imports': 35, 'extra_protected_modules': sorted(EXTRA_PROTECTED),
        'source_union': 37, 'old_proof_replays': 0, 'new_proof_calls': 0})
    for name in ['run_gate.py', 'preflight.py']:
        ast.parse((OUT / name).read_text(), filename=name)
    import yaml
    doc = yaml.safe_load(workflow)
    blocks = [s['run'] for j in doc['jobs'].values() for s in j['steps'] if 'run' in s]
    for block in blocks:
        result = subprocess.run(['bash', '-n'], input=block, text=True, capture_output=True)
        need(result.returncode == 0, result.stderr)
    write(OUT / 'package_manifest.json', {
        'schema': 'p196-saved20279-frozen-packet-v1', 'status': 'PREPARED_REVIEW_PENDING',
        'source_parent': plan['bootstrap_commit'],
        'files': [pin(f) for f in sorted(OUT.rglob('*')) if f.is_file()],
        'proof_calls': 0, 'old_proof_replays': 0, 'old_import_builds': 0, 'new_sdk_copies': 0})
    write(HERE / 'packet_source_preflight.json', {
        'status': 'PASS_SOURCE_SYNTAX_AND_EXACT_INVERSES_ONLY',
        'plan_sha256': plan_sha, 'runner_sha256': runner_sha,
        'workflow_sha256': sha(workflow.encode()), 'modules': TARGETS, 'endpoints': 6,
        'protected_accepted_inputs': 45, 'logical_imports': 35, 'source_union': 37,
        'shell_blocks': len(blocks), 'old_proof_replays': 0, 'compiler_calls': 0,
        'controls_repeated': False, 'target_execution': False})
    print(json.dumps({'packet': str(OUT), 'plan_sha256': plan_sha,
                      'runner_sha256': runner_sha, 'workflow_sha256': sha(workflow.encode()),
                      'files': sum(f.is_file() for f in OUT.rglob('*'))}))


if __name__ == '__main__':
    main()
