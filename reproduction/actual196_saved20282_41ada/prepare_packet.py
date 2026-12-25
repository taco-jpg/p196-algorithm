#!/usr/bin/env python3
"""Prepare two new saved20282 modules; preserve the exact accepted donor inputs."""
import argparse
import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
OLD = HERE.parent/'saved20281_binding/packet'
OUT = HERE/'packet'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
MODULES = [PREFIX+'SavedRup20282Literal', PREFIX+'SavedRup20282Original']
OLD_PLAN_SHA = '800df4d7abf27cc6cb3cf21ad220c676f3ccb7a50c98b6acc2d682c41e62fa10'
OLD_RUNNER_SHA = '9ec7c7330396cd1ff1e11cd8e405e8dc31608f752bb4dce0b64942fe537b3f17'
OLD_REVIEW_SHA = '9e76adfea4d262b4cfd6541708a1c3493a50a81a693fe400406d0f6ea9e3aea6'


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
          else (json.dumps(value, indent=2, sort_keys=True)+'\n').encode())
    with path.open('xb') as stream:
        stream.write(raw)


def link(source, relative):
    target = OUT/relative
    target.parent.mkdir(parents=True, exist_ok=True)
    os.link(source, target)


def transform(original, edits):
    current, recorded = original, []
    for before, after, count in edits:
        need(current.count(before) == count, 'Forward edit count: '+before[:100])
        current = current.replace(before, after)
        recorded.append({'before': before, 'after': after, 'occurrences': count})
    inverse = current
    for row in reversed(recorded):
        need(inverse.count(row['after']) == row['occurrences'], 'Inverse edit count: '+row['after'][:100])
        inverse = inverse.replace(row['after'], row['before'])
    need(inverse == original, 'Exact inverse source recovery')
    return current, {'before_sha256': sha(original.encode()), 'after_sha256': sha(current.encode()),
                     'changes': recorded, 'inverse_recovery': 'EXACT'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-review', type=Path, required=True)
    parser.add_argument('--source-review-sha256', required=True)
    args = parser.parse_args()
    need(not OUT.exists(), 'Preserve an existing packet')
    need(sha((OLD/'gate_plan.json').read_bytes()) == OLD_PLAN_SHA, 'Exact accepted predecessor plan')
    need(sha((OLD/'run_gate.py').read_bytes()) == OLD_RUNNER_SHA, 'Exact accepted predecessor runner')
    need(sha((OLD/'independent_review.json').read_bytes()) == OLD_REVIEW_SHA,
         'Exact prior independent operational review')
    old_plan = json.loads((OLD/'gate_plan.json').read_text())
    for row in old_plan['files']:
        need(pin(OLD/row['path'], row['path']) == row, 'Prior payload identity: '+row['path'])
    manifest = json.loads((HERE/'source_manifest.json').read_text())
    need([row['module'] for row in manifest['modules']] == MODULES and
         manifest['endpoint_count'] == 6 and manifest['action'] == 20282 and
         manifest['learned_index'] == 819 and manifest['accepted_literal_reused'] is True,
         'Exact two-module original action scope')
    review = args.source_review.read_bytes()
    need(len(args.source_review_sha256) == 64 and sha(review) == args.source_review_sha256 and
         'PASS' in json.loads(review)['status'], 'Exact independent mathematical review')
    for row in manifest['modules']:
        need(pin(HERE/row['path'], row['path']) == {k: row[k] for k in ['path','bytes','sha256']} and
             row['sha256'] in review.decode(), 'Reviewed frozen source')
    OUT.mkdir()
    runtime_names = {'download_bootstrap_artifacts.py', 'bootstrap_steps.sh',
                     'original_bootstrap_plan.json', 'restore_donor.py',
                     'restore_accepted_pattern.py', 'restore_accepted_literal.py'}
    for row in old_plan['files']:
        name = row['path']
        if name.startswith(('accepted/', 'helpers/')) or name in runtime_names:
            link(OLD/name, name)
        else:
            link(OLD/name, 'history/saved20281_payloads/'+name)
    for name in ['run_gate.py','preflight.py','workflow.yml','gate_plan.json','README.md',
                 'registry.json','package_manifest.json','independent_review.json','gate_derivation.json']:
        link(OLD/name, 'history/saved20281.'+name+'.txt')
    for name in ['generate_exact20282.py','original_intake.json','ownership_intake.json',
                 'source_manifest.json','donor_correspondence.json','source_publication_readback.json',
                 'README.source.md','prepare_packet.py']:
        link(HERE/name, name)
    write(OUT/'reviews/source_independent_review.json', review)
    plan = copy.deepcopy(old_plan)
    plan.update(schema='p196-saved20282-two-module-first-gate-plan-v1',
                owned_saved_action_ids=[20282], learned_index=819, endpoints=6,
                application_specific_literal_proof=False, application_specific_donor_transport=True)
    plan['all_source_pins'].pop(PREFIX+'SavedRup20281Original')
    plan['modules'] = []
    for row in manifest['modules']:
        source_relative = 'sources/'+str(Path(*row['module'].split('.')).with_suffix('.lean'))
        write(OUT/source_relative, (HERE/row['path']).read_bytes())
        plan['all_source_pins'][row['module']] = row['sha256']
        plan['modules'].append({'module': row['module'],
            'compile_group': 'saved20282_'+row['module'].rsplit('.',1)[1].lower()+'_verification',
            'saved_ids': [20282], 'endpoints': row['endpoints'], 'source': pin(OUT/source_relative),
            'new_RUP_check': False, 'new_application_specific_literal_proof': False,
            'new_application_specific_donor_transport': row['module'].endswith('Literal')})
    need(plan['accepted_imports'] == old_plan['accepted_imports'] and
         plan['logical_imports'] == old_plan['logical_imports'] and
         plan['accepted_literal'] == old_plan['accepted_literal'] and
         plan['accepted_pattern'] == old_plan['accepted_pattern'], 'Exact prior accepted inputs')
    need(len(plan['accepted_imports']) == 46 and len(plan['logical_imports']) == 36 and
         len(plan['all_source_pins']) == 38, 'Exact two-module source union')
    write(OUT/'README.md', '''# Original saved action 20282

Two new modules / six endpoints preserve learned index819,183 ordered initial
hints, the three-literal conclusion and separate saved deletion. The exact
186-clause local formula uses accepted20279Literal through one fixed variable
map plus one explicit tautology. No new literal/RUP refutation or shape census.

All46 accepted inputs and36 logical imports remain unchanged; the union is38.
Historical Part022 stays protected. Original compiler/checker/helpers, sysroot,
8GiB/1200s limits, first-attempt guards and failure retention remain unchanged.
Only the reviewed first child of bd813a009ba48b43310a428e26507a07291ec9c7 may run.
No main or ledger mutation. Native22 refutation UNPROVED; P196 UNRESOLVED.
Status: PREPARED_UNCOMPILED, first verification pending.
''')
    plan['files'] = [pin(p) for p in sorted(OUT.rglob('*')) if p.is_file()]
    write(OUT/'gate_plan.json', plan)
    plan_sha = sha((OUT/'gate_plan.json').read_bytes())
    changes = {}
    original = (OLD/'run_gate.py').read_text()
    runner, changes['run_gate.py'] = transform(original, [
        ('20281','20282',original.count('20281')), (OLD_PLAN_SHA,plan_sha,1),
        ("MODULES = [MODULE_PREFIX + 'SavedRup20282Original']",
         "MODULES = [MODULE_PREFIX + 'SavedRup20282Literal', MODULE_PREFIX + 'SavedRup20282Original']",1),
        ("plan['endpoints'] == 5", "plan['endpoints'] == 6",1),
        ("review['endpoints'] == 5", "review['endpoints'] == 6",1),
        ("len(plan['all_source_pins']) == 37", "len(plan['all_source_pins']) == 38",1),
        ('thirty-seven-source','thirty-eight-source',1), ('One-module proof scope','Two-module proof scope',1),
        ('PASS_SAVED20282_ONE_MODULE_HOSTED_PACKET','PASS_SAVED20282_TWO_MODULE_HOSTED_PACKET',1),
        ("record['accepted_literal_reused'] = True",
         "record['accepted_literal_reused'] = True\n        record['new_application_specific_donor_transports'] = 1",1),
        ('PASS_ONE_NEW_MODULE_FIVE_ENDPOINTS_ONE_ORIGINAL_BINDING',
         'PASS_TWO_NEW_MODULES_SIX_ENDPOINTS_ONE_ORIGINAL_BINDING',1),
        ('modules=1, endpoints=5, saved_local_instances=1','modules=2, endpoints=6, saved_local_instances=1',1),
    ])
    write(OUT/'run_gate.py', runner)
    runner_sha = sha(runner.encode())
    original = (OLD/'preflight.py').read_text()
    preflight, changes['preflight.py'] = transform(original, [
        ('20281','20282',original.count('20281')),
        (OLD_PLAN_SHA,plan_sha,1), (OLD_RUNNER_SHA,runner_sha,1),
        ('one-module','two-module',1),
        ("MODULES = ['P196.FoldedDFAMonitor.Native22Refutation.SavedRup20282Original']",
         "MODULES = ['P196.FoldedDFAMonitor.Native22Refutation.SavedRup20282Literal', 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20282Original']",1),
        ('PASS_SAVED20282_ONE_MODULE_HOSTED_PACKET','PASS_SAVED20282_TWO_MODULE_HOSTED_PACKET',1),
        ("plan['learned_index'] == 818","plan['learned_index'] == 819",1),
        ("review['endpoints'] == 5","review['endpoints'] == 6",1),
        ("plan['endpoints'] == 5","plan['endpoints'] == 6",1),
        ("len(plan['all_source_pins']) == 37","len(plan['all_source_pins']) == 38",1),
        ("'new_modules':1,'new_endpoints':5","'new_modules':2,'new_endpoints':6",1),
    ])
    write(OUT/'preflight.py', preflight)
    original = (OLD/'workflow.yml').read_text()
    workflow_edits = [
        ('20281','20282',original.count('20281')),
        ('and five endpoint audits','and six endpoint audits',1),
    ]
    for preserved in [
        '/workspace/scratch/41adaf5a294f/post_v13_defect_delta/saved20282_savedrup20282original_verification',
        '/workspace/scratch/41adaf5a294f/post_v13_defect_delta/transport_kernel_verification/SavedRup20282Original',
        '/workspace/scratch/41adaf5a294f/post_v13_defect_delta/local_lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20282Original.lean',
        '/workspace/scratch/41adaf5a294f/post_v13_defect_delta/local_lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20282Original.olean',
        '/dev/shm/p196_41ada_rup_new_module_attempts/saved20282_savedrup20282original_verification',
    ]:
        literal = preserved.replace('savedrup20282original', 'savedrup20282literal').replace(
            'SavedRup20282Original', 'SavedRup20282Literal')
        before = '            '+preserved
        workflow_edits.append((before, '            '+literal+'\n'+before, 1))
    workflow, changes['workflow.yml'] = transform(original, workflow_edits)
    write(OUT/'workflow.yml', workflow)
    registry = json.loads((OLD/'registry.json').read_text())
    registry.update(project='Native22Saved20282OriginalBinding', modules=MODULES,
                    endpoints=[e for row in manifest['modules'] for e in row['endpoints']],
                    owned_saved_ids=[20282], learned_index=819)
    write(OUT/'registry.json', registry)
    write(OUT/'gate_derivation.json', {'schema':'p196-saved20282-exact-gate-adaptation-v1',
        'status':'SOURCE_ONLY_NOT_EXECUTED',
        'predecessor_accepted_commit':'19825fe025897c1846a8605dab6e0687210fcbe7',
        'predecessor_plan_sha256':OLD_PLAN_SHA, 'predecessor_runner_sha256':OLD_RUNNER_SHA,
        'files':changes, 'compile_and_replay_helpers_identical':True,
        'all46_prior_protected_inputs_identical':True, 'accepted_literal_restorer_identical':True,
        'logical_imports':36, 'source_union':38, 'old_proof_replays':0, 'new_proof_calls':0})
    for name in ['restore_donor.py','restore_accepted_pattern.py','restore_accepted_literal.py']:
        need((OUT/name).read_bytes() == (OLD/name).read_bytes(), 'Exact accepted restoration source')
    for name in ['run_gate.py','preflight.py','restore_accepted_literal.py']:
        ast.parse((OUT/name).read_text(), filename=name)
    import yaml
    document = yaml.safe_load(workflow)
    blocks = [s['run'] for j in document['jobs'].values() for s in j['steps'] if 'run' in s]
    for block in blocks:
        result = subprocess.run(['bash','-n'],input=block,text=True,capture_output=True)
        need(result.returncode == 0, result.stderr)
    write(OUT/'package_manifest.json', {'schema':'p196-saved20282-frozen-packet-v1',
        'status':'PREPARED_REVIEW_PENDING', 'source_parent':plan['bootstrap_commit'],
        'files':[pin(p) for p in sorted(OUT.rglob('*')) if p.is_file()],
        'proof_calls':0,'old_proof_replays':0,'old_import_builds':0,'new_sdk_copies':0})
    write(HERE/'packet_source_preflight.json', {'status':'PASS_SOURCE_SYNTAX_AND_EXACT_INVERSES_ONLY',
        'plan_sha256':plan_sha,'runner_sha256':runner_sha,'workflow_sha256':sha(workflow.encode()),
        'modules':MODULES,'endpoints':6,'protected_accepted_inputs':46,'logical_imports':36,
        'source_union':38,'shell_blocks':len(blocks),'old_proof_replays':0,
        'compiler_calls':0,'controls_repeated':False,'target_execution':False})
    print(json.dumps({'packet':str(OUT),'plan_sha256':plan_sha,'runner_sha256':runner_sha,
        'workflow_sha256':sha(workflow.encode()),'files':sum(p.is_file() for p in OUT.rglob('*'))}))


if __name__ == '__main__':
    main()
