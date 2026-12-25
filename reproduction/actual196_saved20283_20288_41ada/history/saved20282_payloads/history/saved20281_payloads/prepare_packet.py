#!/usr/bin/env python3
"""Prepare only original saved20281; reuse the exact accepted20279 donor."""
import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / 'saved20280_binding/packet'
OUT = HERE / 'packet'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
TARGET = PREFIX + 'SavedRup20281Original'
OLD_PLAN_SHA = '7420748dc59abdf4e072ca0b8802e17afe0b6e15cfcfb9d7ca0d33bc1118ce6c'
OLD_RUNNER_SHA = 'f8a7b6ed22d6859a9a8798533aed0269c8b79f7b25627ce6d4c86cba6d64e6f4'
REVIEW = HERE.parents[1] / 'post_v13_environment_delta/saved20281_source_review/independent_review.json'
REVIEW_SHA = 'aa32884630660964bfbca41df8c651dbd6ed696140a8d4b809e1d7d91edac77d'
OLD_REVIEW = HERE.parents[1] / 'inactive_tail_canonicalization/peer_saved20280_review/independent_review.json'
OLD_REVIEW_SHA = '8ffdc759feb3a48656174ad7b8ef956b55e96b67f07bdd1ab7edae7dfe302c9e'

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
    with path.open('xb') as handle:
        handle.write(raw)

def link(source, relative):
    target = OUT / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    os.link(source, target)

def transform(original, edits):
    current, recorded = original, []
    for before, after, count in edits:
        need(current.count(before) == count, 'Forward edit count: ' + before[:100])
        current = current.replace(before, after)
        recorded.append({'before': before, 'after': after, 'occurrences': count})
    inverse = current
    for row in reversed(recorded):
        need(inverse.count(row['after']) == row['occurrences'], 'Inverse edit count: ' + row['after'][:100])
        inverse = inverse.replace(row['after'], row['before'])
    need(inverse == original, 'Exact inverse source recovery')
    return current, {'before_sha256': sha(original.encode()), 'after_sha256': sha(current.encode()),
                     'changes': recorded, 'inverse_recovery': 'EXACT'}

def main():
    need(not OUT.exists(), 'Preserve existing packet')
    need(sha((OLD/'gate_plan.json').read_bytes()) == OLD_PLAN_SHA, 'Accepted prior plan')
    need(sha((OLD/'run_gate.py').read_bytes()) == OLD_RUNNER_SHA, 'Accepted prior runner')
    old_plan = json.loads((OLD/'gate_plan.json').read_text())
    for row in old_plan['files']:
        need(pin(OLD/row['path'], row['path']) == row, 'Prior exact payload: ' + row['path'])
    manifest = json.loads((HERE/'source_manifest.json').read_text())
    need([r['module'] for r in manifest['modules']] == [TARGET] and
         manifest['endpoint_count'] == 5 and manifest['action'] == 20281 and
         manifest['learned_index'] == 818, 'Exactly one new original binding')
    review_raw = REVIEW.read_bytes()
    need(sha(review_raw) == REVIEW_SHA, 'Actual independent source review')
    need('PASS' in json.loads(review_raw)['status'], 'Source review passes')
    source_row = manifest['modules'][0]
    need(pin(HERE/source_row['path'], source_row['path']) ==
         {k:source_row[k] for k in ['path','bytes','sha256']}, 'Frozen source')
    OUT.mkdir()
    own = {'README.md','ownership_intake.json','original_intake.json','source_manifest.json',
        'source_publication_readback.json','reviews/source_independent_review.json',
        'reviews/source_independent_review_script.py','current_claim.md','source_derivation.json',
        'prepare_source.py'}
    for row in old_plan['files']:
        if row['path'] not in own and not row['path'].startswith('sources/'):
            link(OLD/row['path'],row['path'])
    for name in ['run_gate.py','preflight.py','workflow.yml','gate_plan.json','README.md',
                 'registry.json','package_manifest.json','independent_review.json','gate_derivation.json']:
        source=OLD_REVIEW if name=='independent_review.json' else OLD/name
        if name=='independent_review.json':
            need(sha(source.read_bytes())==OLD_REVIEW_SHA,'Exact prior operational review')
        link(source,'history/saved20280.'+name+'.txt')
    for name in ['prepare_source.py','original_intake.json','ownership_intake.json','current_claim.md',
                 'source_manifest.json','source_derivation.json','source_publication_readback.json',
                 'ownership_snapshot.json.gz','generator_derivation.json','history/prepare_saved20280.py.txt',
                 'prepare_packet.py','history/prepare_packet_before_review_binding.py.txt']:
        link(HERE/name,name)
    link(HERE/'comment_index_repair.json','comment_index_repair.json')
    for f in sorted((HERE/'history/comment_index817').rglob('*')):
        if f.is_file():link(f,str(f.relative_to(HERE)))
    write(OUT/'reviews/source_independent_review.json',review_raw)
    source_relative='sources/'+str(Path(*TARGET.split('.')).with_suffix('.lean'))
    write(OUT/source_relative,(HERE/source_row['path']).read_bytes())
    plan=copy.deepcopy(old_plan)
    plan.update(schema='p196-saved20281-one-module-first-gate-plan-v1',
                owned_saved_action_ids=[20281],learned_index=818)
    plan['all_source_pins'].pop(PREFIX+'SavedRup20280Original')
    plan['all_source_pins'][TARGET]=source_row['sha256']
    plan['modules']=[{'module':TARGET,'compile_group':'saved20281_savedrup20281original_verification',
        'saved_ids':[20281],'endpoints':source_row['endpoints'],'source':pin(OUT/source_relative),
        'new_RUP_check':False,'new_application_specific_literal_proof':False}]
    need(plan['accepted_imports']==old_plan['accepted_imports'] and
         plan['logical_imports']==old_plan['logical_imports'] and
         plan['accepted_literal']==old_plan['accepted_literal'] and
         plan['accepted_pattern']==old_plan['accepted_pattern'],'All accepted dependencies unchanged')
    need(len(plan['accepted_imports'])==46 and len(plan['logical_imports'])==36 and
         len(plan['all_source_pins'])==37 and plan['endpoints']==5,'Exact unchanged scope')
    write(OUT/'README.md', '''# Original saved action20281

One new module / five endpoints bind original saved20281 (learned index818).
All185 original initial hints remain ordered, including closing clause18211.
The separate deletion is retained. Accepted SavedRup20279Literal.literal_unsat
supplies the exact187-clause formula through Std.Sat.CNF.unsat_relabel:
DIMACS labels3771→3792 and5020→5041 change; all other labels and signs stay exact.
No new literal proof, RUP reduction, shape census, solver or trajectory.

All46 accepted inputs,36 logical imports and donor evidence remain unchanged.
The new target makes a37-module closure. Historical Part022 stays protected.
Original compiler/checker/helpers, sysroot,8GiB/1200s limits, first-attempt guards,
source/object/log checks and interrupted-output retention remain unchanged.
Only a reviewed first child of bd813a009ba48b43310a428e26507a07291ec9c7 may run.
No main or ledger mutation. Full Native22 refutation UNPROVED; P196 UNRESOLVED.
Status: PREPARED_UNCOMPILED, first verification pending.
''')
    plan['files']=[pin(f) for f in sorted(OUT.rglob('*')) if f.is_file()]
    write(OUT/'gate_plan.json',plan)
    plan_sha=sha((OUT/'gate_plan.json').read_bytes())
    changes={}
    original=(OLD/'run_gate.py').read_text()
    runner,changes['run_gate.py']=transform(original,[
        ('20280','20281',original.count('20280')),(OLD_PLAN_SHA,plan_sha,1)])
    write(OUT/'run_gate.py',runner);runner_sha=sha(runner.encode())
    original=(OLD/'preflight.py').read_text()
    preflight,changes['preflight.py']=transform(original,[
        ('20280','20281',original.count('20280')),
        ("plan['learned_index'] == 817","plan['learned_index'] == 818",1),
        (OLD_PLAN_SHA,plan_sha,1),(OLD_RUNNER_SHA,runner_sha,1)])
    write(OUT/'preflight.py',preflight)
    original=(OLD/'workflow.yml').read_text()
    workflow,changes['workflow.yml']=transform(original,[('20280','20281',original.count('20280'))])
    write(OUT/'workflow.yml',workflow)
    reg=json.loads((OLD/'registry.json').read_text())
    reg.update(project='Native22Saved20281OriginalBinding',modules=[TARGET],
        endpoints=source_row['endpoints'],owned_saved_ids=[20281],learned_index=818)
    write(OUT/'registry.json',reg)
    write(OUT/'gate_derivation.json',{'schema':'p196-saved20281-exact-gate-adaptation-v1',
        'status':'SOURCE_ONLY_NOT_EXECUTED','predecessor_accepted_commit':'2ff47615783b0ae93445d1dd853afb15ca83f850',
        'predecessor_plan_sha256':OLD_PLAN_SHA,'predecessor_runner_sha256':OLD_RUNNER_SHA,
        'files':changes,'compile_and_replay_helpers_identical':True,
        'all46_prior_protected_inputs_identical':True,'accepted_literal_restorer_identical':True,
        'logical_imports':36,'source_union':37,'old_proof_replays':0,'new_proof_calls':0})
    need((OUT/'restore_accepted_literal.py').read_bytes()==(OLD/'restore_accepted_literal.py').read_bytes(),
         'Donor transfer is byte-identical')
    for name in ['run_gate.py','preflight.py','restore_accepted_literal.py']:
        ast.parse((OUT/name).read_text(),filename=name)
    import yaml
    doc=yaml.safe_load(workflow)
    blocks=[s['run'] for j in doc['jobs'].values() for s in j['steps'] if 'run' in s]
    for block in blocks:
        result=subprocess.run(['bash','-n'],input=block,text=True,capture_output=True)
        need(result.returncode==0,result.stderr)
    write(OUT/'package_manifest.json',{'schema':'p196-saved20281-frozen-packet-v1',
        'status':'PREPARED_REVIEW_PENDING','source_parent':plan['bootstrap_commit'],
        'files':[pin(f) for f in sorted(OUT.rglob('*')) if f.is_file()],
        'proof_calls':0,'old_proof_replays':0,'old_import_builds':0,'new_sdk_copies':0})
    write(HERE/'packet_source_preflight.json',{'status':'PASS_SOURCE_SYNTAX_AND_EXACT_INVERSES_ONLY',
        'plan_sha256':plan_sha,'runner_sha256':runner_sha,'workflow_sha256':sha(workflow.encode()),
        'modules':[TARGET],'endpoints':5,'protected_accepted_inputs':46,'logical_imports':36,
        'source_union':37,'shell_blocks':len(blocks),'old_proof_replays':0,
        'compiler_calls':0,'controls_repeated':False,'target_execution':False})
    print(json.dumps({'packet':str(OUT),'plan_sha256':plan_sha,'runner_sha256':runner_sha,
        'workflow_sha256':sha(workflow.encode()),'files':sum(f.is_file() for f in OUT.rglob('*'))}))

if __name__=='__main__':main()
