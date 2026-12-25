#!/usr/bin/env python3
"""Prepare six exact saved bindings with one new unit consequence; no proof calls."""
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
OLD = HERE.parent / 'saved20282_binding/packet'
ACCEPTED = HERE.parent / 'saved20282_binding/result_artifact/publication'
OUT = HERE / 'packet'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
DECL = 'Agent104.DFASafety.Native22Refutation.'
MODULES = [PREFIX+'SavedRup20283Literal', PREFIX+'SavedRup20283_20288Original']
IDS = list(range(20283, 20289))
OLD_PLAN_SHA = '14b6e4554a2af7648219ef105c12eab67daaaa20204b506ab880a83403767fd3'
OLD_RUNNER_SHA = '2a77b3c3989139de4526a06c905db5e90cdabc2db331440a05e3f367128b74b2'
OLD_REVIEW_SHA = '6a53ea6938fa10444f26344a3eebcead81f64aabd1a02418ff5325df3dfc617c'
BATCH_HELPER_SHA = 'f7dd4b094c94228af692ee2e7d3ff9663062b7be241d40b321858da8319079b1'
DONOR_SOURCE = '33b6cc2e02d711734f496897712877430096e58838f920405f06ec53e9b4482a'
DONOR_OBJECT = '82d86ab9bba55e44a92ae58b27b267d2263e76269ba3bcb95805713b0e6cdc4d'
DONOR_COMPILE = 'd69fde67fd41429859a517310ddb13bfd43a058da238ada310a2d3400c8d31e4'
DONOR_OFFICIAL = '69dd66ea9d77dd4c1c5d2242c734e090908799ab2b8e37119412a5c3c0845e9e'
DONOR_PRIMARY = '157bf216f9e6afb3f8e07f627d0bb6bd438323f69a2468ff191ab41f59ba371c'
DONOR_READBACK = 'db06346d637a35a54cc120ff80b8049d6ca3fd22311f4464f8e0ca2d6e69cf37'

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

def retain(source, relative):
    target = OUT/relative
    target.parent.mkdir(parents=True, exist_ok=True)
    need(not target.exists(), 'Existing destination: '+str(target))
    try:
        os.link(source, target)
    except OSError as error:
        if error.errno != 18:
            raise
        with source.open('rb') as src, target.open('xb') as dst:
            shutil.copyfileobj(src, dst)
    need(source.read_bytes() == target.read_bytes(), 'Retained bytes differ')

def transform(original, edits):
    current, recorded = original, []
    for before, after, count in edits:
        need(current.count(before) == count, 'Forward edit count: '+before[:120])
        current = current.replace(before, after)
        recorded.append({'before': before, 'after': after, 'occurrences': count})
    inverse = current
    for row in reversed(recorded):
        need(inverse.count(row['after']) == row['occurrences'], 'Inverse edit count: '+row['after'][:120])
        inverse = inverse.replace(row['after'], row['before'])
    need(inverse == original, 'Exact inverse source recovery')
    return current, {'before_sha256':sha(original.encode()), 'after_sha256':sha(current.encode()),
                     'changes':recorded, 'inverse_recovery':'EXACT'}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-review', type=Path, required=True)
    parser.add_argument('--source-review-sha256', required=True)
    args = parser.parse_args()
    need(not OUT.exists(), 'Preserve existing packet')
    need(sha((OLD/'gate_plan.json').read_bytes()) == OLD_PLAN_SHA, 'Exact predecessor plan')
    need(sha((OLD/'run_gate.py').read_bytes()) == OLD_RUNNER_SHA, 'Exact predecessor controller')
    need(sha((HERE/'history/accepted_saved20282_packet_review.json').read_bytes()) == OLD_REVIEW_SHA,
         'Exact accepted predecessor operational review')
    batch_helper = (HERE/'history/accepted_batch_replay_helper.py.txt').read_bytes()
    need(sha(batch_helper) == BATCH_HELPER_SHA, 'Exact already accepted batch-audit helper')
    old_plan = json.loads((OLD/'gate_plan.json').read_text())
    for row in old_plan['files']:
        need(pin(OLD/row['path'],row['path']) == row, 'Prior payload identity: '+row['path'])
    manifest = json.loads((HERE/'source_manifest.json').read_text())
    need([r['module'] for r in manifest['modules']] == MODULES and manifest['endpoint_count'] == 31 and
         manifest['actions'] == IDS and manifest['learned_indices'] == list(range(820,826)), 'Exact six-action scope')
    review = args.source_review.read_bytes()
    need(len(args.source_review_sha256) == 64 and sha(review) == args.source_review_sha256 and
         'PASS' in json.loads(review)['status'], 'Exact independent source review')
    for row in manifest['modules']:
        need(pin(HERE/row['path'],row['path']) == {k:row[k] for k in ['path','bytes','sha256']} and
             row['sha256'] in review.decode(), 'Reviewed frozen Lean source')
    primary_raw = (ACCEPTED/'primary_receipt.json').read_bytes()
    readback_raw = (ACCEPTED/'readback.json').read_bytes()
    official_raw = (ACCEPTED/'SavedRup20282Literal/official/receipt.json').read_bytes()
    compiled_raw = (ACCEPTED/'SavedRup20282Literal/compile/receipt.json').read_bytes()
    need([sha(x) for x in [primary_raw,readback_raw,official_raw,compiled_raw]] ==
         [DONOR_PRIMARY,DONOR_READBACK,DONOR_OFFICIAL,DONOR_COMPILE], 'Exact accepted donor receipts')
    official = json.loads(official_raw)
    need(official['status'] == 'PASS' and official['before'] == official['after'] and
         len(official['before']) == 2, 'Actual accepted two-module donor closure')
    need(sha((ACCEPTED/'SavedRup20282Literal/module.olean').read_bytes()) == DONOR_OBJECT and
         sha((ACCEPTED/'SavedRup20282Literal/source.lean').read_bytes()) == DONOR_SOURCE,
         'Actual accepted donor source/object')
    OUT.mkdir()
    runtime_names = {'download_bootstrap_artifacts.py','bootstrap_steps.sh','original_bootstrap_plan.json',
                     'restore_donor.py','restore_accepted_pattern.py','restore_accepted_literal.py'}
    for row in old_plan['files']:
        name=row['path']
        if name.startswith(('accepted/','helpers/')) or name in runtime_names:
            retain(OLD/name,name)
        else:
            retain(OLD/name,'history/saved20282_payloads/'+name)
    for name in ['run_gate.py','preflight.py','workflow.yml','gate_plan.json','README.md',
                 'registry.json','package_manifest.json','gate_derivation.json']:
        retain(OLD/name,'history/saved20282.'+name+'.txt')
    retain(HERE/'history/accepted_saved20282_packet_review.json','history/saved20282.independent_review.json.txt')
    for name in ['generate_sources.py','original_intake.json','ownership_intake.json','source_manifest.json',
                 'application_binding.json','source_derivation.json','source_remote_readback.json',
                 'generation_receipt.json','generation_invocation.json','generation.stdout.txt',
                 'generation.stderr.txt','prepare_packet.py']:
        retain(HERE/name,name)
    for path in sorted((HERE/'original_sources').glob('*.lean')):
        retain(path,'original_sources/'+path.name)
    for name in ['SavedRup20281Original.lean.txt','SavedRup20282Literal.lean.txt',
                 'accepted_batch_replay_helper.py.txt','accepted_batch_runner.py.txt']:
        retain(HERE/'history'/name,'history/'+name)
    write(OUT/'reviews/source_independent_review.json',review)
    write(OUT/'helpers/run_saved_batch_first_replay.py',batch_helper)
    donor_root=OUT/'accepted/saved20282_literal'
    for p in sorted((ACCEPTED/'SavedRup20282Literal').rglob('*')):
        if p.is_file():
            retain(p,str(donor_root.relative_to(OUT)/p.relative_to(ACCEPTED/'SavedRup20282Literal')))
    write(donor_root/'primary_receipt.json',primary_raw)
    write(donor_root/'readback.json',readback_raw)
    plan=copy.deepcopy(old_plan)
    plan.update(schema='p196-saved20283_20288-two-module-first-gate-plan-v1',
                owned_saved_action_ids=IDS,learned_indices=list(range(820,826)),endpoints=31,
                application_specific_literal_proof=False,application_specific_donor_transport=True,
                new_application_specific_unit_consequences=1,protected_input_count=47,logical_import_count=37)
    plan.pop('learned_index')
    plan['all_source_pins'].pop(PREFIX+'SavedRup20282Original')
    plan['accepted_imports'][PREFIX+'SavedRup20282Literal'] = official['before'][PREFIX+'SavedRup20282Literal']
    plan['logical_imports'].append(PREFIX+'SavedRup20282Literal')
    plan['logical_imports'].sort()
    plan['original_replay_helper_sha256']=old_plan['replay_helper_sha256']
    plan['replay_helper_sha256']=BATCH_HELPER_SHA
    plan['accepted_successor_literal']={
        'module':PREFIX+'SavedRup20282Literal','source_sha256':DONOR_SOURCE,'object_sha256':DONOR_OBJECT,
        'official_receipt_sha256':DONOR_OFFICIAL,'original_run_id':51711968200,'original_artifact_id':17820046109,
        'accepted_closure':official['before'],
        'files':[pin(p,p.relative_to(donor_root)) for p in sorted(donor_root.rglob('*')) if p.is_file()]}
    for m,pins in old_plan['accepted_imports'].items():
        need(plan['accepted_imports'][m] == pins, 'Prior accepted input changed')
    plan['modules']=[]
    exports=['formula_exact','local_unsat','hint_indices_exact','hint_indices_initial','compactCore_entails']
    all_eps=[]
    for row in manifest['modules']:
        short=row['module'].rsplit('.',1)[1]
        literal=short=='SavedRup20283Literal'
        eps=[DECL+'SavedRup20283Literal.literal_unsat'] if literal else [DECL+f'SavedRup{i}Original.'+e for i in IDS for e in exports]
        all_eps.extend(eps)
        rel='sources/'+str(Path(*row['module'].split('.')).with_suffix('.lean'))
        write(OUT/rel,(HERE/row['path']).read_bytes())
        plan['all_source_pins'][row['module']]=row['sha256']
        plan['modules'].append({'module':row['module'],'compile_group':'saved20283_20288_'+short.lower()+'_verification',
            'saved_ids':[20283] if literal else IDS,'endpoints':eps,'source':pin(OUT/rel),
            'new_RUP_check':False,'new_application_specific_literal_proof':False,
            'new_application_specific_donor_transport':literal,'new_unit_consequence':literal})
    need(all_eps==manifest['endpoints'],'Exact ordered endpoint plan')
    need(len(plan['accepted_imports'])==47 and len(plan['logical_imports'])==37 and
         len(plan['all_source_pins'])==39,'Exact protected/import/union counts')
    changes={}
    old_restorer=(OLD/'restore_accepted_literal.py').read_text()
    replacements=[
        ('20279','20282',old_restorer.count('20279')),
        ('600749ab0c285e19bffe7a3d1528c881d2199301f9734102a9ca77088ea0ffd6',DONOR_SOURCE,1),
        ('4209711952d24cf7df37283d2e10ac39ea2f6e234f785bdf3aaa6080ad1241e4',DONOR_OBJECT,1),
        ('09640824614533da7a6e81fdb43fc81c39002baa191791e725cef127b87ce8fe',DONOR_COMPILE,1),
        ('19de3918b9ab8ae3c1ed48030c0c4ce5d99b583f34cc18bfd9c08312a34c94ae',DONOR_OFFICIAL,1),
        ('a5e49f6cbc538b78c5ce1030e802ca17dd512f546ac9be1a1321cf618493c253',DONOR_PRIMARY,1),
        ('7901347863dd1d4d02dc150ccb15d1bf71e977ce6bf7d7c55c749999b7a2c948',DONOR_READBACK,1),
        ("plan['accepted_literal']","plan['accepted_successor_literal']",1),
        ('51698913118','51711968200',old_restorer.count('51698913118')),
        ('17814016772','17820046109',old_restorer.count('17814016772')),
        ('1902328','972568',old_restorer.count('1902328')),
        ("len(official['before']) == 1","len(official['before']) == 2",1),
        ('0548a90b22ea99bde36e4ecdd73e741159989786','89b580ee60a0edba0cf4f66d0bb48f3a79fee2a1',1),
        ("'accepted_closure_modules': 1","'accepted_closure_modules': 2",1)]
    restorer,changes['restore_accepted_successor_literal.py']=transform(old_restorer,replacements)
    write(OUT/'restore_accepted_successor_literal.py',restorer)
    retain(OLD/'restore_accepted_literal.py','history/accepted_literal_restorer.py.txt')
    write(OUT/'README.md','''# Original saved actions20283–20288

Two new modules /31 endpoints retain learned indices820–825,186 original
ordered initial hints for each action, the exact conclusions and separate
deletion records. The188-clause representative uses accepted20282Literal;
only the absent unit is deduced from original clauses5759/5760/9577.
Six exact variable maps bind each original formula and compactCore entailment.

All46 prior accepted protected pairs remain fixed; accepted20282Literal adds
one genuine source/object pair. There are47 protected pairs,37 logical imports
and39 source modules in the union. The accepted batch-audit helper is reused
byte-for-byte. No accepted source is compiled/replayed. Historical Part022,
original runtime/compiler/checker,8GiB/1200s limits and first-attempt guards
remain exact. No RUP check, census, solver, query, main or ledger write.
Status: PREPARED_UNCOMPILED. Full saved refutation UNPROVED; P196 UNRESOLVED.
''')
    plan['files']=[pin(p) for p in sorted(OUT.rglob('*')) if p.is_file()]
    write(OUT/'gate_plan.json',plan)
    plan_sha=sha((OUT/'gate_plan.json').read_bytes())
    original=(OLD/'run_gate.py').read_text()
    old_endpoint_block='''            namespace = row['endpoints'][0].rsplit('.', 1)[0]
            need(namespace.startswith(DECL_PREFIX) and
                 all(endpoint.rsplit('.', 1)[0] == namespace for endpoint in row['endpoints']),
                 'Endpoint namespace differs')
            harness.TARGETS[short] = (namespace.removeprefix(DECL_PREFIX),
                                     [endpoint.rsplit('.', 1)[1] for endpoint in row['endpoints']],
                                     row['source']['sha256'], compiled['object_sha256'])'''
    new_endpoint_block='''            expected_endpoints = ([DECL_PREFIX + 'SavedRup20283Literal.literal_unsat']
                if short == 'SavedRup20283Literal' else
                [DECL_PREFIX + 'SavedRup' + str(i) + 'Original.' + e
                 for i in row['saved_ids'] for e in ['formula_exact', 'local_unsat',
                 'hint_indices_exact', 'hint_indices_initial', 'compactCore_entails']])
            need(row['endpoints'] == expected_endpoints, 'Exact per-action endpoint namespaces differ')
            harness.TARGETS[short] = ('', row['endpoints'],
                                     row['source']['sha256'], compiled['object_sha256'])'''
    # Endpoint assembly is the already accepted batch helper interface; no checker changes.
    runner_edits=[
        ('20282','20283_20288',original.count('20282')),
        ('SavedRup20283_20288Literal','SavedRup20283Literal',1),
        ('research/41ada-saved20283_20288','research/41ada-saved20283-20288',1),
        ('accepted20279 literal theorem','accepted20282 literal theorem',1),
        (OLD_PLAN_SHA,plan_sha,1),
        ("plan['endpoints'] == 6","plan['endpoints'] == 31",1),
        ("review['endpoints'] == 6","review['endpoints'] == 31",1),
        ("len(plan['accepted_imports']) == 46","len(plan['accepted_imports']) == 47",1),
        ("len(plan['all_source_pins']) == 38","len(plan['all_source_pins']) == 39",1),
        ('thirty-eight-source','thirty-nine-source',1),
        ("    replay_helper = DELTA / 'run_first_transport_replay.py'",
         "    original_replay_helper = DELTA / 'run_first_transport_replay.py'\n    need(digest(original_replay_helper) == plan['original_replay_helper_sha256'],\n         'Original accepted replay helper differs')\n    replay_helper = DELTA / 'run_saved20283_20288_first_replay.py'\n    copy_exact(package / 'helpers/run_saved_batch_first_replay.py', replay_helper)",1),
        ("        record['literal_restoration'] = literal.restore(package, plan, BASE)",
         "        record['literal_restoration'] = literal.restore(package, plan, BASE)\n        successor_spec = importlib.util.spec_from_file_location(\n            'saved20283_20288_accepted_successor_restore', package / 'restore_accepted_successor_literal.py')\n        successor = importlib.util.module_from_spec(successor_spec)\n        successor_spec.loader.exec_module(successor)\n        record['successor_literal_restoration'] = successor.restore(package, plan, BASE)",1),
        ("record['new_application_specific_donor_transports'] = 1",
         "record['new_application_specific_donor_transports'] = 1\n        record['new_application_specific_unit_consequences'] = 1",1),
        ("record['logical_imports'] = 36","record['logical_imports'] = 37",1),
        ("record['protected_accepted_inputs'] = 46","record['protected_accepted_inputs'] = 47",1),
        (old_endpoint_block,new_endpoint_block,1),
        ('PASS_TWO_NEW_MODULES_SIX_ENDPOINTS_ONE_ORIGINAL_BINDING','PASS_TWO_NEW_MODULES_31_ENDPOINTS_SIX_ORIGINAL_BINDINGS',1),
        ('modules=2, endpoints=6, saved_local_instances=1, owned_saved_ids=[20283_20288]',
         'modules=2, endpoints=31, saved_local_instances=6, owned_saved_ids=list(range(20283,20289))',1)]
    runner,changes['run_gate.py']=transform(original,runner_edits)
    write(OUT/'run_gate.py',runner)
    runner_sha=sha(runner.encode())
    original=(OLD/'preflight.py').read_text()
    preflight,changes['preflight.py']=transform(original,[
        ('20282','20283_20288',original.count('20282')),
        ('SavedRup20283_20288Literal','SavedRup20283Literal',1),
        ('research/41ada-saved20283_20288','research/41ada-saved20283-20288',1),
        (OLD_PLAN_SHA,plan_sha,1),(OLD_RUNNER_SHA,runner_sha,1),
        ("review['endpoints'] == 6","review['endpoints'] == 31",1),
        ("plan['endpoints'] == 6","plan['endpoints'] == 31",1),
        ("plan['owned_saved_action_ids'] == [20283_20288] and plan['learned_index'] == 819",
         "plan['owned_saved_action_ids'] == list(range(20283,20289)) and plan['learned_indices'] == list(range(820,826))",1),
        ("len(plan['accepted_imports']) == 46","len(plan['accepted_imports']) == 47",1),
        ("len(plan['all_source_pins']) == 38","len(plan['all_source_pins']) == 39",1),
        ('Single-action proof scope differs','Six-action proof scope differs',1),
        ("'new_modules':2,'new_endpoints':6,'protected_accepted_inputs':46,'logical_imports':36",
         "'new_modules':2,'new_endpoints':31,'protected_accepted_inputs':47,'logical_imports':37",1)])
    write(OUT/'preflight.py',preflight)
    original=(OLD/'workflow.yml').read_text()
    workflow,changes['workflow.yml']=transform(original,[
        ('20282','20283_20288',original.count('20282')),
        ('SavedRup20283_20288Literal','SavedRup20283Literal',3),
        ('saved20283_20288_savedrup20283_20288literal_verification','saved20283_20288_savedrup20283literal_verification',2),
        ('research/41ada-saved20283_20288','research/41ada-saved20283-20288',1),
        ('and six endpoint audits','and31 endpoint audits',1)])
    write(OUT/'workflow.yml',workflow)
    registry=json.loads((OLD/'registry.json').read_text())
    registry.pop('learned_index')
    registry.update(project='Native22Saved20283_20288OriginalBindings',modules=MODULES,endpoints=all_eps,
                    owned_saved_ids=IDS,learned_indices=list(range(820,826)))
    write(OUT/'registry.json',registry)
    write(OUT/'gate_derivation.json',{'schema':'p196-saved20283_20288-exact-gate-adaptation-v1',
        'status':'SOURCE_ONLY_NOT_EXECUTED','predecessor_accepted_commit':'e73f55440d818fac54275b892fe8a405002344eb',
        'predecessor_plan_sha256':OLD_PLAN_SHA,'predecessor_runner_sha256':OLD_RUNNER_SHA,
        'accepted_batch_helper_commit':'a82659f574ca4228d2033f7247c85473b8056e6d',
        'accepted_batch_helper_blob':'a07b22e705c02201914b992aa6dd483321fa0f34',
        'accepted_batch_helper_sha256':BATCH_HELPER_SHA,'files':changes,
        'compile_helper_identical':True,'batch_replay_helper_identical':True,
        'all46_prior_protected_inputs_identical':True,'new_accepted_input_pairs':1,
        'logical_imports':37,'source_union':39,'old_proof_replays':0,'new_proof_calls':0})
    for name in ['restore_donor.py','restore_accepted_pattern.py','restore_accepted_literal.py']:
        need((OUT/name).read_bytes()==(OLD/name).read_bytes(),'Original restorer changed')
    for p in OUT.glob('*.py'):
        ast.parse(p.read_text(),filename=str(p))
    import yaml
    document=yaml.safe_load(workflow)
    blocks=[s['run'] for j in document['jobs'].values() for s in j['steps'] if 'run' in s]
    for block in blocks:
        r=subprocess.run(['bash','-n'],input=block,text=True,capture_output=True)
        need(r.returncode==0,r.stderr)
    write(OUT/'package_manifest.json',{'schema':'p196-saved20283_20288-frozen-packet-v1',
        'status':'PREPARED_REVIEW_PENDING','source_parent':plan['bootstrap_commit'],
        'files':[pin(p) for p in sorted(OUT.rglob('*')) if p.is_file()],
        'proof_calls':0,'old_proof_replays':0,'old_import_builds':0,'new_sdk_copies':0})
    write(HERE/'packet_source_preflight.json',{'status':'PASS_SOURCE_SYNTAX_AND_EXACT_INVERSES_ONLY',
        'plan_sha256':plan_sha,'runner_sha256':runner_sha,'workflow_sha256':sha(workflow.encode()),
        'modules':MODULES,'endpoints':31,'protected_accepted_inputs':47,'logical_imports':37,
        'source_union':39,'shell_blocks':len(blocks),'old_proof_replays':0,'compiler_calls':0,
        'controls_repeated':False,'target_execution':False})
    print(json.dumps({'packet':str(OUT),'plan_sha256':plan_sha,'runner_sha256':runner_sha,
                     'workflow_sha256':sha(workflow.encode()),'files':sum(p.is_file() for p in OUT.rglob('*'))}))

if __name__=='__main__':
    main()
