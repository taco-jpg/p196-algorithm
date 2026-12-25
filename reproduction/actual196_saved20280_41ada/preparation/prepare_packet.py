#!/usr/bin/env python3
"""Prepare one new saved20280 binding; restore the accepted20279 donor only."""
import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / 'saved20279_binding/packet'
OUT = HERE / 'packet'
EVIDENCE = HERE.parent / 'saved20279_binding/result_artifact/publication'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
TARGET = PREFIX + 'SavedRup20280Original'
LITERAL = PREFIX + 'SavedRup20279Literal'
OLD_PLAN_SHA = '5e7e3e7562ea4dbf3de79415c8e3195563fad2cfa37994ca5627683b736fdd06'
OLD_RUNNER_SHA = '80d3bc55c09b7c50632ce22e141738c1c840763d13315ac8c2d5903e246a1828'
REVIEW = HERE.parent.parent / 'post_v13_environment_delta/saved20280_source_review/independent_review.json'
REVIEW_SHA = 'acf4e669f58228ed5f2c82f95b1840475aed18f3a93a7d8fe2f2f1b6a612a18c'
OLD_REVIEW = HERE.parents[1] / 'inactive_tail_canonicalization/peer_saved20279_review/independent_review.json'
OLD_REVIEW_SHA = '7593872ff28f456a17ef5542635bd6e6fdcb32a279133b3821cfc2c749bd5c5c'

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
    need(sha((OLD/'gate_plan.json').read_bytes()) == OLD_PLAN_SHA, 'Prior plan')
    need(sha((OLD/'run_gate.py').read_bytes()) == OLD_RUNNER_SHA, 'Prior runner')
    old_plan = json.loads((OLD/'gate_plan.json').read_text())
    for row in old_plan['files']:
        need(pin(OLD/row['path'], row['path']) == row, 'Prior payload: ' + row['path'])
    manifest = json.loads((HERE/'source_manifest.json').read_text())
    need([r['module'] for r in manifest['modules']] == [TARGET] and
         manifest['endpoint_count'] == 5 and manifest['action'] == 20280 and
         manifest['learned_index'] == 817, 'One target scope')
    review_raw = REVIEW.read_bytes()
    need(sha(review_raw) == REVIEW_SHA, 'Independent source review pin')
    review = json.loads(review_raw)
    need('PASS' in review['status'], 'Source review status')
    source_row = manifest['modules'][0]
    need(pin(HERE/source_row['path'], source_row['path']) ==
         {k:source_row[k] for k in ['path','bytes','sha256']}, 'Frozen source')
    OUT.mkdir()
    skip = {'README.md','ownership_intake.json','generate_exact20279.py','original_intake.json',
            'source_manifest.json','source_publication_readback.json',
            'reviews/source_independent_review.json','reviews/source_independent_review_script.py'}
    for row in old_plan['files']:
        if row['path'] not in skip and not row['path'].startswith('sources/'):
            link(OLD/row['path'], row['path'])
    for name in ['run_gate.py','preflight.py','workflow.yml','gate_plan.json','README.md',
                 'registry.json','package_manifest.json','independent_review.json','restore_accepted_pattern.py']:
        source = OLD_REVIEW if name == 'independent_review.json' else OLD/name
        if name == 'independent_review.json':
            need(sha(source.read_bytes()) == OLD_REVIEW_SHA, 'Exact prior operational review')
        link(source, 'history/saved20279.' + name + '.txt')
    for source in sorted((HERE/'preparation_history').rglob('*')):
        if source.is_file():
            link(source, 'history/preparation/' + str(source.relative_to(HERE/'preparation_history')))
    for name in ['prepare_source.py','original_intake.json','ownership_intake.json','current_claim.md',
                 'source_manifest.json','source_derivation.json','source_publication_readback.json']:
        link(HERE/name, name)
    write(OUT/'reviews/source_independent_review.json',review_raw)
    source_relative='sources/'+str(Path(*TARGET.split('.')).with_suffix('.lean'))
    write(OUT/source_relative,(HERE/source_row['path']).read_bytes())
    literal_root = OUT/'accepted/saved20279_literal'
    for name in ['source.lean','module.olean','compile/receipt.json','compile/compiler.log',
                 'compile/source.lean.snapshot','official/receipt.json',
                 'official/official_kernel_replay.log','official/imported_axiom_audit.log',
                 'official/AxiomAudit.lean']:
        link(EVIDENCE/'SavedRup20279Literal'/name,'accepted/saved20279_literal/'+name)
    for name in ['primary_receipt.json','readback.json']:
        link(EVIDENCE/name,'accepted/saved20279_literal/'+name)
    official=json.loads((literal_root/'official/receipt.json').read_text())
    need(list(official['before']) == [LITERAL] and official['before']==official['after'], 'Accepted literal closure')
    plan=copy.deepcopy(old_plan)
    plan.update(schema='p196-saved20280-one-module-first-gate-plan-v1',
        owned_saved_action_ids=[20280],learned_index=817,endpoints=5,
        application_specific_literal_proof=False,accepted_literal_reused=True,
        logical_import_count=36,protected_input_count=46)
    plan['accepted_imports'][LITERAL]=official['before'][LITERAL]
    plan['logical_imports']=sorted(old_plan['logical_imports']+[LITERAL])
    plan['all_source_pins'].pop(PREFIX+'SavedRup20279Original')
    plan['all_source_pins'][TARGET]=source_row['sha256']
    plan['accepted_literal']={'module':LITERAL,'source_sha256':official['before'][LITERAL]['source'],
        'object_sha256':official['before'][LITERAL]['object'],
        'official_receipt_sha256':sha((literal_root/'official/receipt.json').read_bytes()),
        'original_run_id':51698913118,'original_artifact_id':17814016772,
        'accepted_closure':official['before'],
        'files':[pin(p,p.relative_to(literal_root)) for p in sorted(literal_root.rglob('*')) if p.is_file()]}
    plan['modules']=[{'module':TARGET,'compile_group':'saved20280_savedrup20280original_verification',
        'saved_ids':[20280],'endpoints':source_row['endpoints'],'source':pin(OUT/source_relative),
        'new_RUP_check':False,'new_application_specific_literal_proof':False}]
    need(len(plan['accepted_imports'])==46 and len(plan['all_source_pins'])==37 and
         len(plan['logical_imports'])==36 and plan['accepted_pattern']==old_plan['accepted_pattern'], 'Exact closure counts')
    changes={}
    original=(OLD/'restore_accepted_pattern.py').read_text()
    replacements=[
        ('Pattern19502Reuse','SavedRup20279Literal',original.count('Pattern19502Reuse')),
        ('accepted Pattern19502Reuse','accepted SavedRup20279Literal',0),
        ('13c3fe0d4b75dd956e996a3eaea15307d991f77922052e39e9e22d9abf12567d','600749ab0c285e19bffe7a3d1528c881d2199301f9734102a9ca77088ea0ffd6',1),
        ('3b5a25545989ad3c871deda85475c57dcd3ed0b06d83265fa1c215cb2db51f2f','4209711952d24cf7df37283d2e10ac39ea2f6e234f785bdf3aaa6080ad1241e4',1),
        ('cf7a4897abead99977d9c64db41074c7ca13ee60fc645f34c338e44b88a9812e','09640824614533da7a6e81fdb43fc81c39002baa191791e725cef127b87ce8fe',1),
        ('07a72289cf877591cff9fa33fb4e7b8499e50ab3a7f4337a041676cfa3b16af6','19de3918b9ab8ae3c1ed48030c0c4ce5d99b583f34cc18bfd9c08312a34c94ae',1),
        ('1afb04f56f59e7a7303431967e4fe6525ab144aadd3995d1d242a55c6aef7b6e','a5e49f6cbc538b78c5ce1030e802ca17dd512f546ac9be1a1321cf618493c253',1),
        ('6712e2d09ba14983243917671972f4df05830d965ba07fc87880476c286821a1','7901347863dd1d4d02dc150ccb15d1bf71e977ce6bf7d7c55c749999b7a2c948',1),
        ("['donor_formula_binding', 'formula_unsat', 'signed_instance']","['literal_unsat']",1),
        ('accepted/pattern19502','accepted/saved20279_literal',1),
        ("plan['accepted_pattern']","plan['accepted_literal']",1),
        ('51680451827','51698913118',original.count('51680451827')),
        ('17806721867','17814016772',original.count('17806721867')),
        ('68848','1902328',original.count('68848')),
        ("len(official['before']) == 11","len(official['before']) == 1",1),
        ('PASS_TWO_NEW_MODULES_EIGHT_ENDPOINTS_ONE_ORIGINAL_BINDING','PASS_TWO_NEW_MODULES_SIX_ENDPOINTS_ONE_ORIGINAL_BINDING',1),
        ('cdd8168ce5fec7ae9a865b5e715e8097fae4d13e','0548a90b22ea99bde36e4ecdd73e741159989786',1),
        ('PASS_ORIGINAL_TWO_MODULE_EIGHT_ENDPOINT_ACCEPTANCE','PASS_ORIGINAL_TWO_MODULE_SIX_ENDPOINT_ACCEPTANCE',1),
        ('READY_EXACT_ACCEPTED_PATTERN_NO_PROOF','READY_EXACT_ACCEPTED_LITERAL_NO_PROOF',1),
        ("'accepted_closure_modules': 11","'accepted_closure_modules': 1",1)]
    replacements=[r for r in replacements if r[2]]
    restored,changes['restore_accepted_literal.py']=transform(original,replacements)
    write(OUT/'restore_accepted_literal.py',restored)
    write(OUT/'README.md', '''# Original saved action20280

One new module / five endpoints bind original saved20280 (learned index817).
Its185 original initial hints remain ordered, including closing clause18210.
The separate original deletion is retained as data. The accepted20279 literal
theorem supplies UNSAT through the existing Std.Sat.CNF.unsat_relabel theorem:
only variable labels3771→3791 and5020→5040 change; all polarities remain exact.
There is no new literal proof, RUP reduction, shape census, solver or trajectory.

The original45 accepted inputs remain protected. The actual accepted20279
literal source/object and original compile/replay/audit receipts add one input.
Of these46 protected inputs,36 are logical imports of the one new target;
the complete source closure is37. Historical Part022 remains protected and
is never executed. The accepted donor is copied, never built or replayed.

Original compiler/checker, helpers, explicit sysroot,8GiB/1200s per-stage caps,
first-attempt guards, before/after closure checks and interrupted-output retention
remain exact. Only a reviewed single child of the frozen bootstrap may dispatch.
No main/ledger update. Full saved Native22 refutation remains UNPROVED; P196
remains UNRESOLVED. Status: PREPARED_UNCOMPILED; first verification pending.
''')
    plan['files']=[pin(f) for f in sorted(OUT.rglob('*')) if f.is_file()]
    write(OUT/'gate_plan.json',plan)
    plan_sha=sha((OUT/'gate_plan.json').read_bytes())
    original=(OLD/'run_gate.py').read_text()
    runner,changes['run_gate.py']=transform(original,[
        ('20279','20280',original.count('20279')),
        ('First verification of the original saved20280 literal proof and trace binding.',
         'First verification of original saved20280 using the accepted20279 literal theorem.',1),
        ("MODULES = [MODULE_PREFIX + 'SavedRup20280Literal', MODULE_PREFIX + 'SavedRup20280Original']",
         "MODULES = [MODULE_PREFIX + 'SavedRup20280Original']",1),
        ("plan['endpoints'] == 6","plan['endpoints'] == 5",1),
        ("len(plan['accepted_imports']) == 45","len(plan['accepted_imports']) == 46",1),
        ('Two-module proof scope differs','One-module proof scope differs',1),
        ('PASS_SAVED20280_TWO_MODULE_HOSTED_PACKET','PASS_SAVED20280_ONE_MODULE_HOSTED_PACKET',1),
        ("review['endpoints'] == 6","review['endpoints'] == 5",1),
        ("        record['pattern_restoration'] = pattern.restore(package, plan, BASE)",
         "        record['pattern_restoration'] = pattern.restore(package, plan, BASE)\n"
         "        literal_spec = importlib.util.spec_from_file_location(\n"
         "            'saved20280_accepted_literal_restore', package / 'restore_accepted_literal.py')\n"
         "        literal = importlib.util.module_from_spec(literal_spec)\n"
         "        literal_spec.loader.exec_module(literal)\n"
         "        record['literal_restoration'] = literal.restore(package, plan, BASE)",1),
        ("record['new_application_specific_literal_proofs'] = 1",
         "record['new_application_specific_literal_proofs'] = 0\n        record['accepted_literal_reused'] = True",1),
        ("record['logical_imports'] = 35","record['logical_imports'] = 36",1),
        ("record['protected_accepted_inputs'] = 45","record['protected_accepted_inputs'] = 46",1),
        ('PASS_TWO_NEW_MODULES_SIX_ENDPOINTS_ONE_ORIGINAL_BINDING','PASS_ONE_NEW_MODULE_FIVE_ENDPOINTS_ONE_ORIGINAL_BINDING',1),
        ('modules=2, endpoints=6, saved_local_instances=1','modules=1, endpoints=5, saved_local_instances=1',1),
        (OLD_PLAN_SHA,plan_sha,1)])
    write(OUT/'run_gate.py',runner)
    runner_sha=sha(runner.encode())
    original=(OLD/'preflight.py').read_text()
    preflight,changes['preflight.py']=transform(original,[
        ('20279','20280',original.count('20279')),
        ('before the two-module saved20280 first verification','before the one-module saved20280 first verification',1),
        ("MODULES = ['P196.FoldedDFAMonitor.Native22Refutation.SavedRup20280Literal', 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20280Original']",
         'MODULES = '+repr([TARGET]),1),
        ('PASS_SAVED20280_TWO_MODULE_HOSTED_PACKET','PASS_SAVED20280_ONE_MODULE_HOSTED_PACKET',1),
        ("review['endpoints'] == 6","review['endpoints'] == 5",1),
        ("plan['learned_index'] == 816","plan['learned_index'] == 817",1),
        ("plan['endpoints'] == 6","plan['endpoints'] == 5",1),
        ("len(plan['accepted_imports']) == 45","len(plan['accepted_imports']) == 46",1),
        ("'new_modules':2,'new_endpoints':6,'protected_accepted_inputs':45,'logical_imports':35",
         "'new_modules':1,'new_endpoints':5,'protected_accepted_inputs':46,'logical_imports':36",1),
        (OLD_PLAN_SHA,plan_sha,1),(OLD_RUNNER_SHA,runner_sha,1)])
    write(OUT/'preflight.py',preflight)
    original=(OLD/'workflow.yml').read_text()
    edits=[('20279','20280',original.count('20279')),
        ('name: Original saved20280 literal proof and binding','name: Original saved20280 accepted-donor binding',1),
        ('First two compiles, identical-object official replays, and six endpoint audits',
         'First compile, identical-object official replay, and five endpoint audits',1)]
    prefix='/workspace/scratch/41adaf5a294f/post_v13_defect_delta/'
    for path in [prefix+'saved20280_savedrup20280literal_verification',
                 prefix+'transport_kernel_verification/SavedRup20280Literal',
                 prefix+'local_lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20280Literal.lean',
                 prefix+'local_lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20280Literal.olean',
                 '/dev/shm/p196_41ada_rup_new_module_attempts/saved20280_savedrup20280literal_verification']:
        edits.append(('            '+path+'\n','',1))
    # Empty deletion replacements have no unique inverse occurrence. Preserve
    # exact line removal offsets and reconstruct the original workflow below.
    workflow=original
    wrows=[]
    for before,after,count in edits:
        need(workflow.count(before)==count,'Workflow exact edit')
        offsets=[]; start=0
        while (at:=workflow.find(before,start))>=0:
            offsets.append(at); start=at+len(before)
        workflow=workflow.replace(before,after)
        wrows.append({'before':before,'after':after,'occurrences':count,'offsets':offsets})
    inverse=workflow
    for row in reversed(wrows):
        if row['after']:
            need(inverse.count(row['after'])==row['occurrences'],'Workflow inverse count')
            inverse=inverse.replace(row['after'],row['before'])
        else:
            for at in reversed(row['offsets']):inverse=inverse[:at]+row['before']+inverse[at:]
    need(inverse==original,'Workflow exact inverse')
    changes['workflow.yml']={'before_sha256':sha(original.encode()),'after_sha256':sha(workflow.encode()),
        'changes':wrows,'inverse_recovery':'EXACT'}
    write(OUT/'workflow.yml',workflow)
    write(OUT/'registry.json',{'project':'Native22Saved20280OriginalBinding','status':'PREPARED_UNCOMPILED',
        'modules':[TARGET],'endpoints':source_row['endpoints'],'owned_saved_ids':[20280],'learned_index':817,
        'accepted_interfaces':['Std.Sat.CNF.unsat_relabel',
          'Agent104.DFASafety.Native22Refutation.SavedRup20279Literal.literal_unsat',
          'SavedLocalBindings.localFormula','SavedTraceAssembly.savedClause_initial_entailed',
          'RupComposition.entails_of_local_unsat'],
        'full_saved_refutation':'UNPROVED','p196_status':'UNRESOLVED'})
    write(OUT/'gate_derivation.json',{'schema':'p196-saved20280-exact-gate-adaptation-v1',
        'status':'SOURCE_ONLY_NOT_EXECUTED','predecessor_accepted_commit':'2c46a9636c3cb005cbcd039252082c3298d529a2',
        'predecessor_plan_sha256':OLD_PLAN_SHA,'predecessor_runner_sha256':OLD_RUNNER_SHA,
        'files':changes,'compile_and_replay_helpers_identical':True,
        'all45_prior_protected_inputs_identical':True,'new_accepted_literal_inputs':1,
        'logical_imports':36,'source_union':37,'old_proof_replays':0,'new_proof_calls':0})
    for name in ['run_gate.py','preflight.py','restore_accepted_literal.py']:
        ast.parse((OUT/name).read_text(),filename=name)
    import yaml
    doc=yaml.safe_load(workflow)
    blocks=[s['run'] for j in doc['jobs'].values() for s in j['steps'] if 'run' in s]
    for block in blocks:
        result=subprocess.run(['bash','-n'],input=block,text=True,capture_output=True)
        need(result.returncode==0,result.stderr)
    write(OUT/'package_manifest.json',{'schema':'p196-saved20280-frozen-packet-v1',
        'status':'PREPARED_REVIEW_PENDING','source_parent':plan['bootstrap_commit'],
        'files':[pin(f) for f in sorted(OUT.rglob('*')) if f.is_file()],
        'proof_calls':0,'old_proof_replays':0,'old_import_builds':0,'new_sdk_copies':0})
    write(HERE/'packet_source_preflight.json',{'status':'PASS_SOURCE_SYNTAX_AND_EXACT_INVERSES_ONLY',
        'plan_sha256':plan_sha,'runner_sha256':runner_sha,'workflow_sha256':sha(workflow.encode()),
        'modules':[TARGET],'endpoints':5,'protected_accepted_inputs':46,'logical_imports':36,
        'source_union':37,'shell_blocks':len(blocks),'old_proof_replays':0,
        'compiler_calls':0,'controls_repeated':False,'target_execution':False})
    print(json.dumps({'packet':str(OUT),'plan_sha256':plan_sha,'runner_sha256':runner_sha,
                      'workflow_sha256':sha(workflow.encode()),'files':sum(p.is_file() for p in OUT.rglob('*'))}))

if __name__=='__main__':
    main()
