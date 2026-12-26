#!/usr/bin/env python3
"""Data-only author checks; descriptor models do not stand in for old binaries."""
import ast
import argparse
import copy
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import frozen_input_binding as b
import archive_inventory
import build_controller
INPUTS = Path('/workspace/scratch/ab208c869d0b/root_actual20_frozen_inputs')
FROZEN = HERE / 'frozen'
P = FROZEN / 'payload-data'
C, N = [], []

def check(ok, name, detail=None):
    if not ok:
        raise AssertionError(name)
    C.append({'name': name, 'detail': detail})

def reject(name, action, message):
    try:
        action()
    except (ValueError, FileNotFoundError) as error:
        observed = re.sub(r'/tmp/actual20-data-check-[^/\s]+', '<TEMP>', str(error)).replace(str(P), '<PAYLOAD>')
        check(message in str(error), 'negative:' + name, observed)
        N.append({'name': name, 'observed': observed})
    else:
        raise AssertionError('Prohibited fixture accepted: ' + name)

def changed(path, raw, action):
    before = path.read_bytes()
    try:
        path.write_bytes(raw)
        return action()
    finally:
        path.write_bytes(before)

def function(text, name):
    node = next(x for x in ast.parse(text).body if isinstance(x, ast.FunctionDef) and x.name == name)
    return ''.join(text.splitlines(keepends=True)[node.lineno-1:node.end_lineno])

def independent_tree(files):
    pending, dirs, result = {}, {''}, {}
    for path, row in files.items():
        parent, _, name = path.rpartition('/')
        pending.setdefault(parent, []).append((name, '100644', row['git_blob']))
        parts = parent.split('/') if parent else []
        for i in range(len(parts)+1): dirs.add('/'.join(parts[:i]))
    for directory in sorted(dirs, key=lambda x: (-x.count('/'), -len(x), x)):
        entries = sorted(pending.get(directory, []), key=lambda r: r[0] + ('/' if r[1]=='40000' else ''))
        raw = b''.join((mode+' '+name).encode()+b'\0'+bytes.fromhex(sha) for name,mode,sha in entries)
        sha = hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
        result[directory] = sha
        if directory:
            parent, _, name = directory.rpartition('/')
            pending.setdefault(parent, []).append((name, '40000', sha))
    return result

def main():
    raw = (FROZEN/'CONTROLLER_PROPOSAL.json').read_bytes(); proposal=json.loads(raw)
    mr=(P/'payload_manifest.json').read_bytes(); manifest=json.loads(mr)
    cr=(FROZEN/'expected/PREPARED_CONTROL.json').read_bytes(); control=json.loads(cr)
    check(proposal['scope']==b.SCOPE, 'exact20/full22/60/old57/119/closure77')
    check(proposal['required_primary_parent']==b.CANONICAL and proposal['branch']==b.BRANCH, 'actual18e-isolated-branch')
    check(len(proposal['files'])==77 and len(proposal['immutable_references'])==119, 'strict-inline/reference-split')
    check(proposal['manifest']['content'].encode()==mr, 'whole-manifest')
    check(proposal['expected_prepared_control']['content'].encode()==cr, 'whole-expected-control')
    check(len(control['files'])==219, '219-prepared-files-before-control')
    origin=json.loads((INPUTS/'BUNDLE_ORIGIN.json').read_bytes())
    for name,pin in origin['files'].items(): check(b.file_pin(INPUTS/name)==pin, 'root-input:'+name)
    for name,row in proposal['files'].items():
        body=row['content'].encode()
        check(b.pin(body)==b.core_pin(row), 'inline-pin:'+name)
        check((P/name).read_bytes()==body, 'inline-readback:'+name)
        check(b.core_pin(row)==manifest['files'][name], 'inline-manifest:'+name)
    context=b.read_context(P)
    rows,selected,validation=b.validate_texts(P,context)
    plan,old=context['NEW20_FULL22_PLAN.json'],context['ACCEPTED_OLD57_INPUTS.json']
    check(len(rows)==20 and sum(r['full_endpoint_count'] for r in rows)==22, 'real-source-policy/full-audits')
    for row in rows:
        stem=row['module'].rsplit('.',1)[1]
        meta=json.loads((P/'targets'/stem/'ENDPOINTS.json').read_bytes())
        check(b.expected_audit(meta)==(P/row['audit_path']).read_bytes(), 'original-full-audit:'+stem)
        check(row['source_origin']==plan['modules'][row['index']]['original_source_authority'], 'exact-original-authority:'+stem)
    for name,row in proposal['immutable_references'].items():
        check(row['pin']==selected[name]==manifest['files'][name], 'reference-pin:'+name)
        check(row['commit']==b.CANONICAL and row['path'].startswith(b.CANONICAL_DIRECTORY+'/accepted-work/'), 'original-copy-locator:'+name)
        if name.endswith('.lean'): check(b.file_pin(P/name)==row['pin'], 'actual-old-source:'+name)
        else: check(not (P/name).exists(), 'old-binary-not-materialized:'+name)
    check(sum(n.endswith('.trace') for n in selected)==5 and 'not an assertion' in old['trace_policy'], 'exact-trace-selection-policy')
    for name,row in proposal['files'].items():
        if name.endswith('.py'):
            ast.parse(row['content']);check(True, 'real-python-ast:'+name)
    h=b.load_module('actual20_author_helper',P/'successor_gate.py')
    for name,sha in b.HELPERS.items(): check(b.file_pin(P/name)['git_blob']==sha, 'immutable-helper:'+name)
    check(len(function((P/'successor_gate.py').read_text(),'run_stage').encode())==2118, 'literal2118-run_stage')
    baseline=(INPUTS/'helpers/physical_four_gate.py').read_text();driver=(P/'actual_paired_gate.py').read_text()
    start='            records.append(h.run_stage("compile",\n';end='            axioms = h.parse_axioms('
    native=driver[driver.index(start):driver.index(end)]
    check(native==baseline[baseline.index(start):baseline.index(end)] and len(native.encode())==686,'literal686-native-block')
    calls=[x for x in ast.walk(ast.parse(driver)) if isinstance(x,ast.Call) and isinstance(x.func,ast.Attribute) and x.func.attr=='run_stage']
    check(len(calls)==3 and [x.args[0].value for x in calls]==['compile','replay','audit'],'only-three-native-sites')
    check('for index, row in enumerate(rows):' in driver and 'h.NATIVE_PROCESSES == 60' in driver,'20-only-loop60-stages')
    check('h.install(output / "control.json", control_raw)' in driver,'raw-utf8-control-install')
    check(h.MEMORY==8*1024**3 and h.SECONDS==1200 and h.LIMITS=={'memory_bytes':8*1024**3,'cpu_seconds':1200,'wall_seconds':1200},'unchanged8GiB1200limits')
    check('LEAN_NUM_THREADS="1"' in driver and 'os.sched_setaffinity' in driver and '"-j1"' in native,'unchangedj1-affinity')
    for name in ['frozen_input_binding.py','prepare_actual_paired.py','archive_inventory.py','save_job_outcomes.py']:
        text=(P/name).read_text();names={x.func.id for x in ast.walk(ast.parse(text)) if isinstance(x,ast.Call) and isinstance(x.func,ast.Name)}
        check(not names & {'eval','exec','compile','__import__'},'no-dynamic-code:'+name)
        check(not re.search(r'\b(subprocess|urllib|requests|socket)\b',text),'no-process-network:'+name)
    expected,generated=b.prepare_model(P,manifest,mr,context,rows,selected,validation)
    check(b.dumps(expected)==cr,'real-python-exact-control-model')
    check(list(control['files'])==[str(p) for p in sorted(Path(n) for n in control['files'])],'Path-component-order')
    for name,body in generated.items(): check(b.pin(body)==control['files'][name],'generated-receipt:'+name)
    for name,pin in control['files'].items(): check(b.valid_pin(pin)==pin,'prepared-descriptor:'+name)
    trees=independent_tree({**manifest['files'],'payload_manifest.json':b.pin(mr)})
    check(trees['']==proposal['payload_tree'] and len(trees)==len(proposal['payload_trees'])==31,'independent197leaves31trees')
    workflow=proposal['workflow']['content']
    check(workflow.encode()==(FROZEN/'WORKFLOW.yml').read_bytes(),'workflow-raw-exact')
    check(workflow.count(b.pin(mr)['sha256'])==2 and workflow.count(b.pin(cr)['sha256'])==3,'all-rendered-control/manifest-literals')
    check('contents: read' in workflow and 'actions: read' in workflow and 'contents: write' not in workflow,'read-only-workflow-permissions')
    check('17786433755/zip' in workflow and 'export_console_evidence' not in workflow,'only-runtime-download-no-original-console-export')
    check(workflow.count('actions/upload-artifact@')==1,'one-original-ZIP-artifact')
    check('timeout-minutes: 360' in workflow and 'timeout-minutes: 300' in workflow,'outer-time-budget-reserves-upload')
    check(workflow.count('set -euo pipefail')==workflow.count('        run: |')==5,'explicit-pipefail-all-run-steps')
    reject('missing-actual-old-object',lambda:b.actual_copy_receipt(P,context,selected),'Required ordinary file absent')
    reject('incomplete-local-payload-cannot-prepare',lambda:b.validate_payload(P,b.pin(mr)['sha256']),'Strict payload membership differs')
    bad=copy.deepcopy(context);bad['NEW20_FULL22_PLAN.json']['new_native_stages']=57
    reject('reduced-native-scope',lambda:b.validate_texts(P,bad),'Exact frozen scope differs')
    bad=copy.deepcopy(context);bad['ACCEPTED_OLD57_INPUTS.json']['modules'][old['old_order'][0]]['selected_trace']=old['modules']['P196.Foundations.LychrelDigitSums']['selected_trace']
    reject('sixth-selected-trace',lambda:b.selected_files(bad['ACCEPTED_OLD57_INPUTS.json']),'Exactly 57 source/object pairs')
    bad=copy.deepcopy(manifest);bad['files']['independent-review.json']=b.pin(b'{}\n')
    reject('review-inside-payload',lambda:b.prepare_model(P,bad,b.dumps(bad),context,rows,selected,validation),'Exact controller payload shape differs')
    path=P/rows[0]['audit_path']
    reject('changed-full-audit',lambda:changed(path,path.read_bytes()+b'\n',lambda:b.validate_texts(P,context)),'Exact text identity differs')
    path=P/('work/'+old['old_order'][0].replace('.','/')+'.lean')
    reject('changed-accepted-source',lambda:changed(path,path.read_bytes()+b'-- changed\n',lambda:b.validate_texts(P,context)),'Exact text identity differs')
    path=P/'provenance/NEW20_FULL22_PLAN.json'
    reject('forged-root-plan-encoding',lambda:changed(path,path.read_bytes()+b' ',lambda:b.read_context(P)),'Exact text identity differs')
    policy=b.load_module('actual20_author_policy',P/'lean_source.py')
    reject('new-admit',lambda:h.validate_source(b'import Std\ntheorem x : True := by sorry\n',policy,['Std']),'Canonical source policy failed')
    reject('new-metaprogram',lambda:h.validate_source(b'import Std\nrun_cmd pure ()\n',policy,['Std']),'Canonical source policy failed')
    with tempfile.TemporaryDirectory(prefix='actual20-data-check-') as temporary:
        temp=Path(temporary);fake=temp/'fake.bin';fake.write_bytes(b'NEGATIVE FIXTURE; NOT A LEAN OBJECT')
        first_object=selected[next(n for n in selected if n.endswith('.olean'))]
        reject('fake-binary-actual-byte-path',lambda:b.actual_copy_receipt(temp,context,{'fake.bin':first_object}),'Actual old copied bytes differ')
        (temp/'symlink').symlink_to(fake)
        reject('symlink',lambda:b.members(temp),'Symlink rejected');(temp/'symlink').unlink()
        h.install(temp/'control.json',cr)
        check((temp/'control.json').read_bytes()==cr,'real-helper-raw-control-install')
        original=temp/'original';seeded=archive_inventory.seed(P,original,b.pin(mr)['sha256'])
        check(seeded['selected_old_binary_read_by_seed']==0 and len(seeded['files'])==77,'real77-text-archive-seed-no-old-binaries')
        partial=original/'run/work/fixture.partial-object.bin';partial.parent.mkdir(parents=True)
        partial.write_bytes(b'SYNTHETIC PRESERVATION FIXTURE\x00\xff\n')
        log=original/'run/modules/00-fixture/evidence/compile.log';log.parent.mkdir(parents=True)
        log.write_bytes(b'SYNTHETIC failed-stage log\n')
        archive_inventory.inventory(original)
        index=json.loads((original/'ORIGINAL_FILE_INVENTORY.json').read_bytes())
        check(index['files']['run/work/fixture.partial-object.bin']==b.file_pin(partial),'raw-partial-object-preservation')
        check(index['files']['run/modules/00-fixture/evidence/compile.log']==b.file_pin(log),'raw-failure-log-preservation')
        check(len(index['expected_new_module_paths'])==20 and index['new_acceptance'] is False,'all20-original-presence-no-admission')
        check(all(not item['present'] for row in index['expected_new_module_paths'] for item in row['paths'].values()),'absences-not-labelled-success-or-skipped')
    check(h.NATIVE_PROCESSES==0,'all-data-tests-zero-proof-native')
    reproduction=HERE/'reproduction-build'
    build_controller.build(INPUTS,reproduction)
    check((reproduction/'CONTROLLER_PROPOSAL.json').read_bytes()==raw,'whole-second-proposal-reproduction')
    check((reproduction/'expected/PREPARED_CONTROL.json').read_bytes()==cr,'whole-second-control-reproduction')
    check((reproduction/'WORKFLOW.yml').read_bytes()==(FROZEN/'WORKFLOW.yml').read_bytes(),'whole-second-workflow-reproduction')
    shutil.rmtree(reproduction)
    report={'schema':'p196-actual20-author-data-review-v1','status':'PASS_DATA_ONLY_NO_NATIVE',
        'checks_passed':len(C),'checks':C,'negative_cases':N,'scope':b.SCOPE,
        'proposal':b.pin(raw),'payload_tree':proposal['payload_tree'],'manifest':b.pin(mr),
        'expected_control':b.pin(cr),'workflow':b.pin((FROZEN/'WORKFLOW.yml').read_bytes()),
        'root_bundle':b.pin((INPUTS/'BUNDLE_ORIGIN.json').read_bytes()),
        'real_python':True,'actual57_source_bodies_checked':True,'actual_old_object_trace_positive_validation':False,
        'report_reproduction_note':'Negative error paths are normalized to <PAYLOAD>/<TEMP>; original first-pass report is retained verbatim as history. Payload/control/workflow bytes are unchanged.',
        'descriptor_fixture_qualification':'Expected old-copy/control data uses exact Root descriptors. Production byte validation rejected absent and synthetic incorrect bytes. No actual old object/trace was fetched, fabricated as valid, or executed.',
        'native_processes':0,'provider_original_acquisitions':0,'remote_mutations':0,
        'no_lean_compiler_checker_loaded':True,'source_changes':0,'original_audits_changed':0,
        'author_corrections':json.loads((HERE/'reports/AUTHOR_CORRECTION_HISTORY.json').read_bytes()),
        'limitations':['Local payload-data intentionally lacks62 accepted object/trace bodies; Root installs their exact119 existing Git leaves before hosted preparation.',
          'No local positive end-to-end copy/native execution is claimed. The positive control is explicitly an expected descriptor model.',
          'Remote publication is separate from this local author report; computed new Git identities alone do not imply remote creation.',
          'Native helper/per-stage8GiB/1200s/j1 stay unchanged. Workflow360 minutes and native-step300 minutes are outer scheduling envelopes reserving evidence-upload time.']}
    report_raw=b.dumps(report);(HERE/'reports/AUTHOR_DATA_REVIEW.json').write_bytes(report_raw)
    print(json.dumps({'status':report['status'],'checks_passed':len(C),'negative_cases':len(N),'report':b.pin(report_raw),'proposal':b.pin(raw),'native_processes':0},indent=2))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs',type=Path,default=INPUTS)
    INPUTS=parser.parse_args().inputs
    main()
