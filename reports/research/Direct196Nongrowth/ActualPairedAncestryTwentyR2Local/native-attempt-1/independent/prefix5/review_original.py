#!/usr/bin/env python3
"""Independent data-only review of the first five completed Actual20 R2 originals.

The program reads a frozen text/descriptor input. It never imports the controller,
executes Lean/checker/runtime binaries, downloads originals or grants admission.
"""
import argparse
import hashlib
import json
import math
import re
from pathlib import Path

CONTROL_PIN = {'bytes': 1600721, 'sha256': '766d39cd4d84f2ce5382a2de5df3feac6caece89019c2206bcb742cec37b10aa', 'git_blob': '3bcb1b1d25e13332334c13fc5d7bd22271fb4109'}
REVIEW_PIN = {'bytes': 371052, 'sha256': '95364c902a2c614cfd41f7a946dfacd4a48e5315b61041631aae9a38992ca20d', 'git_blob': '64248a8efa6f0302437bb67087f0c4af2b6b5d49'}
ACTIVATION_PIN = {'bytes': 2271, 'sha256': 'f22923ee1764baa3c3326d7246b4c0b933ca0b12271ba520f5ab8c94a6346e17', 'git_blob': '928dbf8db34e8013b393868d03d1d9775c940b18'}
DRIVER_PIN = {'bytes': 12926, 'sha256': 'aab37563217e03b7c7c188614fdf3b8ec7c21c19814851b2d690c6f143360a76', 'git_blob': '94e69acb57be316467b6ffbe03c979371f049773'}
OLD_AUTHORITY = '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'
EXPECTED_BASE = '/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1'
EXPECTED_MODULES = [
    'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineContinuation',
    'P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveNineThirteen',
    'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineThirteen',
    'P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRunCenter',
    'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFour',
]
EXPECTED_OBJECTS = [
    (2376728, 'ea4040b56895ac660373da9958f8271c8848d8d76014fbe948f7470ca698d854'),
    (2056528, 'c15b724531a1ed0a4a5a55128bc679713aab546ca36dbd8ca0205cd5f58a4c35'),
    (903792, 'feb14d5d37e40b62cc3f7f7303b068b99aa2ad20a0ecb8ec12d4ae6fda387a51'),
    (888864, '12a1ef58a4ab3125e1d75126ada53600ec15d62445bcd8d3be2e99ee1e8e2fb4'),
    (894096, '4624d37f74f05a88a2c209ac46988004c0e5ce6d035a9d295b3fc031faffc68e'),
]
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
AXIOM_PATTERN = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")

def pin(raw):
    data = raw.encode('utf-8') if isinstance(raw, str) else raw
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def keys_pin(value):
    return {k: value[k] for k in ['bytes', 'sha256', 'git_blob']}

def render_audit(module):
    return (module['audit_header'] + '\n'.join(module['type_examples']) + '\n'
            + '\n'.join('#print axioms ' + name for name in module['endpoints']) + '\n')

def review(data):
    checks = []
    def check(name, condition):
        if not condition:
            raise ValueError('Independent original review failed: ' + name)
        checks.append({'name': name, 'passed': True})
    def eq(name, actual, expected):
        check(name, actual == expected)
    texts = data['texts']
    observed = data['actual_original_file_pins']
    prepared = data['actual_prepared_file_pins']
    def raw(name):
        return texts[name]
    def obj(name):
        return json.loads(raw(name))
    control_raw = raw('original/control.json')
    control = json.loads(control_raw)
    original = data['original_directory']
    packet = data['packet_directory']
    work = original + '/work'
    gate_review = obj('authority/CONTROLLER_REVIEW.json')
    activation = obj('authority/ROOT_ACTIVATION.json')
    handoff = obj('authority/ROOT_NATIVE_HANDOFF.json')
    aggregate = obj('original/result.json')
    progress = obj('original/progress.json')
    receipt = obj('packet/evidence/OLD57_COPY_RECEIPT.json')
    accepted_old = obj('packet/provenance/ACCEPTED_OLD57_INPUTS.json')
    runtime_receipt = obj('runtime/export_receipt.json')
    runtime_authority = obj('packet/provenance/RUNTIME_AUTHORITY.json')
    expected_scope = {'new_modules': 20, 'full_endpoints': 22, 'new_native_stages': 60,
                      'old_modules': 57, 'old_selected_files': 119, 'old_native_stages': 0,
                      'project_closure': 77}
    eq('input schema', data['schema'], 'p196-actual20-r2-original-prefix5-review-input-v1')
    eq('actual original local directory', original, EXPECTED_BASE + '/native-attempt-1')
    eq('actual prepared packet directory', packet, EXPECTED_BASE + '/packet')
    eq('original control exact independent pin', pin(control_raw), CONTROL_PIN)
    eq('original control observed raw pin', observed['control.json'], CONTROL_PIN)
    eq('actual prepared control equals original control', data['actual_prepared_control_pin'], CONTROL_PIN)
    eq('full prior independent controller review', pin(raw('authority/CONTROLLER_REVIEW.json')), REVIEW_PIN)
    eq('prior controller review count', gate_review['check_count'], 1889)
    check('prior controller checks all pass', all(c['passed'] for c in gate_review['checks']))
    eq('prior controller reviewed current bytes', gate_review['prepared_control'], CONTROL_PIN)
    eq('genuine pre-execution Root activation', pin(raw('authority/ROOT_ACTIVATION.json')), ACTIVATION_PIN)
    eq('activation execution owner', activation['owner'], 'Root129')
    eq('activation source owner', activation['source_owner'], 'bf1a113a98a4e93885b6c805819b7da0e41bd261')
    eq('activation exact control', activation['controller'], CONTROL_PIN)
    eq('activation exact prior review', keys_pin(activation['independent_review']), REVIEW_PIN)
    eq('activation actual fresh output guard', activation['fresh_output_verified_absent'], True)
    eq('activation before any proof call', activation['proof_calls_at_reservation'], 0)
    eq('activation handoff bytes', pin(raw('authority/ROOT_NATIVE_HANDOFF.json')), activation['handoff'])
    eq('activation explicit command equals handoff', activation['command'], handoff['command'])
    eq('explicit local execution flag', activation['command'][-1], '--execute-local')
    eq('activation output directory', activation['command'][activation['command'].index('--output') + 1], original)
    eq('activation expected control argument', activation['command'][activation['command'].index('--expected-control') + 1], CONTROL_PIN['sha256'])
    eq('activation original scope', activation['scope'], expected_scope)
    eq('control original scope', control['scope'], expected_scope)
    eq('control first five ordered modules', control['new_order'][:5], EXPECTED_MODULES)
    eq('twenty source modules retained', len(control['modules']), 20)
    eq('twenty-two declared full endpoints retained', sum(m['full_endpoint_count'] for m in control['modules']), 22)
    eq('driver exact reviewed bytes', pin(raw('packet/actual_paired_gate.py')), DRIVER_PIN)
    eq('reviewed native block bytes', gate_review['native_block']['bytes'], 686)
    eq('reviewed run_stage bytes', gate_review['run_stage']['bytes'], 2118)
    eq('all prepared members retained', set(prepared), set(control['files']))
    eq('prepared member count excludes control', len(prepared), 219)
    for path, expected in control['files'].items():
        eq('actual prepared member: ' + path, prepared[path], expected)
    for name, text in texts.items():
        if name.startswith('original/'):
            eq('complete original text pin: ' + name, pin(text), observed[name[len('original/'):]])
        elif name.startswith('packet/'):
            eq('complete prepared text pin: ' + name, pin(text), control['files'][name[len('packet/'):]])
    eq('same accepted old authority', receipt['authority_commit'], OLD_AUTHORITY)
    eq('old inventory original authority retained', accepted_old['authority_commit'], '685ab527c7d56dd810724fed04f89b52c0bc4db5')
    eq('old57 root accepted raw input', pin(raw('packet/provenance/ACCEPTED_OLD57_INPUTS.json')), control['accepted_inputs'])
    eq('copy receipt exact authority pin', receipt['root_accepted_inventory'], control['accepted_inputs'])
    eq('old57 ordered context', receipt['modules'], control['old_order'])
    eq('old57 original accepted order', accepted_old['old_order'], control['old_order'])
    eq('old57 context size', len(control['old_order']), 57)
    eq('old57 exact dependency set', set(control['dependencies']), set(control['old_order']))
    eq('old selected file count', len(receipt['files']), 119)
    eq('old trace selection count', receipt['selected_traces'], 5)
    eq('old receipt selected count', receipt['selected_files'], 119)
    eq('old copy receipt status', receipt['status'], 'ACTUAL_SELECTED_BYTES_MATCH_ROOT_ACCEPTED_INPUTS')
    for key in ['old_compilations', 'old_replays', 'old_audits']:
        eq('copy receipt ' + key, receipt[key], 0)
    eq('copy adapter grants no new acceptance', receipt['new_admission_by_copy_adapter'], False)
    for key in ['dependency_compilations', 'dependency_replays', 'dependency_audits']:
        eq('control ' + key, control[key], 0)
    check('new targets disjoint from old57', not set(control['new_order']) & set(control['old_order']))
    old_selected_paths = set()
    for name in control['old_order']:
        d = control['dependencies'][name]
        a = accepted_old['modules'][name]
        for label, suffix in [('source', '.lean'), ('object', '.olean')]:
            path = 'work/' + name.replace('.', '/') + suffix
            old_selected_paths.add(path)
            eq('old authority ' + label + ': ' + name, d[label], keys_pin(a[label]))
            eq('old scalar hash ' + label + ': ' + name, d[label + '_sha256'], d[label]['sha256'])
            eq('old post-run actual ' + label + ': ' + name, observed[path], d[label])
            eq('old copy descriptor ' + label + ': ' + name, receipt['files'][path], d[label])
            eq('old pre-execution snapshot ' + label + ': ' + name, gate_review['old_actual_file_readbacks'][path], observed[path])
        if d.get('selected_trace') is not None:
            path = 'work/' + name.replace('.', '/') + '.trace'
            old_selected_paths.add(path)
            eq('old actual selected trace: ' + name, observed[path], d['selected_trace'])
            eq('old copy selected trace: ' + name, receipt['files'][path], d['selected_trace'])
            eq('old pre-execution trace: ' + name, gate_review['old_actual_file_readbacks'][path], observed[path])
    eq('literal old119 membership', old_selected_paths, set(receipt['files']))
    eq('literal old119 pre-execution snapshot membership', old_selected_paths, set(gate_review['old_actual_file_readbacks']))
    for path in sorted(old_selected_paths):
        eq('old prepared versus post-run byte binding: ' + path, prepared[path], observed[path])
    runtime = control['runtime']
    eq('runtime authority raw values', runtime_authority['runtime'], runtime)
    eq('runtime36 original export receipt', pin(raw('runtime/export_receipt.json'))['sha256'], runtime['export_receipt_sha256'])
    eq('runtime36 actual manifest', data['actual_runtime_file_pins']['original_manifest']['sha256'], runtime['manifest_sha256'])
    eq('runtime36 receipt manifest', runtime_receipt['manifest_sha256'], runtime['manifest_sha256'])
    eq('runtime36 toolchain', runtime_receipt['toolchain'], control['toolchain'])
    eq('runtime36 checker commit', runtime_receipt['checker_commit'], control['checker_commit'])
    for key, receipt_key in [('compiler', 'lean_sha256'), ('checker', 'checker_sha256')]:
        actual = data['actual_runtime_file_pins'][key]
        eq('actual runtime binary full hash: ' + key, actual['sha256'], runtime[receipt_key])
        eq('actual runtime binary versus original export: ' + key, actual['sha256'], runtime_receipt[receipt_key])
        eq('actual runtime binary versus pre-execution observation: ' + key, actual, gate_review['runtime_executable_readbacks'][key])
    expected_limits = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200}
    eq('whole control caps/thread', control['limits'], dict(expected_limits, jobs=1))
    eq('aggregate original terminal failure preserved', aggregate['status'], 'FAILED')
    eq('aggregate actual native processes', aggregate['native_processes'], 16)
    eq('aggregate old native processes', aggregate['old_native_stages'], 0)
    eq('aggregate completed first5 only', [x['module'] for x in aggregate['accepted_modules']], EXPECTED_MODULES)
    eq('aggregate retains full twenty original order', aggregate['new_order'], control['new_order'])
    eq('aggregate uncompleted excludes first5 only', aggregate['uncompleted_modules'], control['new_order'][5:])
    eq('progress is earlier honest snapshot', progress['status'], 'IN_PROGRESS')
    eq('progress original completed prefix equals terminal aggregate prefix', progress['accepted_modules'], aggregate['accepted_modules'])
    eq('progress snapshot count before failed sixth', progress['native_processes'], 15)
    eq('progress next module is failed sixth', progress['next_module'], control['new_order'][5])
    for label, value in [('aggregate', aggregate), ('activation', activation), ('handoff', handoff)]:
        eq(label + ' local environment', value['execution_environment'] if 'execution_environment' in value else 'ROOT_OWNED_LOCAL', 'ROOT_OWNED_LOCAL')
        eq(label + ' no fabricated source commit', value['source_commit'], None)
    eq('aggregate no fabricated GitHub run', aggregate['workflow_run'], None)
    eq('aggregate exact local attempt', aggregate['local_attempt'], 'native-attempt-1')
    eq('twenty actual presence observations', len(data['new_module_presence']), 20)
    compiler = data['runtime_directory'] + '/lean4/bin/lean'
    checker = data['runtime_directory'] + '/checker/.lake/build/bin/lean4checker'
    allowed_options = ['set_option autoImplicit false', 'set_option Elab.async false',
                       'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000']
    prefix_descriptors = []
    admitted = []
    endpoint_table = []
    stage_table = []
    for index, m in enumerate(control['modules'][:5]):
        name = m['module']
        stem = name.split('.')[-1]
        directory = 'modules/%02d-%s' % (index, stem)
        evidence = 'original/' + directory + '/evidence/'
        source_raw = raw('original/' + m['source_path'])
        audit_raw = raw('original/' + directory + '/ImportedAudit.lean')
        result_name = 'original/' + directory + '/result.json'
        result_raw = raw(result_name)
        result = json.loads(result_raw)
        reuse_raw = raw(evidence + 'dependency-reuse.json')
        reuse = json.loads(reuse_raw)
        module_control = obj(evidence + 'control.json')
        object_path = m['source_path'][:-5] + '.olean'
        actual_object = observed[object_path]
        source_pin = pin(source_raw)
        audit_pin = pin(audit_raw)
        eq('module index ' + name, m['index'], index)
        eq('module whole original control ' + name, module_control, m)
        eq('module source whole bytes ' + name, source_pin, {'bytes': m['source_bytes'], 'sha256': m['source_sha256'], 'git_blob': m['source_git_blob']})
        eq('module audit whole bytes ' + name, audit_pin, {'bytes': m['audit_bytes'], 'sha256': m['audit_sha256'], 'git_blob': m['audit_git_blob']})
        eq('module original audit equals exact prepared audit ' + name, audit_raw, raw('packet/' + m['audit_path']))
        eq('module entire intended audit independently rendered ' + name, audit_raw, render_audit(m))
        eq('module metadata retained exact ' + name, pin(raw('packet/' + m['metadata_path'])), m['metadata_pin'])
        eq('module literal source imports ' + name, re.findall(r'^import\s+(\S+)\s*$', source_raw, re.M), m['imports'])
        eq('module exact source options ' + name, re.findall(r'^set_option .+$', source_raw, re.M), allowed_options)
        check('module imports restricted to old57 or original completed prefix ' + name, set(m['imports']) <= set(control['old_order']) | set(EXPECTED_MODULES[:index]))
        eq('module original old57 dependency context ' + name, reuse['original_dependencies'], control['dependencies'])
        eq('module exact earlier original prefix context ' + name, reuse['accepted_prior_targets'], prefix_descriptors)
        eq('module old compile zero ' + name, reuse['dependency_compilations'], 0)
        eq('module old replay zero ' + name, reuse['dependency_replays'], 0)
        eq('module original three-stage status ' + name, result['status'], 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS')
        eq('module exact result identity ' + name, result['module'], name)
        eq('module result original control hash ' + name, result['control_sha256'], CONTROL_PIN['sha256'])
        eq('module result reviewed driver hash ' + name, result['driver_sha256'], DRIVER_PIN['sha256'])
        eq('module result source origin ' + name, result['original_source_authority'], m['source_origin'])
        eq('module result canonical source ' + name, result['canonical_source'], m['canonical_source'])
        eq('module result source plan ' + name, result['source_plan'], control['source_plan'])
        eq('module result old accepted input ' + name, result['accepted_inputs'], control['accepted_inputs'])
        eq('module original source hash ' + name, result['source_sha256'], source_pin['sha256'])
        eq('module original audit hash ' + name, result['audit_sha256'], audit_pin['sha256'])
        eq('module original object size/hash ' + name, (actual_object['bytes'], actual_object['sha256']), EXPECTED_OBJECTS[index])
        eq('module result actual object hash ' + name, result['object_sha256'], actual_object['sha256'])
        eq('module result actual object size ' + name, result['object_bytes'], actual_object['bytes'])
        eq('module full1 endpoint inventory ' + name, result['endpoints'], m['endpoints'])
        eq('module full1 complete literal type ' + name, result['explicit_type_examples'], m['type_examples'])
        eq('module full1 audit count ' + name, result['full_type_examples'], 1)
        eq('module source full1 count ' + name, m['full_endpoint_count'], 1)
        eq('module stage order ' + name, [r['stage'] for r in result['records']], ['compile', 'replay', 'audit'])
        eq('module successful process count ' + name, result['native_processes'], 3)
        eq('module old compilation count ' + name, result['dependency_compilations'], 0)
        eq('module old replay count ' + name, result['dependency_replays'], 0)
        eq('module local run environment ' + name, result['execution_environment'], 'ROOT_OWNED_LOCAL')
        eq('module same local attempt ' + name, result['local_attempt'], 'native-attempt-1')
        eq('module no fabricated source commit ' + name, result['source_commit'], None)
        eq('module no fabricated workflow identity ' + name, result['workflow_run'], None)
        expected_entry = dict(result, result_path=directory + '/result.json', result_sha256=pin(result_raw)['sha256'])
        eq('aggregate first5 full raw result binding ' + name, aggregate['accepted_modules'][index], expected_entry)
        commands = {
            'compile': [compiler, '-DwarningAsError=true', '-j1', '-o', original + '/' + object_path, original + '/' + m['source_path']],
            'replay': [checker, '-v', name],
            'audit': [compiler, '-DwarningAsError=true', '-j1', original + '/' + directory + '/ImportedAudit.lean'],
        }
        for stage_index, stage in enumerate(['compile', 'replay', 'audit']):
            record_name = evidence + stage + '.json'
            log_name = evidence + stage + '.log'
            record = obj(record_name)
            log = raw(log_name)
            eq(stage + ' raw record equals whole result ' + name, record, result['records'][stage_index])
            eq(stage + ' stage name ' + name, record['stage'], stage)
            eq(stage + ' exact command ' + name, record['command'], commands[stage])
            eq(stage + ' original status ' + name, record['status'], 'PASS')
            eq(stage + ' original exit code ' + name, record['exit_code'], 0)
            eq(stage + ' working directory ' + name, record['cwd'], work)
            eq(stage + ' import path ' + name, record['LEAN_PATH'], work)
            eq(stage + ' single thread ' + name, record['LEAN_NUM_THREADS'], '1')
            eq(stage + ' unchanged hard limits ' + name, record['limits'], expected_limits)
            eq(stage + ' source identity ' + name, record['source_sha256'], source_pin['sha256'])
            eq(stage + ' audit identity ' + name, record['audit_source_sha256'], audit_pin['sha256'])
            eq(stage + ' actual raw log ' + name, record['log_sha256'], pin(log)['sha256'])
            eq(stage + ' exact dependency context ' + name, record['dependency_reuse_sha256'], pin(reuse_raw)['sha256'])
            eq(stage + ' actual same object ' + name, record['object_sha256'], actual_object['sha256'])
            eq(stage + ' actual object size ' + name, record['object_bytes'], actual_object['bytes'])
            check(stage + ' elapsed within unchanged wall cap ' + name, isinstance(record['seconds'], (int, float)) and math.isfinite(record['seconds']) and 0 <= record['seconds'] < 1200)
            check(stage + ' no hidden launch/binding failure ' + name, not {'launch_error', 'binding_error'} & set(record))
            if stage == 'compile':
                check('compile fresh target object ' + name, 'input_object_sha256' not in record)
            else:
                eq(stage + ' same input and output object ' + name, record['input_object_sha256'], actual_object['sha256'])
            if stage == 'replay':
                eq('replay complete original success log ' + name, log, 'replaying ' + name + '\n')
            elif stage == 'audit':
                matches = AXIOM_PATTERN.findall(log)
                eq('audit exact endpoint output order ' + name, [x[0] for x in matches], m['endpoints'])
                check('audit no additional diagnostics ' + name, not AXIOM_PATTERN.sub('', log).strip())
                ax = {}
                for endpoint, body in matches:
                    values = [s.strip() for s in body.split(',') if s.strip()]
                    eq('audit complete standard axiom set ' + endpoint, set(values), ALLOWED_AXIOMS)
                    eq('audit no duplicate axioms ' + endpoint, len(values), len(set(values)))
                    ax[endpoint] = values
                eq('audit parsed original axioms equal result ' + name, ax, result['axioms'])
            else:
                check('compile no warning/error/admission token ' + name, not re.search(r'\bsorryAx\b|\berror:|\bwarning:|INTERNAL PANIC', log))
                check('compile has only optional original axiom output ' + name, not AXIOM_PATTERN.sub('', log).strip())
                check('compile printed only intended endpoints ' + name, set(x[0] for x in AXIOM_PATTERN.findall(log)) <= set(m['endpoints']))
            stage_table.append({'module_index': index, 'module': name, 'stage': stage,
                                'record_path': data['text_paths'][record_name], 'record_pin': pin(raw(record_name)),
                                'log_path': data['text_paths'][log_name], 'log_pin': pin(log), 'record': record})
        prefix_descriptors.append({'module': name, 'source_sha256': source_pin['sha256'],
                                   'object_sha256': actual_object['sha256'], 'result_sha256': pin(result_raw)['sha256']})
        admitted.append({'index': index, 'module': name, 'source': source_pin, 'audit': audit_pin,
                         'object': actual_object, 'object_path': original + '/' + object_path,
                         'source_path': original + '/' + m['source_path'],
                         'audit_path': original + '/' + directory + '/ImportedAudit.lean',
                         'result_path': data['text_paths'][result_name], 'result_pin': pin(result_raw),
                         'dependency_snapshot': pin(reuse_raw), 'original_result': result,
                         'earlier_original_prefix': reuse['accepted_prior_targets'], 'literal_imports': m['imports']})
        endpoint_table.extend({'module': name, 'endpoint': endpoint, 'full_type_example': example,
                               'full_type_pin': pin(example), 'audit': audit_pin, 'axioms': result['axioms'][endpoint]}
                              for endpoint, example in zip(m['endpoints'], m['type_examples']))
    eq('exact successful original stage total', len(stage_table), 15)
    eq('exact successful original full endpoint total', len(endpoint_table), 5)
    eq('original five objects distinct', len({a['object']['sha256'] for a in admitted}), 5)
    presence = data['new_module_presence']
    for i, row in enumerate(presence):
        eq('presence original module order ' + str(i), row['module'], control['new_order'][i])
        eq('presence original module index ' + str(i), row['index'], i)
        eq('all20 sources prepared does not imply native ' + str(i), row['source_exists'], True)
        eq('only first6 module evidence directories ' + str(i), row['module_directory_exists'], i < 6)
        eq('only first5 original successful objects ' + str(i), row['object_exists'], i < 5)
        if i < 5:
            eq('complete three-stage evidence member set ' + str(i), row['evidence_members'],
               ['audit.json', 'audit.log', 'compile.json', 'compile.log', 'control.json', 'dependency-reuse.json', 'replay.json', 'replay.log'])
        elif i == 5:
            eq('failed sixth only compile evidence', row['evidence_members'], ['compile.json', 'compile.log', 'control.json', 'dependency-reuse.json'])
        else:
            eq('unattempted later module evidence empty ' + str(i), row['evidence_members'], [])
    failed = control['modules'][5]
    faildir = 'modules/05-' + failed['module'].split('.')[-1]
    failbase = 'original/' + faildir
    failresult = obj(failbase + '/result.json')
    failrecord = obj(failbase + '/evidence/compile.json')
    faillog = raw(failbase + '/evidence/compile.log')
    failreuse_raw = raw(failbase + '/evidence/dependency-reuse.json')
    failreuse = json.loads(failreuse_raw)
    eq('aggregate actual failed sixth', aggregate['failed_module'], failed['module'])
    eq('failed sixth exact status', failresult['status'], 'FAILED')
    eq('failed sixth no completed native receipt', failresult['completed_records'], [])
    eq('failed sixth native count includes actual failed compile', failresult['native_processes_total'], 16)
    eq('failed sixth compile exit', failrecord['exit_code'], 1)
    eq('failed sixth compile status', failrecord['status'], 'FAIL')
    eq('failed sixth literal raw failure hash', pin(faillog)['sha256'], 'fc15cad28ff991f340681ca75e2d99793e5c437efadc1c40b5a53a8e90e20f2e')
    eq('failed sixth literal raw failure size', pin(faillog)['bytes'], 227779)
    eq('failed sixth receipt raw log binding', failrecord['log_sha256'], pin(faillog)['sha256'])
    eq('failed sixth source binding', failrecord['source_sha256'], failed['source_sha256'])
    eq('failed sixth audit binding', failrecord['audit_source_sha256'], failed['audit_sha256'])
    eq('failed sixth dependency receipt binding', failrecord['dependency_reuse_sha256'], pin(failreuse_raw)['sha256'])
    eq('failed sixth prior completed context unchanged', failreuse['accepted_prior_targets'], prefix_descriptors)
    eq('failed sixth old context unchanged', failreuse['original_dependencies'], control['dependencies'])
    eq('failed sixth unchanged limits', failrecord['limits'], expected_limits)
    check('failed sixth no object receipt', not {'object_sha256', 'object_bytes'} & set(failrecord))
    eq('failed sixth exact error locations', re.findall(r'\.lean:(\d+):\d+: error:', faillog), ['317', '318', '319'])
    stage_paths = sorted(path for path in observed if re.fullmatch(r'modules/[^/]+/evidence/(?:compile|replay|audit)\.json', path))
    eq('all actual stage records exactly 15 successes plus failed sixth', len(stage_paths), 16)
    eq('actual compile records only six new targets', sum(p.endswith('/compile.json') for p in stage_paths), 6)
    eq('actual replay records only five new targets', sum(p.endswith('/replay.json') for p in stage_paths), 5)
    eq('actual audit records only five new targets', sum(p.endswith('/audit.json') for p in stage_paths), 5)
    check('all actual stage targets are in attempted new prefix', all(any('/%02d-%s/' % (m['index'], m['module'].split('.')[-1]) in p for m in control['modules'][:6]) for p in stage_paths))
    for key in ['new_native_processes', 'provider_original_requests', 'old_object_replays', 'runtime_binary_executions']:
        eq('review collector ' + key, data['acquisition'][key], 0)
    findings = [
        'The aggregate remains FAILED; only the original first five completed modules are proposed for Root admission.',
        'The accepted-prefix proposal covers five modules, five complete literal endpoints and fifteen successful original stages.',
        'The sixteenth native process was the failed sixth compilation; it is preserved and gives no acceptance credit.',
        'All five fresh original object files were read in full by the data-only collector and match compile, replay, audit and result identities.',
        'Replay and audit used the same object produced by compilation; both pre-stage and post-stage recorded hashes agree with current bytes.',
        'All full literal imported audit bodies independently reconstruct from the reviewed control, including the entire retained hypotheses and conclusions.',
        'Every imported audit prints exactly its intended endpoint and exactly the standard propext, Classical.choice and Quot.sound axioms.',
        'Source-local autoImplicit false is retained. Actual native argv has warningAsError and one thread; it does not separately contain -DautoImplicit=false.',
        'The unchanged source heartbeat and recursion options are 4000000 and 100000; memory, CPU and wall caps remain 8 GiB, 1200 seconds and 1200 seconds.',
        'All 119 original old source/object/selected-trace files match the accepted old57 context, prepared copies and pre-execution snapshot after the run.',
        'The five old trace files are explicitly selected originals. Other unselected historical traces are not asserted absent.',
        'All57 old modules are copy-only. Original native commands name only six new compilation targets and the first five replay/audit targets.',
        'Each completed module retains the exact ordered prior-success prefix and the complete unchanged old57 dependency context.',
        'The runtime compiler and checker were hashed in full, without execution, and match both original Runtime36 authority and pre-execution pins.',
        'The original aggregate and module results identify ROOT_OWNED_LOCAL and native-attempt-1, with null GitHub workflow/source-commit identities.',
        'The PREPARED_ONLY handoff and IN_PROGRESS progress file are historical snapshots; the terminal aggregate and exact receipts establish the completed outcome.',
        'The failed sixth module has no object, replay or audit receipt. The remaining fourteen targets have no original evidence directories or objects.',
        'All20 source files existed in preparation; their presence does not grant proof or native credit to unattempted targets.',
        'Computed Git identities of local objects are exact byte identities, not claims that those object blobs have already been remotely published.',
        'A text-only checker replay uses recorded actual byte-hash observations. Re-running the collector against the original directory repeats the actual local reads.',
        'This independent report is an admission proposal. Root retains final admission, publication and registry authority.',
        'No proof process, old proof replay, provider-original request, runtime binary execution or reference mutation was performed by this reviewer.',
    ]
    return {
        'schema': 'p196-actual20-r2-original-prefix5-independent-review-v1',
        'status': 'PASS_ORIGINAL_PREFIX5_PROPOSED_FOR_ROOT_ADMISSION',
        'reviewer': '/root/verification_route', 'execution_owner': 'Root129',
        'root_admission_granted_by_this_report': False,
        'original_identity': {'activation': ACTIVATION_PIN, 'execution_environment': 'ROOT_OWNED_LOCAL',
                              'local_attempt': 'native-attempt-1', 'source_commit': None, 'workflow_run': None,
                              'original_directory': original, 'aggregate_status': aggregate['status']},
        'controller': {'control': CONTROL_PIN, 'driver': DRIVER_PIN, 'independent_gate_review': REVIEW_PIN,
                       'handoff': pin(raw('authority/ROOT_NATIVE_HANDOFF.json')), 'scope': expected_scope},
        'proposal_scope': {'modules': 5, 'full_endpoints': 5, 'successful_original_native_stages': 15,
                           'original_total_native_stages': 16, 'old_modules': 57, 'old_selected_files': 119,
                           'old_native_stages': 0, 'excluded_failed_modules': 1, 'excluded_unattempted_modules': 14,
                           'new_reviewer_native_stages': 0},
        'accepted_prefix_proposal': admitted,
        'full_endpoint_table': endpoint_table, 'original_stage_table': stage_table,
        'original_prefix_descriptors': prefix_descriptors,
        'old_context': {'canonical_copy_authority': OLD_AUTHORITY, 'inventory_original_authority': accepted_old['authority_commit'], 'order': control['old_order'],
                        'dependencies': control['dependencies'], 'copy_receipt': pin(raw('packet/evidence/OLD57_COPY_RECEIPT.json')),
                        'accepted_inventory': control['accepted_inputs'],
                        'actual_post_run_selected_files': {p: observed[p] for p in sorted(old_selected_paths)},
                        'old_compilations': 0, 'old_replays': 0, 'old_audits': 0},
        'runtime': {'control_authority': runtime, 'toolchain': control['toolchain'], 'checker_commit': control['checker_commit'],
                    'original_export_receipt': pin(raw('runtime/export_receipt.json')), 'actual_post_run_file_pins': data['actual_runtime_file_pins'],
                    'limits': control['limits']},
        'preserved_failure': {'module': failed['module'], 'index': 5, 'result': failresult, 'record': failrecord,
                              'compile_log': pin(faillog), 'compile_log_path': data['text_paths'][failbase + '/evidence/compile.log'],
                              'object_absent': not presence[5]['object_exists'], 'accepted_credit': 0,
                              'unattempted_later_modules': control['new_order'][6:]},
        'original_aggregate': {'pin': pin(raw('original/result.json')), 'path': data['text_paths']['original/result.json'],
                               'progress_pin': pin(raw('original/progress.json')), 'progress_status': progress['status'],
                               'progress_native_count_before_failure': progress['native_processes']},
        'original_file_inventory': observed, 'new_module_presence': presence,
        'raw_text_inventory': {k: pin(v) for k, v in sorted(texts.items())},
        'execution': {'checker': 'Standalone Python standard library; data-only.',
                      'controller_imports': 0, 'new_native_processes': 0, 'provider_original_requests': 0,
                      'reference_mutations': 0, 'actual_binary_observations': data['acquisition'],
                      'binary_bodies_embedded_in_input': False},
        'check_count': len(checks), 'checks': checks, 'finding_count': len(findings), 'findings': findings,
    }

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--input', required=True)
    ap.add_argument('--output', required=True)
    args = ap.parse_args()
    input_raw = Path(args.input).read_bytes()
    result = review(json.loads(input_raw))
    result['complete_input_pin'] = pin(input_raw)
    encoded = json.dumps(result, ensure_ascii=False, indent=2) + '\n'
    Path(args.output).write_text(encoded)
    print(json.dumps({'status': result['status'], 'checks': result['check_count'], 'findings': result['finding_count'],
                      'report_pin': pin(encoded), 'modules': 5, 'full_endpoints': 5, 'original_successful_stages': 15,
                      'reviewer_native_processes': 0}))

if __name__ == '__main__':
    main()
