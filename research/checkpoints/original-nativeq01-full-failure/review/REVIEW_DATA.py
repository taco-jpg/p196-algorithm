import ast
from decimal import Decimal
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import zipfile

BASE = Path('/workspace/shared/p196-q01-failure-data241')
OUT = BASE / 'review390'
ZIP = BASE / 'P196_Q01_Original_Failed_18194456368.zip'
URL = re.compile(rb'https?:(?://|\\/\\/)[^\s\x22\x27<>]+')

def identity(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def dump(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()

checks = []
def check(name, passed, evidence=None):
    checks.append({'name': name, 'pass': bool(passed), 'evidence': evidence})

zipraw = ZIP.read_bytes()
zipid = identity(zipraw)
with zipfile.ZipFile(ZIP) as z:
    infos = z.infolist()
    originals = {i.filename: z.read(i) for i in infos}
redaction = json.loads((OUT / 'REDACTION_MAP.json').read_bytes())
sanitized = {r['member']: (OUT / r['sanitized_relative_path']).read_bytes() for r in redaction['members']}
J = lambda name: json.loads(originals[name])
S = lambda name: originals[name].decode()
M = 'P196.Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore'
NS = 'Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore'
SOURCE = 'source/P196/Direct196Nongrowth/KFourUnitFourReflectedEscapeWordCore.lean'
AUDIT = 'source/P196/Direct196Nongrowth/KFourUnitFourReflectedEscapeWordCoreAudit.lean'
LOG = 'logs/01_' + M + '_compile.log'
RES = 'resources/01_' + M + '_compile.json'
R = J('LEAN_VERIFICATION.json')
A = J('control/ACTIVATION.json')
C = J('control/ACTIVATION_CONSUMED.json')
V = J('control/CURRENT_CONTROL_REVIEW.json')
RT = J('RUNTIME_BINDINGS.json')
STD = J('source/STANDARD_LIBRARY_PINS.json')
RO = J('RESTORED_ACCEPTED_OBJECTS.json')
CL = J('control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json')
LEAF = J(RES)
constants = {}
def static_value(node):
    if isinstance(node, ast.Dict):
        return {static_value(k): static_value(v) for k, v in zip(node.keys, node.values)}
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Mult, ast.Pow)):
        left, right = static_value(node.left), static_value(node.right)
        if not isinstance(left, int) or not isinstance(right, int) or not 0 <= right <= 1024:
            raise ValueError('Unexpected constant arithmetic')
        return left * right if isinstance(node.op, ast.Mult) else left ** right
    return ast.literal_eval(node)

for node in ast.parse(S('control/HOSTED_RUNNER.py')).body:
    if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
        try:
            constants[node.targets[0].id] = static_value(node.value)
        except (ValueError, TypeError):
            pass
SPEC = constants['TARGETS'][0]

check('Exact private ZIP bytes/SHA256/Git and21 unique safe members',
      zipid == {'bytes': 1143151, 'sha256': '94e69e711bf6652dde49206ddeb4ad441c729e72e1a0a3ac9b2453aad63e9d39', 'git_blob': 'b39dd9050d6e627932f3d319386d259bf7fbb8a2'}
      and len(infos) == len(originals) == 21
      and all(not n.startswith('/') and '..' not in PurePosixPath(n).parts for n in originals), zipid)
check('All21 original and sanitized member identities match redaction map',
      set(originals) == set(sanitized) and all(identity(originals[r['member']]) == r['original'] and identity(sanitized[r['member']]) == r['sanitized'] for r in redaction['members']))
redaction_ok = True
for row in redaction['members']:
    original, public = originals[row['member']], sanitized[row['member']]
    matches = list(URL.finditer(original))
    if len(matches) != len(row['redaction_spans']):
        redaction_ok = False
        continue
    parts, last = [], 0
    for found, span in zip(matches, row['redaction_spans']):
        redaction_ok &= found.span() == (span['original_start_byte'], span['original_end_byte'])
        redaction_ok &= hashlib.sha256(found.group()).hexdigest() == span['original_sha256']
        redaction_ok &= public[span['sanitized_start_byte']:span['sanitized_end_byte']] == span['replacement_ascii'].encode()
        parts += [original[last:found.start()], span['replacement_ascii'].encode()]
        last = found.end()
    parts.append(original[last:])
    redaction_ok &= b''.join(parts) == public and not URL.search(public)
check('All49 URL spans are deterministic, exact, and every other byte is literal', redaction_ok and sum(len(r['redaction_spans']) for r in redaction['members']) == 49)

expected_originals = {
 SOURCE: '57eede372df1181739f22e49759ca0c2cd77b289',
 AUDIT: '26ec9a9209f16c67e17bb09a76dc7262a988d1aa',
 'control/HOSTED_RUNNER.py': '9f9131e652edb4dcbf5115aad5189058f4f26361',
 'control/WORKFLOW.yml': '365ad89969988f62e0322f0d7edda0b8a09f1ea3',
 'control/ACTIVATION.json': 'd3f2ecd684e75050ba1db006432661bde955286b',
 'control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json': '7b91aab48d0cb570b602545d3a1d5d153de59b55',
 'control/CURRENT_CONTROL_REVIEW.json': '7d980a4b6342011d5de1ed356fcc1d6af9495a90',
 'source/STANDARD_LIBRARY_PINS.json': '126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6'
}
check('Exact failed source/audit/runner/workflow/activation/review/provider/runtime originals', all(identity(originals[n])['git_blob'] == pin for n, pin in expected_originals.items()), expected_originals)
check('Target source/audit pins match the original archive bodies', SPEC['source_git_sha1'] == expected_originals[SOURCE] and SPEC['audit_git_sha1'] == expected_originals[AUDIT] and SPEC['source_pin'] == [len(originals[SOURCE]), identity(originals[SOURCE])['sha256']] and SPEC['audit_pin'] == [len(originals[AUDIT]), identity(originals[AUDIT])['sha256']])
publics = [(kind, name) for private, kind, name in re.findall(r'^(private\s+)?(def|theorem)\s+(\w+)', S(SOURCE), re.M) if not private]
expected_names = [name for _, name in publics]
source_queries = re.findall(r'^#print axioms (\S+)\s*$', S(SOURCE), re.M)
audit_queries = re.findall(r'^#print axioms (\S+)\s*$', S(AUDIT), re.M)
check('All17 source declarations and query order bind the recorded target', len(publics) == 17 and sum(kind == 'def' for kind, _ in publics) == 5 and source_queries == expected_names and SPEC['source_queries'] == [['axioms', NS + '.' + x] for x in expected_names])
check('Full imported audit has all17 exact ordered queries', audit_queries == [NS + '.' + x for x in expected_names] and SPEC['audit_queries'] == [['axioms', x] for x in audit_queries] and SPEC['audit_commands'] == ['#print axioms ' + x for x in audit_queries])

def arity(header):
    groups, start, depth = [], None, 0
    for i, ch in enumerate(header):
        if ch == '(':
            if depth == 0:
                start = i + 1
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth == 0:
                groups.append(header[start:i])
    return sum(len(group.split(':', 1)[0].split()) for group in groups if ':' in group)

# Locate the declaration colon outside all binder parentheses.
example_headers = []
for match in re.finditer(r'^example\b', S(AUDIT), re.M):
    tail = S(AUDIT)[match.end():]
    depth = 0
    for i, ch in enumerate(tail):
        if ch in '({[':
            depth += 1
        elif ch in ')}]':
            depth -= 1
        elif ch == ':' and depth == 0:
            example_headers.append(tail[:i])
            break
arities = [arity(h) for h in example_headers]
check('Literal full17 examples/27 arguments with balanced nested binders', arities == [1,2,1,2,1,2,2,2,4,2,2,0,2,0,2,2,0] and sum(arities) == 27, arities)
check('Source and imported-audit imports match target metadata', re.findall(r'^import (\S+)', S(SOURCE), re.M) == SPEC['source_imports'] == ['P196.Foundations.LychrelDigitSums'] and re.findall(r'^import (\S+)', S(AUDIT), re.M) == SPEC['audit_imports'] == [M])
check('Original control peer and activation bind exact source/runner/workflow', all(V['selected'][k]['git_blob'] == expected_originals[n] for k, n in [('source', SOURCE), ('audit', AUDIT), ('runner', 'control/HOSTED_RUNNER.py'), ('workflow', 'control/WORKFLOW.yml')]) and A['approved_runner_sha256'] == identity(originals['control/HOSTED_RUNNER.py'])['sha256'] and A['approved_workflow_sha256'] == identity(originals['control/WORKFLOW.yml'])['sha256'] and A['current_control_review_pin'] == [len(originals['control/CURRENT_CONTROL_REVIEW.json']), identity(originals['control/CURRENT_CONTROL_REVIEW.json'])['sha256']])
check('Original positive activation and consumed receipt bind exact run/head', A['enabled'] is True and A['status'] == 'ROOT_APPROVED_Q01_REFLECTED_ESCAPE_WORD_CORE_ACCEPTED_OBJECTS_ONLY' and C['activation_id'] == A['activation_id'] == R['activation_id'] and C['activation_sha256'] == identity(originals['control/ACTIVATION.json'])['sha256'] and C['actual_commit'] == R['github']['GITHUB_SHA'] == '897f5f5b7d5d4046d92ec5f4c99b5e43e96d126a' and C['run_id'] == R['github']['GITHUB_RUN_ID'] == '52637687215' and C['run_attempt'] == R['github']['GITHUB_RUN_ATTEMPT'] == '1')
check('Actual original797/bowen/f1 task and stage lease are preserved', R['task'] == A['task'] and A['task']['taskId'] == A['approved_task_id'] == 'p196-root797-q01-reflected-escape-word-first-native' and A['task']['agentNumber'] == 797 and A['task']['owner'] == 'bowen' and A['task']['fence'] == 1 and A['task']['status'] == 'active' and A['task']['resultEventId'] is None and all(A['task']['updatedAt'] * 1000000 <= st['launch_unix_ns'] <= st['terminal_observed_unix_ns'] < A['task']['expiresAt'] * 1000000 for st in R['stages']))
check('Receipt records exactly two tooling stages and one target compile', [(st['role'], st['kind']) for st in R['stages']] == [('tooling','unpack'),('tooling','build_checker'),('leaf','compile')] and R['controlled_subprocesses_started'] == 3 and R['p196_verification_subprocesses_started'] == 1)
check('Separate resource originals exactly contain every reported stage field', all(all(J('resources/' + st['label'] + '.json')[k] == v for k, v in st.items()) for st in R['stages']))
check('Tooling stages passed; only target compile failed with exit1', [st['returncode'] for st in R['stages']] == [0,0,1] and [st['status'] for st in R['stages']] == ['PASS','PASS','FAILED_ACTUAL_STAGE'] and LEAF['rejection_reasons'] == ['actual_nonzero_returncode'])
prefix = '/home/runner/work/_temp/p196-q01-reflected-escape-word-core-hosted/work/'
expected_command = [prefix + 'toolchain/bin/lean', '-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false', '-o', prefix + 'objects/P196/Direct196Nongrowth/KFourUnitFourReflectedEscapeWordCore.olean', 'P196/Direct196Nongrowth/KFourUnitFourReflectedEscapeWordCore.lean']
check('Actual compile uses strict original canonical-path command', LEAF['command'] == expected_command and LEAF['cwd'] == prefix + 'source', expected_command)
check('Original full source log identity is bound by actual resource record', LEAF['log']['bytes'] == len(originals[LOG]) == 2194 and LEAF['log']['sha256'] == identity(originals[LOG])['sha256'])
log = S(LOG)
reports = re.findall(r"^'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log, re.M)
axioms = {name: ([] if text == 'does not depend on any axioms' else [x.strip() for x in names.split(',') if x.strip()]) for name, text, names in reports}
bad = {name: values for name, values in axioms.items() if set(values) - constants['ALLOWED_AXIOMS']}
check('Actual error is the line94 width-alias omega failure', ':94:36: error: omega could not prove the goal:' in log and 'b := ↑(wordWidth ↑⟨t, ht⟩)' in log and 'c := ↑(wordWidth t)' in log and len(re.findall(r':\d+:\d+: error:', log)) == 1)
check('All17 actual reports retain order and generated sorryAx remains rejected', [name for name, _, _ in reports] == audit_queries and len(axioms) == 17 and bad and all('sorryAx' in values for values in bad.values()) and 'sorryAx' not in constants['ALLOWED_AXIOMS'], {'report_count': len(reports), 'unsafe_report_names': list(bad), 'allowed_axioms': sorted(constants['ALLOWED_AXIOMS'])})
check('No timeout, resource-limit rejection or sent cleanup kill is reported', all(not LEAF[k] for k in ['timed_out','measured_cpu_overrun','measured_wall_overrun','output_limit_exceeded']) and all(not c['sent'] for c in LEAF['cleanup']))
check('Full failure record is preserved and replay/imported audit never started', J('FAILURE.json') == R['failure'] and R['modules'][0]['accepted'] is False and R['modules'][0]['status'] == 'FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED' and not any(st['kind'] in ['default_replay','literal_audit'] for st in R['stages']))
check('Zero acceptance and zero preserved target object products', R['accepted_modules'] == [] and R['component_verified_prefix'] == [] and R['canonical_pool_admission'] is False and R['generated_objects_preserved'] == [] and not any(n.startswith('objects/') for n in originals))
check('No accepted-provider recompilation or replay occurred', all(R[k] == 0 for k in ['accepted_provider_replays_started','accepted_provider_stage_reruns_started','accepted_source_recompilations_started','provider_reconstruction_attempts','provider_mathematical_credit']) and A['provider_restoration']['provider_compile_count'] == A['provider_restoration']['provider_replay_count'] == 0)
check('One restored Foundation object matches admitted route and original hash', len(RO) == len(CL['objects']) == 1 and RO == R['restored_accepted_objects'] and all(RO[0][k] == CL['objects'][0]['expected_object'][k] for k in ['module','bytes','sha256','git_blob_sha1','permissions']) and RO[0]['git_blob_sha1'] == '63f80c5d3211e3835241337b7622593246519fb3' and RO[0]['provider_compile_or_replay'] is False and len(RO[0]['parts']) == 11)
runtime = {r['path']: r for r in RT['records']}
check('All1471 standard runtime records match exact original manifest', len(STD['files']) == 1471 and len(runtime) == len(RT['records']) == 1476 and all({k:runtime.get(prefix+'toolchain/'+r['path'],{}).get(k) for k in ['bytes','sha256','permissions']} == {k:r[k] for k in ['bytes','sha256','permissions']} for r in STD['files']))
expected_extra = {
 'toolchain/bin/lean': (8880,'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',493),
 'checker/.lake/build/bin/lean4checker': (154840392,'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9',493),
 'toolchain/lib/lean/libleanshared.so': (153918616,'2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d',420),
 'toolchain/lib/lean/libleanshared_1.so': (6120,'44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098',420),
 'toolchain/lib/lean/libInit_shared.so': (6120,'44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098',420)
}
check('Compiler/checker/three shared-library runtime records match all five exact pins', all(tuple(runtime.get(prefix+n,{}).get(k) for k in ['bytes','sha256','permissions']) == expected for n,expected in expected_extra.items()))
check('Official checker setup provenance and exact emitted checker are retained', RT['checker_source_commit'] == constants['CHECKER_REF'] == 'e11f65c651edd58d68ba260015d2bfde5102cd7f' and RT['checker_build_status'] == 'PASS_OFFICIAL_SOURCE_BUILD' and RT['toolchain'] == 'leanprover/lean4:v4.19.0' and R['stages'][1]['command'] == [prefix+'toolchain/bin/lake','build','Lean4Checker','lean4checker'] and 'Build completed successfully.' in S('logs/setup02_build_official_checker.log') and R['checker_object'] == {k:runtime[prefix+'checker/.lake/build/bin/lean4checker'][k] for k in ['bytes','sha256','permissions']})
check('Target/source/audit/Foundation/runtime protected records agree before and after', LEAF['protected_before'] == LEAF['protected_after'] and LEAF['protected_unchanged'] is True and LEAF['protected_before'][prefix+'source/'+SOURCE.removeprefix('source/')]['sha256'] == identity(originals[SOURCE])['sha256'] and LEAF['protected_before'][prefix+'source/'+AUDIT.removeprefix('source/')]['sha256'] == identity(originals[AUDIT])['sha256'] and R['runtime_inputs_unchanged'] is True and R['runtime_inputs'] == 1476 and R['final_input_integrity_errors'] == [])
check('Exact effective limits are unchanged in activation/receipt/compile', LEAF['effective_limits'] == R['limits'] == A['limits'] == constants['LIMITS'] and R['runner_budget_seconds'] == A['runner_budget_seconds'] == 750)
check('Whole original charge is exactly33865639174ns, including the leaf', R['current_runner_charge_ns'] == 33865639174 and R['current_runner_charge_seconds'] == '33.865639174' and Decimal(R['current_runner_charge_seconds']) == Decimal(R['current_runner_charge_ns'])/Decimal(10**9) and LEAF['stage_elapsed_ns'] == 16737567172 and LEAF['stage_elapsed_seconds'] == '16.737567172' and LEAF['stage_elapsed_ns'] < R['current_runner_charge_ns'], {'whole_ns': R['current_runner_charge_ns'], 'whole_seconds': R['current_runner_charge_seconds'], 'included_leaf_seconds': LEAF['stage_elapsed_seconds'], 'charge_scope': R['charge_scope']})
check('Original lower-bound fold adds whole charge once, never the included leaf again', Decimal(R['all_column50_known_lower_bound_seconds']) == Decimal(A['prior_accounting']['all_column50_known_lower_bound_seconds']) + Decimal(R['current_runner_charge_seconds']) and R['all_column50_known_lower_bound_seconds'] == '10433.3482975249926' and A['prior_accounting']['all_column50_known_lower_bound_seconds'] == '10399.4826583509926')
check('Old70705 and total unknown remain exact; full prior ledger retained', R['prior_accounting'] == A['prior_accounting'] and R['prior_consumed_seconds'] is None and R['all_column50_seconds'] is None and R['old70705_status'] == 'INTERRUPTED_UNKNOWN' and R['unknown_historical_remainder'] == 'UNQUANTIFIED')

result = {
 'schema':'p196-390-q01-original-failed-data-intake-comparisons-v1',
 'original_zip':zipid,
 'original_receipt':identity(originals['LEAN_VERIFICATION.json']),
 'sanitized_receipt':identity(sanitized['LEAN_VERIFICATION.json']),
 'checks':checks,'total':len(checks),'passed':sum(c['pass'] for c in checks),'failed':[c for c in checks if not c['pass']],
 'actual_scope':{'run_id':52637687215,'job_id':162891386585,'artifact_id':18194456368,'target_native_calls':1,'tooling_subprocesses':2,'replay':0,'imported_audit':0,'accepted_modules':0,'new_mathematical_credit':0},
 'unique_charge':{'key':'run52637687215/artifact18194456368','whole_original_ns':33865639174,'whole_original_seconds':'33.865639174','included_compile_leaf_ns':16737567172,'included_compile_leaf_seconds':'16.737567172','add_leaf_separately':False,'scope':R['charge_scope'],'reported_prior_lower_bound_seconds':'10399.4826583509926','reported_result_lower_bound_seconds':'10433.3482975249926','current_global_total':None,'old70705_status':'INTERRUPTED_UNKNOWN','unknown_remainder':'UNQUANTIFIED'},
 'runtime_qualification':'Archive records and before/after identities only; no new runtime payload download, physical runtime scan or process execution.',
 'inspection_history':[{'kind':'REVIEWER_INSPECTION_SHAPE_ERROR','error':'RESTORED_ACCEPTED_OBJECTS is a list; dictionary-only shape printer stopped. Corrected without candidate changes or check reruns.'},{'kind':'REVIEWER_INSPECTION_SERIALIZATION_ERROR','error':'ALLOWED_AXIOMS is a set; JSON-only display stopped. Corrected display to sorted set without candidate changes or check reruns.'}],
 'frozen_repair_review':'62c205c702fe4e934cfcbc2951bcae3cc754ec77',
 'frozen_repair_review_unchanged':True,
 'operations':{'native':0,'Lean':0,'checker':0,'provider_proof':0,'PREPARE':0,'MODEL':0,'new_download':0,'DATA_workflow':0,'branch_ref_write':0}
}
(OUT/'COMPARISONS.json').write_bytes(dump(result))
print(json.dumps({'comparison_identity':identity(dump(result)),'total':result['total'],'passed':result['passed'],'failed':result['failed'],'unique_charge':result['unique_charge']},indent=2))
