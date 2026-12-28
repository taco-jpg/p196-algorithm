import ast
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil

ROOT = Path(__file__).resolve().parent
AUTHOR = Path('/workspace/scratch/root64-nine-phase-eleven-ports')
SAVED = json.loads((ROOT / 'SAVED_GIT_INPUTS.json').read_text())
PACKET = ROOT / 'candidate'
REPORT = ROOT / 'INDEPENDENT_DATA_REPORT.json'
assert not REPORT.exists(), 'This saved-data assessment is single-execution.'
PACKET.mkdir(exist_ok=True)

def pin(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'mode': '100644'}

checks = []
def check(name, ok, detail=None):
    checks.append({'id': name, 'passed': bool(ok), 'detail': detail})

for row in SAVED['actual_rows']:
    path = AUTHOR / row['path']
    raw = path.read_bytes()
    expected = {k: row[k] for k in ('bytes','sha256','git_blob_sha1','mode')}
    check('whole_candidate.'+row['path'], pin(raw) == expected, expected)
    dst = PACKET / row['path']
    if dst.exists():
        assert dst.read_bytes() == raw
    else:
        shutil.copyfile(path, dst)
for row in SAVED['fresh_whole_texts']:
    raw = (PACKET / row['path']).read_bytes()
    check('fresh_git_text.'+row['path'], raw == row['content'].encode() and pin(raw) == row['pin'] and row['remote_git_sha'] == row['pin']['git_blob_sha1'])
check('candidate.raw_identity', SAVED['raw_commit']['sha'] == SAVED['candidate']['commit'] and SAVED['raw_commit']['tree']['sha'] == SAVED['candidate']['whole_tree'])
check('candidate.sole_parent', [x['sha'] for x in SAVED['raw_commit']['parents']] == [SAVED['candidate']['parent']])
check('candidate.exact_sixteen_additions', len(SAVED['normal_commit']['files']) == 16 and all(x['status']=='added' and x['filename'].startswith(SAVED['candidate']['root']+'/') for x in SAVED['normal_commit']['files']))
check('candidate.actual_packet', SAVED['packet_tree']['sha'] == SAVED['candidate']['packet_tree'] and not SAVED['packet_tree'].get('truncated') and len(SAVED['packet_tree']['tree']) == 16)
by_path = {x['path']: x for x in SAVED['packet_tree']['tree']}
check('candidate.every_actual_leaf', all(by_path[x['path']]['sha'] == x['git_blob_sha1'] and by_path[x['path']]['mode'] == x['mode'] and by_path[x['path']]['size'] == x['bytes'] for x in SAVED['actual_rows']))
rb = SAVED['author_readback']['content']
check('readback.identity', rb['publication']['commit'] == SAVED['candidate']['commit'] and rb['publication']['tree'] == SAVED['candidate']['whole_tree'] and rb['publication']['parent'] == SAVED['candidate']['parent'])
check('readback.complete_sixteen', len(rb['readbacks']) == 16 and {x['path']: {k:x[k] for k in ('bytes','sha256','git_blob_sha1')} for x in rb['readbacks']} == {x['path']: {k:x[k] for k in ('bytes','sha256','git_blob_sha1')} for x in SAVED['actual_rows']} and all(x['whole_exact'] for x in rb['readbacks']))
check('readback.raw_and_single_addition', SAVED['readback_raw']['sha'] == SAVED['author_readback']['commit'] and [x['sha'] for x in SAVED['readback_raw']['parents']] == [SAVED['candidate']['commit']] and len(SAVED['readback_normal']['files']) == 1 and SAVED['readback_normal']['files'][0]['status'] == 'added' and SAVED['readback_normal']['files'][0]['sha'] == SAVED['author_readback']['pin']['git_blob_sha1'])

src = (PACKET/'NinePhaseElevenPorts.lean').read_text()
aud = (PACKET/'NinePhaseElevenPortsAudit.lean').read_text()
parts = json.loads((PACKET/'BUILD_PARTS.json').read_text())
ver = json.loads((PACKET/'LEAN_VERIFICATION.json').read_text())
scope = json.loads((PACKET/'RESULT_AND_SCOPE.json').read_text())
enc = json.loads((PACKET/'OBJECT_ENCODING.json').read_text())
driver = (PACKET/'verify_three_stages.py').read_text()
tree = ast.parse(driver)
def assignment(name):
    for n in tree.body:
        if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets):
            return ast.literal_eval(n.value)
    raise AssertionError(name)
def ws(s):
    return re.sub(r'\s+',' ',s).strip()
def port_replace(text, mapping):
    return re.sub(r'\b(?:'+ '|'.join(sorted(mapping,key=len,reverse=True)) +r')\b',lambda m:mapping[m[0]],text)
def audit_declaration(name):
    text = aud.split('theorem '+name+' ',1)[1].split('\n#print axioms '+name,1)[0]
    header, result = text.split(' :\n',1)
    result, proof = result.split(' :=\n',1)
    return header, result, proof
check('source.exact_single_import', re.findall(r'^import (.+)$',src,re.M) == ['SeventeenOneNineNineAncestor26'])
check('source.seven_declarations', re.findall(r'^(?:private )?(?:def|theorem) (\w+)',src,re.M) == ['Ports','row_bit','row_high','row_low','row_grow','phase_eleven_ports_scalar','same_phase_eleven_ports'])
check('source.no_placeholder_or_new_axiom', not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b',src))
check('source.frozen_ports', src.split('def Ports ',1)[1].split(' : Prop :=\n',1)[1].split('\n\nprivate theorem',1)[0] == parts['ports'])
check('source.frozen_scalar_signature', parts['sig1']+' := by' in src)
check('source.frozen_history_signature', parts['sig2']+' := by' in src)
sig1head = parts['sig1'].split(' :\n',1)[0].removeprefix('theorem phase_eleven_ports_scalar ')
sig2head = parts['sig2'].split(' :\n',1)[0].removeprefix('theorem same_phase_eleven_ports\n    ')
h1,r1,p1 = audit_declaration('literal_1')
h2,r2,p2 = audit_declaration('literal_2')
check('audit.scalar_full_header', ws(sig1head) == ws(h1))
check('audit.actual_history_full_header', ws(sig2head) == ws(h2))
expected1 = port_replace(parts['ports'], {'lowA':'((a + alpha) / 10)'})
expected2 = port_replace(parts['ports'], {'a':'(A (i + 1))','lowA':'(carry A (i + 2))','alpha':'(carry A (V - i))','beta':'(carry A (V - (i + 1)))','delta':'(carry A (V - (i + 2)))','p':'(P (i + 1))','k':'(carry P (W - (i + 1)))','n':'(carry P (W - (i + 2)))','u':'(U (i + 1))'})
check('audit.exact_scalar_expansion', ws(r1) == ws(expected1))
check('audit.exact_history_expansion', ws(r2) == ws(expected2))
check('audit.no_unexpanded_ports_alias', not re.search(r'\bPorts\b',r1+r2))
check('audit.imports_exact_component', re.findall(r'^import (.+)$',aud,re.M) == ['NinePhaseElevenPorts'])
check('audit.scalar_exact_application', ws(p1) == 'phase_eleven_ports_scalar base a alpha beta delta p k n u hA hAlpha hDelta hN hBase hBack hP hK hU')
check('audit.history_exact_application', ws(p2) == 'same_phase_eleven_ports A P U V W i base hA hP hWV hi hGrowA hGrowP hAP hPU hBase hAi hAlow hPi')
check('ports.exact_five_conditional_guards', re.findall(r'\(u = (\d+) →',parts['ports']) == ['9','1','2','3','4'])
check('ports.no_successor_membership_assumption', '(hU : u = (p + 1) % 10 + 1 + k)' in parts['sig1'] and not re.search(r'\bu\s*=\s*(?:1|2|3|4|9)\b',sig1head) and not re.search(r'U \(i \+ 1\)\s*=\s*(?:1|2|3|4|9)\b',sig2head))
check('ports.explicit_mismatch_exception', '(base = 3 ∧ a = 9 ∧ p = 2 ∧ alpha = 1 ∧ beta = 0 ∧ delta = 0 ∧ lowA = 1 ∧ k = 0)' in parts['ports'])
check('history.uniform_index', '(V W i base : Nat)' in sig2head and '(hi : i + 1 < V)' in sig2head and not re.search(r'\b(?:26|27|28)\b',parts['sig2']))
check('history.same_two_growth_maps', '(hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)' in sig2head and '(hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)' in sig2head)
check('history.physical_width_and_growth', '(hWV : W = V + 1)' in sig2head and '(hGrowA : carry A V = 1)' in sig2head and '(hGrowP : carry P W = 1)' in sig2head)
check('history.same_matched_carries', '(hAi : A i = base + 9 * carry A (V - i))' in sig2head and '(hAlow : carry A (i + 1) = carry A (V - i))' in sig2head and '(hPi : P i = 11)' in sig2head)
check('history.actual_derivation_terms', all(x in src for x in ['have backA :','have emitP :','have lowP :','have backP :','have emitU :','have lowA :','rw [lowA]','exact phase_eleven_ports_scalar']))

check('verification.source_pin', ver['source'] == pin(src.encode()))
check('verification.audit_pin', ver['audit'] == pin(aud.encode()))
check('verification.positive_status', ver['status'] == scope['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
expected_limits = {'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
check('verification.exact_limits', ver['limits'] == assignment('limits') == expected_limits)
check('verification.exact_stage_order', [x['stage'] for x in ver['stages']] == ['compile','official_replay','imported_audit'])
flags = assignment('flags')
expected_commands = [[str(Path('/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean')),*flags,'-o','NinePhaseElevenPorts.olean','NinePhaseElevenPorts.lean'],['/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker','NinePhaseElevenPorts'],['/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean',*flags,'NinePhaseElevenPortsAudit.lean']]
for stage, command in zip(ver['stages'],expected_commands):
    n=stage['stage']
    check(n+'.exact_command_and_cwd', stage['command']==command and stage['cwd']==str(AUTHOR))
    check(n+'.success_without_timeout', stage['returncode']==0 and stage['timed_out'] is False and 0<stage['seconds']<60)
    check(n+'.saved_log_hash', hashlib.sha256((PACKET/stage['log']).read_bytes()).hexdigest()==stage['log_sha256'])
    check(n+'.same_object', stage['object']==ver['object'])
    check(n+'.foundation_and_dependencies', stage['foundation_sha256_after']==ver['foundation']['sha256'] and stage['dependency_objects_unchanged'] is True)
expected_compile = ''.join("'P196.Research.NinePhaseElevenPorts."+x+"' depends on axioms: [propext, Quot.sound]\n" for x in ['phase_eleven_ports_scalar','same_phase_eleven_ports'])
expected_audit = ''.join("'P196.Research.NinePhaseElevenPortsAudit."+x+"' depends on axioms: [propext, Quot.sound]\n" for x in ['literal_1','literal_2'])
check('logs.whole_compile_axiom_lines', (PACKET/'compile.log').read_text()==expected_compile)
check('logs.whole_audit_axiom_lines', (PACKET/'imported_audit.log').read_text()==expected_audit)
check('logs.empty_official_replay', (PACKET/'official_replay.log').read_bytes()==b'')
check('logs.exact_two_standard_axioms', ver['axioms']==scope['axioms']==['Quot.sound','propext'])
check('driver.resource_guards', all(x in driver for x in ['os.sched_setaffinity(0,{cpu})','resource.setrlimit(resource.RLIMIT_AS', 'resource.setrlimit(resource.RLIMIT_CPU,(60,60))','resource.setrlimit(resource.RLIMIT_STACK','process.wait(timeout=60)','os.killpg(process.pid,signal.SIGKILL)']))
check('driver.fresh_objects_and_logs', "assert not obj.exists() and not (root/'LEAN_VERIFICATION.json').exists()" in driver and "assert not path.exists()" in driver and "path.open('xb')" in driver)
check('driver.same_object_source_and_audit_guards', "assert binding(obj)==report['object']" in driver and "assert binding(root/(module+'.lean'))==report['source'] and binding(root/(module+'Audit.lean'))==report['audit']" in driver)
check('driver.did_not_execute_in_review', True, 'Only ast.parse and ast.literal_eval; no import, exec, subprocess or proof/native call of author code.')
for role,path in [('compiler','/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean'),('checker','/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker')]:
    check('local_saved_runtime.'+role,pin(Path(path).read_bytes())==ver['runtime'][role])
foundation=Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean')
check('local_saved_foundation',pin(foundation.read_bytes())==ver['foundation'])
deps=assignment('dependency_objects')
for path,sha in deps.items():
    check('local_saved_dependency.'+Path(path).name,hashlib.sha256(Path(path).read_bytes()).hexdigest()==sha)
check('carrier.exact_four_ordered_parts', [x['file'] for x in enc['parts']]==['NinePhaseElevenPorts.olean.gz.part%03d'%i for i in range(1,5)])
offset=0; chunks=[]
for x in enc['parts']:
    raw=(PACKET/x['file']).read_bytes();chunks.append(raw)
    check('carrier.'+x['file'], x['offset']==offset and pin(raw)=={k:x[k] for k in ('bytes','sha256','git_blob_sha1','mode')})
    offset+=len(raw)
gz=b''.join(chunks)
check('carrier.complete_gzip',pin(gz)==enc['gzip'] and len(gz)==offset)
obj=gzip.decompress(gz)
check('carrier.complete_raw_object',pin(obj)=={k:enc['raw'][k] for k in ('bytes','sha256','git_blob_sha1','mode')}==ver['object'])
check('carrier.local_raw_object', (AUTHOR/enc['raw']['file']).read_bytes()==obj)
check('scope.no_global_admission', ver['accepted_global_pool_change']==scope['accepted_global_pool_change']==0 and ver['full_project_endpoint_compiled'] is False and scope['full_original196_endpoint_compiled'] is False and ver['P196']==scope['P196']=='UNDECIDED')
check('scope.no_membership_claim', 'membership in this set must separately follow' in scope['precise_semantics'] and scope['fixed_index_used'] is False)
check('scope.actual_first_three_stages', scope['native_processes']==3 and scope['failed_attempts']==0 and abs(scope['total_native_seconds']-sum(x['seconds'] for x in ver['stages']))<1e-9)
enum=json.loads((PACKET/'CANDIDATE_COLUMN28_ENUMERATION.json').read_text())
check('saved_enumeration.historical_only', enum['status']=='EXPLORATORY_SAVED_DATA_NOT_A_LEAN_THEOREM', 'Authenticated saved text only; no tuple/enumeration rerun and no result derived from it.')
result={'schema':1,'status':'PASS' if all(x['passed'] for x in checks) else 'FAIL','candidate':SAVED['candidate'],'check_count':len(checks),'passed':sum(x['passed'] for x in checks),'failed':sum(not x['passed'] for x in checks),'checks':checks,'reviewer_executions':{'saved_data_checker':1,'saved_gzip_decompressions':1,'native':0,'author_driver':0,'provider_originals':0,'finite_enumerations':0,'historical_suites':0},'limitations':['Saved process evidence reviewed; no new executable invocation.','Resource settings are enforced by the saved driver; no separate measured-limit receipt is present.','Six dependency objects and compiler/checker/Foundation identities checked; no claim of complete runtime inventory restoration.','Conditional component only; original196 endpoint and global native pool unchanged.']}
REPORT.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':result['status'],'checks':result['check_count'],'failed':result['failed'],'failures':[x for x in checks if not x['passed']]}))
