from pathlib import Path
import ast, difflib, hashlib, json, shutil

R = Path('/workspace/scratch/4b38b451f007')
BASE = R / 'nonfull_b_fourteenth_control_continuation_v4'
GATE, CI = BASE / 'gate', BASE / 'ci'
ACTUAL = R / 'nonfull_b_fourteenth_selective_run51693959393'
FROZEN = ACTUAL / 'evidence/frozen_packet'
sha = lambda data: hashlib.sha256(data).hexdigest()
def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')

CI.mkdir(parents=True, exist_ok=True)
assert not (GATE / 'pins.json').exists(), 'preserve earlier preparation attempts'
original = json.loads((ACTUAL / 'evidence/pins.json').read_text())
accepted = json.loads((ACTUAL / 'accepted_tuples.json').read_text())
assert len(accepted['modules']) == 3
p = json.loads(json.dumps(original))
for name, identity in original['prepared_files'].items():
    raw = (FROZEN / name).read_bytes(); assert sha(raw) == identity
    dest = GATE / name; dest.parent.mkdir(parents=True, exist_ok=True); dest.write_bytes(raw)
p['modules'] = p['modules'][3:]
p['module_count'] = 18
p['schema'] = 'p196-r13-fourteenth-control-continuation-v4'
p['workflow_file'] = 'serotine13-fourteenth-control-continuation.yml'
p['prior_source_checkpoint'] = '273116dbf2629efe1aa576d544d54a822eb23e1b'
p['preparation_hold'] = True
p['accepted_fourteenth_prefix_artifact'] = accepted['artifact_pin']
p['accepted_fourteenth_prefix_modules'] = []
for row, verified in zip(original['modules'][:3], accepted['modules']):
    assert row['module'] == verified['module']
    item = {key:row[key] for key in ['module','source_file','source_sha256','source_bytes',
        'imports','audit_file','audit_bytes','audit_sha256','audited_endpoints']}
    item.update({key:verified[key] for key in ['module_status','object_bytes','object_sha256',
        'object_file_in_artifact','source_file_in_artifact']})
    p['accepted_fourteenth_prefix_modules'].append(item)
p['scope'] = dict(new_modules=18,new_public_endpoints=35,full_type_imported_examples=35,
    accepted_p196_modules=93,accepted_research_modules=68,accepted_phase_original_modules=7,
    accepted_sharp_guard_modules=1,accepted_fourteenth_prefix_modules=3,
    accepted_native_stages_repeated=0,fresh_mathematical_compilations=18,fresh_official_replays=18,
    fresh_imported_audits=18,fresh_native_processes=54,p196_proved_or_disproved=False)
prior = dict(files={}, source_repairs={}, original_aggregate_status='FAILED',
    original_accepted_modules=3, original_accepted_endpoints=8, original_native_processes=8)
before = '  simp only [initial14,clock14,List.map_cons,List.map_nil,\n    controlPorts1,controlPorts2,controlPorts3,controlPorts4,\n    PhysicalStep,Transition] <;> decide +kernel'
after = '  simp [initial14,clock14,List.map_cons,List.map_nil,\n    controlPorts1,controlPorts2,controlPorts3,controlPorts4,\n    PhysicalStep,Transition,initial,nextState,emit]'
repairs = {
    'P196Research13.BFourteenthNongrowthPrefixControl':
      ('p196_fourteenth_nongrowth_control_proof_repair/BFourteenthNongrowthPrefixControl.lean.txt','observed_actual_compile_failure'),
    'P196Research13.BFourteenthComplementaryGrowthPrefix':
      ('p196_fourteenth_closed_transition_repairs_v1/BFourteenthComplementaryGrowthPrefix.lean.txt','preventive_exact_pattern_unrun')}
artifact_names = ['receipt.json','pins.json','frozen_packet/runner.py',
    'logs/03_P196Research13.BFourteenthNongrowthPrefixControl_compile.log']
for row in p['modules']:
    if row['module'] in repairs:
        path, classification = repairs[row['module']]
        old = (GATE / row['source_file']).read_bytes(); new = (R / path).read_bytes()
        assert old.decode().count(before) == 1 and new == old.decode().replace(before,after,1).encode()
        prior['source_repairs'][row['module']] = dict(classification=classification,
            original_source_sha256=sha(old),repaired_source_sha256=sha(new),before=before,after=after)
        (GATE / row['source_file']).write_bytes(new)
        row.update(source_bytes=len(new),source_sha256=sha(new))
        artifact_names.append('frozen_packet/' + row['source_file'])
for name in artifact_names:
    raw = (ACTUAL / 'evidence' / name).read_bytes()
    relative = 'prior_control_failure/' + name
    dest = GATE / relative; dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
    prior['files'][name] = dict(path=relative,bytes=len(raw),sha256=sha(raw))
p['prior_control_failure'] = prior

s = (FROZEN / 'runner.py').read_text()
def replace(a,b):
    global s
    assert s.count(a) == 1, a
    s = s.replace(a,b,1)
replace('from prior_compile_replay import PriorCompileReplay, PARTIAL_MODULE',
        'from accepted_fourteenth_prefixes import AcceptedFourteenthPrefixes, ACCEPTED_PREFIX_MODULES')
replace('AcceptedPhase, PriorCompileReplay):','AcceptedPhase, AcceptedFourteenthPrefixes):')
replace("            'partial_compilations_reused': 0, 'partial_replays_reused': 0,\n",'')
replace("'p196-r13-fourteenth-audit-continuation-v3'","'p196-r13-fourteenth-control-continuation-v4'")
replace("'serotine13-fourteenth-audit-continuation.yml'","'serotine13-fourteenth-control-continuation.yml'")
replace('        self.check_prior_compile_replay()','        self.check_prior_control_failure()')
replace("            expected_mode = 'reuse_prior_compile_replay' if module == PARTIAL_MODULE else 'fresh_compile'\n            require(row['compile_mode'] == expected_mode, 'one audit-only target and twenty fresh targets')",
        "            require(row['compile_mode'] == 'fresh_compile', 'only eighteen still-pending mathematical targets')")
start = s.index('MODULES = '); end = s.index('\nALLOWED =',start)
s = s[:start] + 'MODULES = ' + repr([r['module'] for r in p['modules']]) + '\nNAMESPACES = ' + repr({r['module']:r['namespace'] for r in p['modules']}) + s[end:]
s = s.replace("self.p['module_count'] == 21", "self.p['module_count'] == 18")
s = s.replace('len(audited) == 43','len(audited) == 35')
s = s.replace('candidate_module_count=21, audited_declaration_count=43','candidate_module_count=18, audited_declaration_count=35')
replace("        accepted_names = [row['module'] for row in deps + research + phase + [guard]]",
        "        prefix = self.p['accepted_fourteenth_prefix_modules']\n        require([r['module'] for r in prefix] == ACCEPTED_PREFIX_MODULES, 'three accepted fourteenth interfaces')\n        accepted_names = [row['module'] for row in deps + research + phase + [guard] + prefix]")
s = s.replace('len(set(accepted_names)) == 169','len(set(accepted_names)) == 172')
replace('        for row in research + phase + [guard]:','        for row in research + phase + [guard] + prefix:')
replace("accepted_sharp_guard_dependency_count=1, preparation_hold=", "accepted_sharp_guard_dependency_count=1, accepted_fourteenth_prefix_dependency_count=3, preparation_hold=")
replace('            gate.restore_prior_compile_replay()','            gate.restore_accepted_fourteenth_prefixes()')

def method_span(text,name):
    t=ast.parse(text)
    n=next(n for n in ast.walk(t) if isinstance(n,ast.FunctionDef) and n.name==name)
    lines=text.splitlines(keepends=True)
    return sum(map(len,lines[:n.lineno-1])),sum(map(len,lines[:n.end_lineno]))
old_full = (R / 'nonfull_b_fourteenth_following_provenance_v2/gate/runner.py').read_text()
a,b = method_span(old_full,'verify_candidates'); fresh = old_full[a:b]
fresh = fresh.replace("['proof_module_compilations'] == 21", "['proof_module_compilations'] == 18")
fresh = fresh.replace("['mathematical_module_replays'] == 21", "['mathematical_module_replays'] == 18")
fresh = fresh.replace("['imported_audit_compilations'] == 21", "['imported_audit_compilations'] == 18")
fresh = fresh.replace("['native_processes_started'] == 63, 'all63 new native stages completed'", "['native_processes_started'] == 54, 'all54 still-pending native stages completed'")
fresh = fresh.replace("+ [self.p['accepted_sharp_guard_module']]", "+ [self.p['accepted_sharp_guard_module']] + self.p['accepted_fourteenth_prefix_modules']")
fresh = fresh.replace('all76 accepted research, phase and guard objects unchanged','all79 accepted research, phase, guard and fourteenth objects unchanged')
a,b = method_span(s,'verify_candidates');s=s[:a]+fresh+s[b:]
s=s.replace('twenty-one new','eighteen remaining').replace('twenty-one-module','eighteen-module')
s=s.replace('exact43 public endpoints across eighteen remaining modules','exact35 public endpoints across eighteen remaining modules')
s=s.replace('68 research,7 phase and1 guard imports','68 research,7 phase,1 guard and3 accepted fourteenth imports')
s=s.replace('disjoint93 P196,68 research,7 phase and1 guard prerequisites','disjoint93 P196,68 research,7 phase,1 guard and3 accepted fourteenth prerequisites')
s=s.replace('module subresults are reused. The first target reuses its passed compile/replay\nand receives a corrected imported audit; twenty other targets receive all three stages.',
    'module subresults are reused. Three completed fourteenth interfaces are restored\nby exact identity; eighteen remaining targets receive all three native stages.')
ast.parse(s)
(GATE/'runner.py').write_text(s)
(CI/'runner.diff').write_text(''.join(difflib.unified_diff((FROZEN/'runner.py').read_text().splitlines(keepends=True),s.splitlines(keepends=True),fromfile='actual_selective_v3',tofile='remaining18_v4')))
p['prepared_files']={f.relative_to(GATE).as_posix():sha(f.read_bytes()) for f in sorted(GATE.rglob('*'))
    if f.is_file() and f.relative_to(GATE).as_posix()!='pins.json' and '__pycache__' not in f.parts}
save(GATE/'pins.json',p)
for folder,label in [('p196_fourteenth_nongrowth_control_proof_repair','observed'),
                     ('p196_fourteenth_closed_transition_repairs_v1','preventive')]:
    for file in (R/folder).glob('*'):
        if file.is_file() and file.suffix in ['.json','.py','.diff','.md']:
            shutil.copyfile(file,CI/(label+'_'+file.name))
for file in ACTUAL.glob('root*review*'):
    if file.is_file():shutil.copyfile(file,CI/('original_'+file.name))
for name in ['accepted_tuples.json','evidence_review.json','publication_readback.json']:
    shutil.copyfile(ACTUAL/name,CI/('original_'+name))
save(CI/'source_delta_receipt.json',dict(status='HELD_REMAINING18_CONTROLLER_PREPARED',
    modules=18,endpoints=35,expected_fresh_native_processes=54,accepted_prior_interfaces=3,
    accepted_closure=[93,68,7,1,3],unchanged_existing_helpers=4,
    runner_sha256=sha(s.encode()),helper_sha256=sha((GATE/'accepted_fourteenth_prefixes.py').read_bytes()),
    pins_sha256=sha((GATE/'pins.json').read_bytes()),prepared_files=len(p['prepared_files']),native_processes=0,ref_mutations=0))
print((CI/'source_delta_receipt.json').read_text())
