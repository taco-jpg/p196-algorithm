from pathlib import Path
import difflib
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parent.parent
ROOT = ORIGINAL.parent.parent
FAILED = ROOT / 'research_cache/original_r5_73390'
SOURCE_NAME = 'ElevenFiveSixthRefinement.lean.txt'
NEW_SOURCE_NAME = 'ElevenFiveSixthRefinement.r1.lean.txt'
MODULE = 'P196.Direct196Nongrowth.ElevenFiveSixthRefinement'


def pin(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


def gitblob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def js(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()


def save(name, data):
    path = HERE / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


old_raw = (ORIGINAL / SOURCE_NAME).read_bytes()
old = old_raw.decode()
assert pin(old_raw) == {'bytes': 30322, 'sha256': '611c6195c6cb754447dbb911fafbb5b2ad10fdc95a387fcbe3621442650a7b5c'}
assert old_raw == (FAILED / 'actual-files/P196/Direct196Nongrowth/ElevenFiveSixthRefinement.lean').read_bytes()
edits = []


def replace(text, before, after, label, count=1):
    assert text.count(before) == count, (label, text.count(before), before)
    edits.append({'label': label, 'before': before, 'after': after, 'count': count})
    return text.replace(before, after)


def declaration_span(text, name):
    match = re.search(r'^(?:private )?theorem ' + re.escape(name) + r'\b', text, re.M)
    assert match, name
    following = re.search(r'\n(?:(?:private )?theorem |#print axioms |end )', text[match.end():])
    end = match.end() + following.start() if following else len(text)
    return match.start(), end


def signature(text, name):
    start, end = declaration_span(text, name)
    body = text.index(' := by', start, end)
    return text[start:body]


new = old
helpers = (HERE / 'isolated_arithmetic.lean.txt').read_text().rstrip() + '\n\n'
new = replace(new, 'private theorem four_nongrowth_scalar\n',
              helpers + 'private theorem four_nongrowth_scalar\n', 'insert_isolated_private_arithmetic')
for name, filename in [('four_nongrowth_scalar', 'four_nongrowth_scalar_body.lean.txt'),
                       ('three_growth_scalar', 'three_growth_scalar_body.lean.txt')]:
    start, end = declaration_span(new, name)
    proof_start = new.index(' := by\n', start, end) + len(' := by\n')
    before = new[proof_start:end]
    after = (HERE / filename).read_text().rstrip() + '\n'
    new = replace(new, before, after, 'factor_' + name)

start, end = declaration_span(new, 'physical_r5_sixth_refinement')
physical = new[start:end]
physical_original = physical
local_edits = []


def physical_replace(before, after, label, count=1):
    global physical
    assert physical.count(before) == count, (label, physical.count(before), before)
    physical = physical.replace(before, after)
    local_edits.append({'label': label, 'before': before, 'after': after, 'count': count})


physical_replace('  obtain ⟨gv0,gv1,gv2,gv3,gv4⟩ :=\n',
    '  obtain ⟨hH4,hH5,hG6,hG4,hG5,hV6,hV5,hW6,hW5,hL5⟩ :=\n'
    '    physical_room H G V W L hH hGH hVG hWV hLW\n'
    '  obtain ⟨gv0,gv1,gv2,gv3,gv4⟩ :=\n', 'derive_room_once')
for var, fun in [('G4', 'sub_four G'), ('G5', 'sub_five G'),
                 ('V5', 'sub_five V'), ('W5', 'sub_five W')]:
    width = var[0]
    index = int(var[1])
    physical_replace(f'  have i{var} : {width}-1-{index} = {width}-{index+1} := by omega\n',
                     f'  have i{var} : {width}-1-{index} = {width}-{index+1} := {fun}\n',
                     'subtraction_normalization_' + var)

for q, adm, step in [('g','hg','hgj'),('j','hj','hjc'),('c','hc','hcb'),('b','hb','hbf')]:
    for index in [4,5]:
        physical_replace(f'folded_carry_transition {q} G {index} (by omega)',
                         f'folded_carry_transition {q} G {index} hG{index}',
                         f'{q}_carry_{index}_room')
    physical_replace(f'next_column_no_overflow {q} G 4 (by omega)',
                     f'next_column_no_overflow {q} G 4 hG4', f'{q}_column_four_room')
    physical_replace(f'{step} 4 (by omega)', f'{step} 4 hG4', f'{q}_step_four_room')
    physical_replace(f'folded_emission_no_overflow {q} G 5 (by omega)',
                     f'folded_emission_no_overflow {q} G 5 hG5', f'{q}_emission_five_room')
    physical_replace(f'{step} 5 (by omega)', f'{step} 5 hG5', f'{q}_step_five_room')

for q, quotient, remainder, expected, base in [
        ('g',1,1,1,23), ('j',0,4,0,8), ('c',0,8,0,17), ('b',1,7,1,35)]:
    physical_replace(f'  have {q}b4 : carry {q} (G-4) = {expected} := by omega\n',
        f'  have {q}b4 : carry {q} (G-4) = {expected} :=\n'
        f'    {q}b4eq.trans (fixed_digit_band {quotient} {remainder} (carry {q} (G-5))\n'
        f'      {q}b5le (by decide)).1\n', f'{q}_back_four_fixed_band')
    physical_replace(f'  have {q}b5 : carry {q} (G-5) = {expected} := by omega\n',
        f'  have {q}b5 : carry {q} (G-5) = {expected} :=\n'
        f'    fixed_column_sum {base} {expected} (carry {q} (G-5)) {q}4\n',
        f'{q}_back_five_exact_cancellation')

physical_replace('(hg.2.2.1 5 (by omega))', '(hg.2.2.1 5 hG5)', 'g_fifth_bound_room')
physical_replace('  have faRaw := growth_sixth_identity f a G hf\n    (by omega) hf1 (hfa 5 (by omega))\n',
    '  have faRaw := growth_sixth_identity f a G hf\n    hG6 hf1 (hfa 5 hV5)\n', 'f_growth_room')
physical_replace('  have aeRaw := growth_sixth_identity a e V ha\n    (by omega) ha1 (hae 5 (by omega))\n',
    '  have aeRaw := growth_sixth_identity a e V ha\n    hV6 ha1 (hae 5 hW5)\n', 'a_growth_room')
physical_replace('  have euRaw := growth_sixth_identity e u W he\n    (by omega) he1 (heu 5 (by omega))\n',
    '  have euRaw := growth_sixth_identity e u W he\n    hW6 he1 (heu 5 hL5)\n', 'e_growth_room')
for q,width,digit,quotient,remainder in [('f','G',16,1,6),('a','V',12,1,2),('e','W',3,0,3)]:
    physical_replace(f'  have {q}Mod : ({digit}+carry {q} ({width}-5))%10 =\n'
                     f'      {remainder}+carry {q} ({width}-5) := by omega\n',
                     f'  have {q}Mod : ({digit}+carry {q} ({width}-5))%10 =\n'
                     f'      {remainder}+carry {q} ({width}-5) :=\n'
                     f'    (fixed_digit_band {quotient} {remainder} (carry {q} ({width}-5))\n'
                     f'      {q}b5le (by decide)).2\n', f'{q}_delay_digit_fixed_band')
    physical_replace(f'folded_carry_transition {q} {width} 5 (by omega)',
                     f'folded_carry_transition {q} {width} 5 h{width}5',
                     f'{q}_back_five_room')
for name,line in [
    ('fa','  have fa : a 5 = (f 5+1)%10 + 6 + carry f (G-5) := by omega\n'),
    ('ae','  have ae : e 5 = (a 5+1)%10 + 2 + carry a (V-5) := by omega\n'),
    ('eu','  have eu : u 5 = e 5%10 + 3 + carry e (W-5) := by omega\n')]:
    physical_replace(line,line.replace('by omega\n', 'by\n    simpa only [Nat.add_assoc] using '+name+'Raw\n'),
                     name+'_association_only')
physical_replace('(hf.2.2.1 5 (by omega))', '(hf.2.2.1 5 hG5)', 'f_fifth_bound_room')
physical_replace('carry_bounded h H hh.2.2.1 4 (by omega)',
                 'carry_bounded h H hh.2.2.1 4 (Nat.le_of_lt hH4)', 'oldest_low_carry_room')
physical_replace('folded_carry_transition h H 5 (by omega)',
                 'folded_carry_transition h H 5 hH5', 'oldest_back_carry_room')
physical_replace('show H-1-5 = H-6 by omega', 'sub_five H', 'oldest_subtraction_normalization')
physical_replace('(hhg 5 (by omega))', '(hhg 5 hG5)', 'oldest_step_room')
physical_replace('(hh.2.2.1 5 (by omega))', '(hh.2.2.1 5 hH5)', 'oldest_fifth_bound_room')
before = '''  have largeCurrent : 9 ≤ u 5 → g 5 = 11 ∧ (h 5 = 5 ∨ h 5 = 14) := by
    intro hu9
    have hg11 : g 5 = 11 := by
      rcases gSet with hg10 | hg11
      · have hsmall := fSmallUpper (gTenSmall hg10)
        omega
      · exact hg11
    exact ⟨hg11,gElevenH hg11⟩
'''
after = '''  have largeCurrent : 9 ≤ u 5 → g 5 = 11 ∧ (h 5 = 5 ∨ h 5 = 14) := by
    intro hu9
    exact large_current_scalar (g 5) (h 5) (u 5) gSet
      (fun hg10 => fSmallUpper (gTenSmall hg10)) gElevenH hu9
'''
physical_replace(before,after,'isolate_final_large_current_arithmetic')
assert 'omega' not in physical
new = replace(new,physical_original,physical,'replace_physical_proof_with_isolated_calls')

start, end = declaration_span(new, 'actual196_r5_sixth_refinement')
actual = new[start:end]
actual_original = actual
actual_edits = []


def actual_replace(before, after, label):
    global actual
    assert actual.count(before) == 1, (label, actual.count(before), before)
    actual = actual.replace(before,after,1)
    actual_edits.append({'label':label,'before':before,'after':after,'count':1})


actual_replace('  have ht19 : 19 ≤ t := by omega\n',
    '  have ht19 : 19 ≤ t := age_from_width t L N hL13 hLN hhi\n'
    '  obtain ⟨ht8,ht7,ht6,ht5,ht4,ht3,ht2,ht1⟩ := predecessor_times t ht19\n',
    'isolate_actual_age_and_time_arithmetic')
actual_replace('    have hf16 := hfHigh.1\n    exact False.elim (by omega)\n',
    '    have hf16 := hfHigh.1\n'
    '    exact False.elim ((by decide : (7 : Nat) ≠ 16) (hf7.symm.trans hf16))\n',
    'exact_low_high_prefix_contradiction')
for before,after,label in [
    ('    have hCG : C = G := by omega\n', '    have hCG : C = G := hJC.symm.trans hJG\n', 'same_CG_transitivity'),
    ('    have hBG : B = G := by omega\n', '    have hBG : B = G := hBC.trans hCG\n', 'same_BG_transitivity'),
    ('    have hUG : U = G := by omega\n', '    have hUG : U = G := hUB.trans hBG\n', 'same_UG_transitivity'),
    ('    have hVG : V = G+1 := by omega\n', '    have hVG : V = G+1 := hVU.trans (congrArg (fun n : Nat => n+1) hUG)\n', 'same_VG_congruence'),
    ('        exact False.elim (by omega)\n', '        exact False.elim ((by decide : (6 : Nat) ≠ 8) (hc6.symm.trans hc8))\n', 'exact_c_six_eight_contradiction'),
]: actual_replace(before,after,label)
for k in range(8,0,-1):
    rhs = f't-{k-1}' if k > 1 else 't'
    actual_replace(f'show t-{k}+1 = {rhs} by omega', f'ht{k}', 'same_time_shift_' + str(k))
actual_replace('      (by omega) hGH hVG hWV hLW\n',
               '      (Nat.le_trans (by decide : 6 ≤ 9) hH9) hGH hVG hWV hLW\n',
               'actual_oldest_room_by_transitivity')
assert 'omega' not in actual
new = replace(new,actual_original,actual,'replace_actual_arithmetic_with_isolated_calls')

reverse = new
for edit in reversed(edits):
    assert reverse.count(edit['after']) == edit['count'], edit['label']
    reverse = reverse.replace(edit['after'],edit['before'])
assert reverse == old
save(NEW_SOURCE_NAME,new.encode())
save('SOURCE.diff',''.join(difflib.unified_diff(old.splitlines(keepends=True),new.splitlines(keepends=True),
    fromfile='original_ac9b/ElevenFiveSixthRefinement.lean',tofile=NEW_SOURCE_NAME)).encode())

for name in ['ENDPOINTS.json','ImportedAudit.lean.txt']:
    save(name,(ORIGINAL/name).read_bytes())
metadata=json.loads((HERE/'ENDPOINTS.json').read_text())
audit=(HERE/'ImportedAudit.lean.txt').read_bytes()
regenerated=(metadata['audit_header']+'\n'.join(metadata['type_examples'])+'\n'+
             ''.join('#print axioms '+n+'\n' for n in metadata['endpoints'])).encode()
assert regenerated==audit
assert pin(audit)=={'bytes':13207,'sha256':'946309d15ac8e445588a93cd726c59be4ad26b8aae2eaa245f32e59bf014ac02'}
public_names=re.findall(r'^theorem (\w+)',new,re.M)
assert public_names==['physical_r5_sixth_refinement','actual196_r5_sixth_refinement']
assert all(signature(new,n)==signature(old,n) for n in public_names)
preserved_private=['next_agrees','five_coordinates','oldest_growth_scalar','growth_sixth_identity',
                   'checked_oldest_fifth','checked_r5_high_quadruple']
for name in preserved_private:
    a,b=declaration_span(old,name);c,d=declaration_span(new,name)
    assert old[a:b]==new[c:d],name
for name in ['four_nongrowth_scalar','three_growth_scalar']:
    assert signature(old,name)==signature(new,name),name
assert re.findall(r'^import (\S+)',new,re.M)==re.findall(r'^import (\S+)',old,re.M)
assert re.findall(r'^set_option .+$',new,re.M)==re.findall(r'^set_option .+$',old,re.M)
assert re.findall(r'^#print axioms .+$',new,re.M)==re.findall(r'^#print axioms .+$',old,re.M)
assert not re.search(r'\b(sorry|admit|native_decide|run_tac|unsafe|by_contra)\b',new)
assert not re.search(r'^\s*axiom\b',new,re.M)
assert actual[actual.index('    refine ⟨hparent'):]==actual_original[actual_original.index('    refine ⟨hparent'):]
assert physical[physical.index('  exact ⟨gl5'):]==physical_original[physical_original.index('  exact ⟨gl5'):]

ledger_raw=(FAILED/'original_intake_ledger.json').read_bytes();ledger=json.loads(ledger_raw)
preserved_failure={}
for path,expected in ledger['original_raw_pins'].items():
    data=(FAILED/path).read_bytes()
    assert pin(data)=={k:expected[k] for k in ['bytes','sha256']}
    assert gitblob(data)==expected['gitblob']
    save('original_failure/'+path,data)
    preserved_failure[path]={**pin(data),'gitblob':gitblob(data)}
assert len(preserved_failure)==11
save('original_failure/original_intake_ledger.json',ledger_raw)
for name in ['FAILURE_FILES.json','LOCAL_CUSTODY.json']:
    save('original_failure/'+name,(FAILED/name).read_bytes())
for name in ['PROVENANCE.json','verification_source_review.json','source-static-checks.json']:
    save('history/'+name,(ORIGINAL/name).read_bytes())
compile=json.loads((FAILED/'modules/00-ElevenFiveSixthRefinement/evidence/compile.json').read_text())
assert compile['exit_code']==124 and compile['status']=='TIMEOUT'
assert compile['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
assert (FAILED/'modules/00-ElevenFiveSixthRefinement/evidence/compile.log').read_bytes()==b''

stats={
    'original_physical_omega_sites':physical_original.count('omega'),
    'revised_physical_omega_sites':physical.count('omega'),
    'original_actual_omega_sites':actual_original.count('omega'),
    'revised_actual_omega_sites':actual.count('omega'),
    'new_private_lemmas':re.findall(r'^private theorem (\w+)',helpers,re.M),
    'preserved_private_declarations':preserved_private,
    'factored_private_signatures_unchanged':['four_nongrowth_scalar','three_growth_scalar'],
}
checks={
    'status':'PASS_STATIC_STRUCTURAL_R5_PROOF_ISOLATION_FULL2_NO_NATIVE',
    'source':pin(new.encode()),'original_source':pin(old_raw),'audit':pin(audit),
    'metadata':pin((HERE/'ENDPOINTS.json').read_bytes()),
    'checks':{
        'exact_reversal_to_actual_timed_out_source':True,
        'both_public_signatures_byte_exact':True,
        'full2_expanded_audit_byte_exact_regeneration':True,
        'complete_same_55_clause_history_unchanged':True,
        'public_physical_output_tuple_unchanged':True,
        'public_actual_final_witness_tuple_unchanged':True,
        'six_prior_private_declarations_byte_exact':True,
        'two_factored_private_signatures_byte_exact':True,
        'same_two_accepted_imports':True,
        'all_source_options_unchanged':True,
        'no_broad_context_omega_in_public_proofs':True,
        'eleven_actual_timeout_files_preserved_exact':True,
        'empty_log_preserved_and_no_location_inferred':True,
        'no_holes_new_axioms_or_native_tactics':True,
    },
    'structure':stats,
    'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,
    'ref_mutations':0,'native_acceptance':False,
}
save('STATIC_CHECKS.json',js(checks))
provenance={
    'status':'SOURCE_ONLY_STRUCTURAL_OPTIMIZATION_PENDING_INDEPENDENT_REVIEW',
    'module':MODULE,'original_source_owner':ledger['original_source_owner'],
    'original_candidate':ledger['original_candidate'],'actual_timeout':ledger['actual_failure'],
    'original_accounting':ledger['actual_accounting'],
    'original_timeout_seconds':compile['seconds'],'original_log_bytes':0,
    'timeout_location':'UNKNOWN_EMPTY_LOG',
    'source':{'path':NEW_SOURCE_NAME,**pin(new.encode())},
    'audit':{'path':'ImportedAudit.lean.txt',**pin(audit)},
    'optimization_argument':{'path':'ARGUMENT.md',**pin((HERE/'ARGUMENT.md').read_bytes())},
    'proof_structure':stats,
    'whole_source_reverse_recipe':edits,
    'physical_detailed_recipe':local_edits,
    'actual_detailed_recipe':actual_edits,
    'preserved_original_failure_files':preserved_failure,
    'resource_caps_unchanged':compile['limits'],
    'runtime_change':False,'native_guard_change':False,
    'public_type_change':False,'audit_change':False,'table_change':False,
    'new_public_premises':False,'new_discovery_work':False,
    'performance_claim':'Unmeasured. The actual timeout identifies no declaration; this revision bounds arithmetic contexts structurally and requires a separately authorized original native gate.',
    'native_executions':0,'compiler_or_kernel_executions':0,
    'new_inverse_queries':0,'new_orbit_evaluations':0,'ref_mutations':0,'remote_requests':0,
    'native_acceptance':False,
}
save('PROVENANCE_R1.json',js(provenance))
freeze={'status':checks['status'],'directory':str(HERE),
        'files':{str(p.relative_to(HERE)):pin(p.read_bytes()) for p in sorted(HERE.rglob('*'))
                 if p.is_file() and p.name!='FREEZE.json'},
        'native_acceptance':False}
save('FREEZE.json',js(freeze))
print(json.dumps({'status':checks['status'],'source':pin(new.encode()),'audit':pin(audit),
                  'structure':stats,'files':len(freeze['files'])},indent=2))
