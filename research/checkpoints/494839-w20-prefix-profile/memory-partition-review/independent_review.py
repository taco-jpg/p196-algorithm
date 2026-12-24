from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/dev/shm/p196_494839_prefix_window')
OLD = ROOT / 'P196/W20ScalarT240/PrefixWindow45.lean'
NEW = ROOT / 'memory_partition/P196/W20ScalarT240/PrefixWindow45.lean'
old_bytes, new_bytes = OLD.read_bytes(), NEW.read_bytes()
old, new = old_bytes.decode(), new_bytes.decode()
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(old_bytes) == '5684a5c76d087e05b0360558995ef7513fd30d336543d925d82843249084ab9c'
assert sha(new_bytes) == '3c80d653b7de6391fc85e395b9c56c25c4807584fb584276161e798a77097d12'
groups = ['checked45_4','checked45_9','checked46_9','checked47_13','checked48_7']

def block(text, name):
    start = text.index('private theorem ' + name + ' :')
    end = text.index('\n\n', start)
    return text[start:end]

def compact(text):
    return ' '.join(text.split())

old_start = old.index('private theorem checked45_4 :')
new_start = new.index('private theorem checked45_4_a00 :')
old_end = old.index('private theorem checked49_10 :')
new_end = new.index('private theorem checked49_10 :')
assert old[:old_start] == new[:new_start]
assert old[old_end:] == new[new_end:]
group_checks, allowed_blocks = [], []
for group in groups:
    original = block(old, group)
    original_statement, original_proof = original.split(':= by', 1)
    assert original_proof.strip() == 'decide +kernel'
    wrapper = block(new, group)
    wrapper_statement, wrapper_proof = wrapper.split(':= by', 1)
    assert wrapper_statement == original_statement
    cases = []
    for value in range(19):
        name = f'{group}_a{value:02d}'
        specialized = block(new, name)
        statement, proof = specialized.split(':= by', 1)
        expected = original_statement.replace('private theorem ' + group + ' :',
            'private theorem ' + name + ' :').replace('∀ a b d : Fin 19',
            '∀ b d : Fin 19').replace('a.val', str(value))
        assert compact(statement) == compact(expected), name
        assert proof.strip() == 'decide +kernel', name
        allowed_blocks.append(specialized)
        cases.append({'name':name,'fixed_a':value,'remaining_bounds':[19,19,2]})
    expected_lines = [f'refine Fin.cases {group}_a{value:02d} ?_' for value in range(19)]
    expected_lines += ['intro a','exact Fin.elim0 a']
    assert [line.strip() for line in wrapper_proof.strip().splitlines()] == expected_lines
    allowed_blocks.append(wrapper)
    group_checks.append({'original_theorem':group,'statement_byte_identical':True,
        'ordered_complete_case_values':list(range(19)),'cases':cases,
        'terminal_goal':'forall a : Fin 0, remaining motive; discharged by Fin.elim0 a'})
assert new[new_start:new_end] == '\n\n'.join(allowed_blocks) + '\n\n'
old_tables = dict(re.findall(r'^def (domain\d+|triples45) : List \(List Nat\) := (.*)$',old,re.M))
new_tables = dict(re.findall(r'^def (domain\d+|triples45) : List \(List Nat\) := (.*)$',new,re.M))
assert old_tables == new_tables
public = re.findall(r'^theorem (\S+)',old,re.M)
assert public == re.findall(r'^theorem (\S+)',new,re.M)
assert OLD.read_bytes() == old_bytes and NEW.read_bytes() == new_bytes

review = {
  'status':'PASS_SOURCE_ONLY_EQUIVALENCE_REVIEW',
  'original':{'path':str(OLD),'sha256':sha(old_bytes)},
  'reviewed':{'path':str(NEW),'sha256':sha(new_bytes)},
  'unchanged':{'prefix_bytes':len(old[:old_start].encode()),'suffix_bytes':len(old[old_end:].encode()),
    'all_tables_byte_identical':True,'table_names':list(old_tables),
    'all_public_statements_and_proof_bodies_byte_identical':True,'public_theorems':public,
    'imports_options_helpers_unchanged':True,'original_file_unchanged':True},
  'partitions':group_checks,
  'sizes':{'replaced_decide_declarations':5,'new_decide_declarations':95,
    'old_combinations_per_declaration':19**3*2,'new_combinations_per_declaration':19**2*2,
    'combined_assignment_coverage_unchanged':5*19**3*2},
  'fin_cases_api':{
    'source':'Lean4.19.0 Init/Data/Fin/Lemmas.lean',
    'signature':'Fin.cases {motive : Fin (n + 1) -> Sort u} (zero : motive 0) (succ : forall i : Fin n, motive i.succ) : forall i : Fin (n + 1), motive i',
    'assessment':'No concrete elaboration mismatch found. Each unintroduced universal goal is the return type of Fin.cases. Each nested zero case is definitionally the next Nat literal through Fin.succ.val. After19 cases the residual domain is Fin0, discharged by Fin.elim0.',
    'succ_source':'Lean4.19.0 Init/Data/Fin/Basic.lean: Fin.succ <i,h> = <i+1,...>',
    'elaboration_verified':False},
  'resource_scope':'Each kernel decide obligation has19 times fewer coefficient/carry assignments. Total mathematical coverage is unchanged. No successful memory bound or gate verdict follows from this source review.',
  'no_build':True,'no_kernel_replay':True,'no_predicate_evaluation_or_enumeration':True,
  'no_Lean_source_mutation':True,'no_mathematical_verdict':True
}
target = ROOT / 'memory_partition/INDEPENDENT_REVIEW.json'
target.write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'status':review['status'],'reviewed_sha256':sha(new_bytes),
    'groups':len(groups),'case_proofs':95,'tables_unchanged':len(old_tables),
    'public_theorems_unchanged':len(public),'receipt':str(target)}))
