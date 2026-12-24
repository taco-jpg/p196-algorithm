#!/usr/bin/env python3
"""Prepare the isolated native018 proof-body repair; run no native tools."""
from pathlib import Path
import argparse
import ast
import difflib
import hashlib
import json
import re
import subprocess
import sys

MODROOT = 'P196.FoldedDFAMonitor.Native22Refutation'
HELPER = MODROOT + '.SavedRupClausePermutationTransport'
COMBINED = MODROOT + '.SavedRupRemaining19848_19909'
OLD_SOURCE = 'f19f53de51cd5ba934234cc0dfb975c09b380b5e2f06bcb6fe0f3fcee4bac499'
OLD_PLAN = '211b7514c5bce15ecb453a8208ef027c2044b7b69166d4a235ccccd30550b389'
RUNNER = '741973f699698796d727a7ea3b321fb201d8409d8ccd905f95a3af2f4321fef2'
EVIDENCE = '922e6512dcde592daf4591bd4c23fca6b38ede51906e06db832ed6d5474ab660'
PLANS = ['generation_internal_split.json', 'generation_literal.json',
         'generation_external19600_19665.json', 'generation_permutation.json']
SCRIPTS = ['donor_direct.py', 'generate_sources.py', 'generate_transports.py',
           'generate_split_transports.py', 'generate_permutation_transports.py', 'combine_pending.py']
HELPER_OLD = '    rw [clause_eval_of_perm a (List.mergeSort_perm c _), ih]\n'
HELPER_NEW = '    unfold sortedClause\n' + HELPER_OLD
PROOF_EMITTER = '''
def permutation_proof_lines(step, representative):
 # Expose concrete lists, then use the sort equations before kernel decision.
 names=['sortedFormula','sortedClause','CNF.relabel','CNF.Clause.relabel',
        'negUnits','rename','localFormula','savedHints','savedLearned']
 names += [f'hint{i:03d}' for i in range(len(step['hint_clauses']))]
 rep='SavedStep19853Direct.'
 names += [rep+x for x in ['localFormula','savedHints','savedLearned']]
 names += [rep+f'hint{i:03d}' for i in range(len(representative['hint_clauses']))]
 names += ['List.mergeSort','List.merge']
 groups=[names[i:i+3] for i in range(0,len(names),3)]
 return [('  simp [' if i==0 else '    ')+', '.join(group)+
         ('] <;> decide +kernel' if i==len(groups)-1 else ',')
         for i,group in enumerate(groups)]

'''

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def relative_source(module):
    return 'lean/' + module.replace('.', '/') + '.lean'

def signatures(raw):
    return [m.group(0) for m in re.finditer(rb'(?ms)^theorem\s+\w+\b.*?:=', raw)]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path, default=Path('/tmp/serotine31-native-bundle'))
    parser.add_argument('--failure-root', type=Path, default=Path('/workspace/scratch/e102c19e4b8e/native018_attempt001_evidence'))
    parser.add_argument('--output-root', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    source, failure, out = args.source_root.resolve(), args.failure_root.resolve(), args.output_root.resolve()
    history, current = out/'history/f19', out/'current'
    assert out != source and not source.is_relative_to(out)

    def put(path, raw):
        assert path.is_relative_to(out)
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.exists():
            assert path.read_bytes() == raw, 'Refusing changed-file overwrite: ' + str(path)
        else:
            path.write_bytes(raw)

    def dump(path, value):
        put(path, (json.dumps(value, indent=2)+'\n').encode())

    def copy(src, dst):
        put(dst, src.read_bytes())

    def diff(rel, old, new):
        raw = ''.join(difflib.unified_diff(old.decode().splitlines(True), new.decode().splitlines(True),
                                         fromfile='f19/'+rel, tofile='repair/'+rel)).encode()
        put(out/'diffs'/(rel.replace('/', '__')+'.patch'), raw)

    combined_rel, helper_rel = relative_source(COMBINED), relative_source(HELPER)
    original = (source/combined_rel).read_bytes()
    assert sha(original) == OLD_SOURCE
    assert sha((source/'verification_plan.json').read_bytes()) == OLD_PLAN
    assert sha((source/'verify_bundle.py').read_bytes()) == RUNNER
    assert sha((failure/'evidence_index.json').read_bytes()) == EVIDENCE
    evidence = json.loads((failure/'evidence_index.json').read_bytes())
    for row in evidence['files']:
        raw = (failure/row['path']).read_bytes()
        assert sha(raw) == row['sha256'] and len(raw) == row['bytes']
        put(out/'history/attempt001'/row['path'], raw)
    copy(failure/'evidence_index.json', out/'history/attempt001/evidence_index.json')

    originals = []
    for name in PLANS:
        raw = (source/'data'/name).read_bytes()
        put(history/'data'/name, raw)
        originals += json.loads(raw)['modules']
        if name != 'generation_permutation.json':
            put(current/'data'/name, raw)
    assert len(originals) == 65 and len({m['module'] for m in originals}) == 65
    for module in originals:
        raw = (source/module['path']).read_bytes()
        assert sha(raw) == module['source_sha256']
        put(history/module['path'], raw)
        if module['module'] != HELPER and module['saved_actions'] not in [[s] for s in range(19898,19910)]:
            put(current/module['path'], raw)
    extras = [combined_rel, 'verification_plan.json', 'body_equality_report.json', 'verify_bundle.py',
              'data/generation_remaining_combined.json', 'data/remaining_combined_body_equality.json',
              'data/generation_permutation_helper.json', 'data/source_plan_union.json',
              'data/execution_plan_union.json', 'data/saved_batch.json',
              'reviews/independent_input_shape_audit.json', 'publication/aggregate_acceptance.py',
              'logs/SavedRupRemaining19848_19909/compile.json',
              'logs/SavedRupRemaining19848_19909/compile.log']
    for rel in extras:
        copy(source/rel, history/rel)
    for name in SCRIPTS:
        copy(source/name, history/name)
        if name != 'generate_permutation_transports.py':
            copy(source/name, current/name)
    for rel in ['reviews/independent_input_shape_audit.json', 'data/saved_batch.json']:
        copy(source/rel, current/rel)
    copy(source/'verify_bundle.py', current/'verify_bundle.py')
    helper_old = (history/helper_rel).read_bytes()
    assert helper_old.count(HELPER_OLD.encode()) == 1
    helper_new = helper_old.replace(HELPER_OLD.encode(), HELPER_NEW.encode(), 1)
    put(current/helper_rel, helper_new)

    generator_old = (history/'generate_permutation_transports.py').read_text()
    old_line = "'  decide +kernel','',"
    new_line = "*permutation_proof_lines(steps[sid],steps[19853]),'',"
    assert generator_old.count(old_line) == 1 and generator_old.count('\ndef main():') == 1
    generator_new = generator_old.replace('\ndef main():', PROOF_EMITTER+'def main():', 1).replace(old_line,new_line,1)
    put(current/'generate_permutation_transports.py', generator_new.encode())
    subprocess.run([sys.executable, '-B', str(current/'generate_permutation_transports.py')], check=True)
    subprocess.run([sys.executable, '-B', str(current/'combine_pending.py'),
                    '--source-root', str(current), '--output-root', str(current)], check=True)
    for old_name, new_name in [('verification_plan.json','generation_remaining_combined.json'),
                              ('body_equality_report.json','remaining_combined_body_equality.json')]:
        copy(current/old_name,current/'data'/new_name)

    revised = (current/combined_rel).read_bytes()
    old_plan = json.loads((history/'verification_plan.json').read_bytes())
    new_plan = json.loads((current/'verification_plan.json').read_bytes())
    a, b = old_plan['modules'][0], new_plan['modules'][0]
    for key in ['module','path','kind','saved_actions','representative_saved_ids','endpoints','imports','steps','status']:
        assert a[key] == b[key], key
    assert len(b['endpoints']) == len(signatures(revised)) == 83
    assert signatures(original) == signatures(revised)
    old_map = json.loads((history/'body_equality_report.json').read_bytes())
    new_map = json.loads((current/'body_equality_report.json').read_bytes())
    old_bodies = {r['module']:r for r in old_map['body_bindings']}
    action_deltas = []
    for row in new_map['body_bindings']:
        prior = old_bodies[row['module']]
        old_body = original[prior['combined_start_byte']:prior['combined_end_byte_exclusive']]
        new_body = revised[row['combined_start_byte']:row['combined_end_byte_exclusive']]
        assert sha(old_body) == prior['body_sha256'] and sha(new_body) == row['body_sha256']
        if row['module'] == HELPER:
            assert new_body == old_body.replace(HELPER_OLD.encode(),HELPER_NEW.encode(),1)
            continue
        changed = row['saved_actions'][0] in range(19898,19910)
        if changed:
            block = re.search(rb'(?ms)^theorem localFormula_relabel_perm\b.*? := by\n(.*?)\n\ntheorem', new_body)
            assert block and old_body.count(b'  decide +kernel\n') == 1
            assert new_body == old_body.replace(b'  decide +kernel\n', block.group(1)+b'\n',1)
        else:
            assert old_body == new_body
        action_deltas.append({'saved_id':row['saved_actions'][0],'module':row['module'],
            'old_body_sha256':sha(old_body),'new_body_sha256':sha(new_body),
            'byte_identical':not changed,'only_changed_proof':'localFormula_relabel_perm' if changed else None})
    assert len(action_deltas) == 22 and sum(x['byte_identical'] for x in action_deltas) == 10

    revised_modules = [m for n in PLANS for m in json.loads((current/'data'/n).read_bytes())['modules']]
    assert [m['module'] for m in revised_modules] == [m['module'] for m in originals]
    inventory = []
    for old, new in zip(originals,revised_modules):
        x, y = (history/old['path']).read_bytes(), (current/new['path']).read_bytes()
        assert sha(y) == new['source_sha256'] and old['endpoints'] == new['endpoints']
        assert signatures(x) == signatures(y)
        inventory.append({'module':new['module'],'path':new['path'],'saved_actions':new['saved_actions'],
                          'old_source_sha256':sha(x),'new_source_sha256':sha(y),'unchanged':x==y})
        if x != y:
            diff(new['path'],x,y)
    assert sum(not x['unchanged'] for x in inventory) == 13
    union = json.loads((history/'data/source_plan_union.json').read_bytes())
    union['plans'] = [{'path':'data/'+n,'sha256':sha((current/'data'/n).read_bytes())} for n in PLANS]
    dump(current/'data/source_plan_union.json',union)
    execution = json.loads((history/'data/execution_plan_union.json').read_bytes())
    for row in execution['plans']:
        row['sha256'] = sha((current/row['path']).read_bytes())
    dump(current/'data/execution_plan_union.json',execution)

    aggregator_old = (history/'publication/aggregate_acceptance.py').read_bytes()
    assert aggregator_old.count(OLD_SOURCE.encode()) == 1
    old_size = b'require(combined["source_bytes"] == 128891,'
    new_size = f'require(combined["source_bytes"] == {len(revised)},'.encode()
    assert aggregator_old.count(old_size) == 1
    aggregator_new = aggregator_old.replace(OLD_SOURCE.encode(),sha(revised).encode(),1).replace(old_size,new_size,1)
    put(current/'publication/aggregate_acceptance.py',aggregator_new)
    diff('publication/aggregate_acceptance.py',aggregator_old,aggregator_new)
    diff('generate_permutation_transports.py',generator_old.encode(),generator_new.encode())
    diff(combined_rel,original,revised)
    for p in current.rglob('*.py'):
        ast.parse(p.read_text(),filename=str(p))
    assert (source/combined_rel).read_bytes() == original
    assert sha((source/'verify_bundle.py').read_bytes()) == RUNNER
    for name in ['compile.json','compile.log']:
        rel = 'logs/SavedRupRemaining19848_19909/'+name
        assert (source/rel).read_bytes() == (failure/rel).read_bytes()

    install_paths = [x['path'] for x in inventory if not x['unchanged']]+[
        combined_rel,'generate_permutation_transports.py','verification_plan.json','body_equality_report.json',
        'data/generation_permutation.json','data/generation_permutation_helper.json',
        'data/generation_remaining_combined.json','data/remaining_combined_body_equality.json',
        'data/source_plan_union.json','data/execution_plan_union.json','publication/aggregate_acceptance.py']
    delta = {'schema':'p196-r31-native018-proof-repair-delta-v1','status':'SOURCE_ONLY_UNCOMPILED_NOT_INSTALLED',
        'failed_attempt_evidence_index_sha256':EVIDENCE,'old_source_sha256':sha(original),
        'new_source_sha256':sha(revised),'old_source_bytes':len(original),'new_source_bytes':len(revised),
        'old_plan_sha256':OLD_PLAN,'new_plan_sha256':sha((current/'verification_plan.json').read_bytes()),
        'endpoint_count':83,'endpoint_names_and_statement_bytes_unchanged':True,
        'endpoint_signature_sha256':sha(b'\n'.join(signatures(revised))),
        'imports_unchanged':True,'step_records_and_renamings_unchanged':True,
        'helper_change':{'theorem':'sortedFormula_eval','old':HELPER_OLD,'new':HELPER_NEW,
                         'other_four_helper_declarations_and_proofs_unchanged':True},
        'permutation_change':{'actions':list(range(19898,19910)),
            'old_proof':'  decide +kernel',
            'new_proof':block.group(1).decode(),
            'method':'Expose exact local and representative data; rewrite mergeSort and merge equations; use kernel decision only after simplification.'},
        'action_bodies':action_deltas,'unchanged_nonpermutation_actions':10,
        'standalone_sources':65,'changed_standalone_proof_bodies':13,'unchanged_standalone_sources':52,
        'runner_sha256':RUNNER,'runner_unchanged':True,'failure_receipts_unchanged':True,
        'aggregator_change':'Only explicit combined source SHA256 and source byte count pins change.',
        'prior_accepted_actions':42,'prior_accepted_endpoints':118,'newly_accepted_actions':0,
        'new_native_executions':0,'active_gate_source_unchanged':True,
        'install_files':[{'path':r,'sha256':sha((current/r).read_bytes()),'bytes':(current/r).stat().st_size} for r in install_paths],
        'standalone_inventory':inventory}
    dump(out/'minimal_delta.json',delta)
    dump(out/'global_dependency_resolution.json',{
        'status':'PENDING_REPLACEMENT_DEPENDENCY_SOURCE_ONLY',
        'frozen_global_packet_source_plan_sha256':'64f221820d551ddb7428d1633e18e64e8692ebc32410551c8e906924d9a5231a',
        'module':COMBINED,'historical_dependency_source_sha256':OLD_SOURCE,
        'candidate_dependency_source_sha256':sha(revised),'endpoint_count':83,
        'all_endpoint_names_and_statements_byte_identical':True,
        'delta_path':'minimal_delta.json','delta_sha256':sha((out/'minimal_delta.json').read_bytes()),
        'qualification':'The frozen global source archive is unchanged. This note records API equivalence only; the repaired module still needs compile, replay and imported audit.'})
    print(json.dumps({'root':str(out),'combined_source_sha256':sha(revised),
        'combined_source_bytes':len(revised),'plan_sha256':delta['new_plan_sha256'],
        'body_map_sha256':sha((current/'body_equality_report.json').read_bytes()),
        'helper_sha256':sha(helper_new),'generator_sha256':sha(generator_new.encode()),
        'minimal_delta_sha256':sha((out/'minimal_delta.json').read_bytes()),
        'endpoints':83,'new_native_executions':0},indent=2))

if __name__ == '__main__':
    main()
