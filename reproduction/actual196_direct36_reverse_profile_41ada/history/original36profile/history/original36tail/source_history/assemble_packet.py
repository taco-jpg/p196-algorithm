#!/usr/bin/env python3
"""Freeze the inactive-tail packet without executing any payload code."""
from pathlib import Path
import argparse
import ast
import hashlib
import json
import subprocess
import yaml

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
PACKET = HERE / 'packet'
OLD = WORK / 'first36_reachable_constructor/packet'
OPS = HERE / 'operations'
PARENT_MANIFEST = '0d253896ddfdc4992c07b608e0967794cf70fac4904b1dc758dc3d73b439088c'
PREDECESSOR = '76f0c8ce22bc674bd188ceac920e2dd8420f98a677d49ba80cb72a84de0d085f'
CONTROLS = 'ca5738384612861ff0c0068ff9a28c3597adaa8513c4aa1717d764629f150739'
REPLACED = {'dfa196_search/'+x for x in ('direct36_binding.json','direct36_records.py',
    'prefix_exclusion_direct36.py','run_actual196_direct36.py')}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def enc(value):
    return (json.dumps(value, indent=2)+'\n').encode()

def bound(path, expected):
    need(path.is_file() and not path.is_symlink(), 'Regular input required: '+str(path))
    raw = path.read_bytes()
    need(sha(raw) == expected, 'Source binding differs: '+str(path))
    return raw

def install(path, raw):
    need(not path.is_symlink(), 'Symlink destination')
    need(not path.exists() or path.read_bytes() == raw, 'Different frozen file: '+str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists():
        path.write_bytes(raw)

def source_overlay(args, context):
    old_raw = bound(OLD/'manifest.json', PARENT_MANIFEST)
    old = json.loads(old_raw)
    delta_raw = bound(PACKET/'source_derivation.json', context['source_derivation_sha256'])
    delta = json.loads(delta_raw)
    proof_raw = bound(args.proof_readback, context['readback_sha'])
    proof = json.loads(proof_raw)
    need(proof['source_file_count'] == 38 and proof['copied_file_count'] == 40
         and proof['original_inputs_unchanged'] is True, 'Actual2/19 original/copy inventories required')
    proof_rows = [{'path':k, **v} for k,v in proof['source_files'].items()]
    groups = [('unchanged_original36', OLD/'source', [r for r in old['files'] if r['path'] not in REPLACED]),
              ('distinct36_tail', PACKET/'source', delta['files']),
              ('accepted_inactive_tail2_19', args.proof_root/'source', proof_rows)]
    union, origins, duplicates = {}, {}, []
    for label, base, rows in groups:
        need(len(rows) == len({r['path'] for r in rows}), 'Duplicate input path')
        for row in rows:
            relative = Path(row['path'])
            need(not relative.is_absolute() and '..' not in relative.parts, 'Unsafe source path')
            raw = bound(base/relative, row['sha256'])
            need(len(raw) == row['bytes'], 'Source length mismatch')
            if row['path'].endswith('.py'):
                ast.parse(raw, filename=row['path'])
            if row['path'] in union:
                need(union[row['path']] == raw, 'Different overlapping source')
                duplicates.append(row['path'])
            union[row['path']] = raw
            origins.setdefault(row['path'], []).append(label)
    need([len(g[2]) for g in groups] == [161,6,38] and len(union) == 204
         and duplicates == ['dfa196_search/inactive_tail_gate.py'], 'Exact204-source union differs')
    for name, raw in union.items():
        install(PACKET/'source'/name, raw)
    actual = {p.relative_to(PACKET/'source').as_posix() for p in (PACKET/'source').rglob('*') if p.is_file()}
    need(actual == set(union), 'Unexpected source payload')
    rows = [{'path':k,'bytes':len(union[k]),'sha256':sha(union[k]),'origins':origins[k]} for k in sorted(union)]
    prior = bound(HERE/'original36/original_terminal_readback.json', PREDECESSOR)
    install(PACKET/'predecessor_readback.json', prior)
    receipt = {'schema':'p196-direct36-tail-source-overlay-assembly-v1',
        'status':'PASS_EXACT_INERT_SOURCE_OVERLAY', 'original36_manifest_sha256':sha(old_raw),
        'source_derivation_sha256':sha(delta_raw), 'inactive_tail_readback_sha256':sha(proof_raw),
        'predecessor_readback_sha256':sha(prior), 'unchanged_original36_payloads':161,
        'distinct_tail_source_payloads':6, 'accepted_inactive_tail_proof_payloads':38,
        'identical_overlap_paths':duplicates, 'source_files':204,
        'source_bytes':sum(r['bytes'] for r in rows), 'driver_source_manifest_entries':36,
        'files':rows, 'source_imports':0, 'constructor_queries':0, 'solver_calls':0,
        'compiler_calls':0, 'kernel_replays':0, 'controls_repeated':False, 'p196_status':'UNRESOLVED'}
    install(PACKET/'source_overlay_readback.json', enc(receipt))
    return old, receipt

def operations(derivation):
    checks, bash_count = [], 0
    for row in derivation['files']:
        name = row['path']
        raw = bound(OPS/name, row['sha256'])
        need(len(raw) == row['bytes'], 'Wrapper length mismatch')
        text = raw.decode()
        inverse = text
        for e in reversed(row['edits']):
            i = e['offset']
            need(inverse[i:i+len(e['after'])] == e['after'], 'Operational inverse offset differs')
            inverse = inverse[:i] + e['before'] + inverse[i+len(e['after']):]
        original = bound(HERE/'original36/operations'/row['original_name'], row['original_sha256'])
        need(inverse.encode() == original, 'Exact completed36 operational inverse differs')
        if name.endswith('.py'):
            ast.parse(raw, filename=name)
        else:
            y = yaml.load(text, Loader=yaml.BaseLoader)
            need(y['on']['push']['branches'] == ['research/41ada-actual196-direct36-tail']
                 and y['concurrency']['cancel-in-progress'] == 'false', 'Owned branch/concurrency differs')
            for job in y['jobs'].values():
                need(job['if'] == 'github.run_attempt == 1', 'First-attempt guard differs')
                for step in job['steps']:
                    if 'run' in step:
                        subprocess.run(['bash','-n'], input=step['run'].encode(), check=True, capture_output=True)
                        bash_count += 1
            need('            reproduction/actual196_direct36_41ada\n' in text and
                 '            reproduction/actual196_direct36_tail_41ada\n' in text, 'Exact parent/new checkout omitted')
        target = PACKET/('workflow_drafts/'+name if name.endswith('.yml') else name)
        install(target, raw)
        install(PACKET/'operations_history/original36'/row['original_name'], original)
        install(PACKET/'operations_history/diffs'/(name+'.diff'), (OPS/(name+'.diff')).read_bytes())
        checks.append({k:row[k] for k in ('path','bytes','sha256','original_name','original_sha256','inverse_recovery')})
    need(len(checks) == 5, 'Five operational files required')
    report = {'schema':'p196-direct36-tail-operations-static-readback-v1',
        'status':'PASS_SOURCE_ONLY_SYNTAX_AND_EXACT_INVERSES','files':checks,
        'bash_syntax_blocks':bash_count,'python_source_files':3,'yaml_workflows':2,
        'readback_source_inventory':'source_files','copied_evidence_inventory':'copied_files',
        'wrapper_executions':0,'proof_guard_calls':0,'solver_calls':0,'Lean_calls':0,'control_replays':0}
    install(PACKET/'operations_static_checks.json', enc(report))
    install(PACKET/'operations_derivation.json', (OPS/'source_derivation.json').read_bytes())
    return report

def provenance(args, context):
    proof = args.proof_root
    copies = {
        'incoming_profile_pin.json':OLD/'incoming_profile_pin.json',
        'incoming_profile_proof_readback.json':OLD/'incoming_profile_proof_readback.json',
        'anchored_successor_pin.json':OLD/'anchored_successor_pin.json',
        'anchored_successor_proof_readback.json':OLD/'anchored_successor_proof_readback.json',
        'reachable_cutoff_pin.json':OLD/'reachable_cutoff_pin.json',
        'reachable_cutoff_proof_readback.json':OLD/'reachable_cutoff_proof_readback.json',
        'inactive_tail_pin.json':proof/'inactive_tail_pin.json',
        'inactive_tail_proof_readback.json':args.proof_readback,
        'inactive_tail_binding_manifest.json':proof/'binding_manifest.json',
        'reviews/inactive_tail_guard.json':proof/'independent_source_review.json',
        'reviews/inactive_tail_adapter.json':HERE.parent/'independent_source_review.json',
        'inactive_tail_controls/result.json':HERE.parent/'controls/result.json',
        'inactive_tail_controls/check_new_adapter.py':HERE.parent/'check_new_adapter.py',
        'inactive_tail_controls/console.log':HERE.parent/'controls_console.log',
        'source_history/derive_source.py':HERE/'derive_source.py',
        'source_history/derive_operations.py':HERE/'derive_operations.py',
        'source_history/assemble_packet.py':Path(__file__),
        'history/original36/manifest.json':OLD/'manifest.json',
        'history/original36/preparation_pass.json':OLD/'preparation_pass.json',
        'history/original36/source_review.json':OLD/'source_review.json',
        'history/original36/original_terminal_readback.json':HERE/'original36/original_terminal_readback.json',
    }
    for folder in ('new_adapter_controls','reachable_run_copy'):
        for path in (OLD/folder).rglob('*'):
            if path.is_file():
                copies[folder+'/'+path.relative_to(OLD/folder).as_posix()] = path
    for path in (HERE/'original36/dfa196_search').iterdir():
        if path.is_file():
            copies['history/original36/sources/'+path.name+'.snapshot'] = path
    for path in (HERE/'source_history').rglob('*'):
        if path.is_file():
            copies['source_history/'+path.relative_to(HERE/'source_history').as_posix()] = path
    copy_root = args.proof_readback.parent/'copied_run'
    for name in ('inactive_tail_gate_pin.json','inactive_tail_gate_identity.json'):
        copies['inactive_tail_run_copy/'+name] = copy_root/name
    for name, path in copies.items():
        install(PACKET/name, path.read_bytes())
    need(sha((PACKET/'inactive_tail_controls/result.json').read_bytes()) == CONTROLS,
         'Original sole tail controls changed')
    need(sha((PACKET/'inactive_tail_pin.json').read_bytes()) == context['pin_sha']
         and sha((PACKET/'inactive_tail_proof_readback.json').read_bytes()) == context['readback_sha'],
         'New proof provenance changed')
    return copies

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--proof-root', type=Path, required=True)
    parser.add_argument('--proof-readback', type=Path, required=True)
    args = parser.parse_args()
    need(not (PACKET/'manifest.json').exists(), 'Preserve the already frozen packet')
    operational = json.loads((OPS/'source_derivation.json').read_bytes())
    need(operational['status'] == 'SOURCE_ONLY_NOT_EXECUTED', 'Inert source derivation required')
    context = operational['actual_tail_proof_context']
    old, assembly = source_overlay(args, context)
    ops = operations(operational)
    provenance(args, context)
    manifest = {k:v for k,v in old.items() if k != 'files'}
    manifest.update(schema='p196-inactive-tail-direct36-v1', states=36, parent_states=36,
        parent_source_commit='bb2fb5349218c4476f2b090e7eac25bdb41f401b',
        structural_predecessor_result_commit='a91570104cb3329ddc9214723996f745bd10fc13',
        structural_predecessor_is_not_sample_probe_lineage=True,
        inactive_tail_order=True, inactive_tail_lean_status='FULL_PASS_2_SOURCE_19_ENDPOINTS',
        inactive_tail_clauses=480, inactive_tail_new_variables=0,
        inactive_tail_literals=960, inactive_tail_maximum_clause_length=2,
        cutoff_interval=[20,36], cutoff_fixed_in_advance=False,
        prepare_source_sha256=sha((PACKET/'prepare.py').read_bytes()),
        source_derivation_sha256=context['source_derivation_sha256'],
        predecessor_readback_sha256=PREDECESSOR,
        inactive_tail_proof_pin_sha256=context['pin_sha'],
        inactive_tail_proof_readback_sha256=context['readback_sha'],
        inactive_tail_adapter_controls={'path':'inactive_tail_controls/result.json',
            'sha256':CONTROLS, 'program_path':'inactive_tail_controls/check_new_adapter.py',
            'program_sha256':sha((PACKET/'inactive_tail_controls/check_new_adapter.py').read_bytes()),
            'source_review_path':'reviews/inactive_tail_adapter.json',
            'source_review_sha256':sha((PACKET/'reviews/inactive_tail_adapter.json').read_bytes()),
            'executed_once_by_root':True, 'repeated_here':False},
        files=[{k:r[k] for k in ('path','bytes','sha256')} for r in assembly['files']])
    install(PACKET/'manifest.json', enc(manifest))
    note = ('# Distinct36 inactive-tail original-DFA constructor\n\n'
        'This inert packet retains the exact original36 state count, seed, full closure, global safety, '
        'sample/probe cursor, 6805 refinements, 213 prefix exclusions, all finishing rows and candidate checks. '
        'It appends only the accepted inactive-tail block after the unchanged reachable-order block. '
        'The cutoff is still an unknown K with 20 <= K <= 36; K = 36 is allowed.\n\n'
        'For each free state q, the new clauses are active(q) OR d(q,a,0) for each of 19 pair letters, '
        'and active(q) OR NOT e(q,c) for each of 11 original final slots. There are 480 new clauses, '
        '960 literals and zero new variables. The original transition/final constraints remain present.\n\n'
        'Proof groups remain separate: incoming-profile9/62, anchored-successor4/16, reachable-cutoff4/10, '
        'and inactive-tail2/19. The last group consists of accepted InactiveTail1/14 and NativeWitness1/5. '
        'The normalization preserves valid-alphabet words and the original Admissible/Closed/Safe/seed facts; '
        'it does not assert equivalence for every arbitrary-Nat-letter word. NativeWitness transports explicit '
        'original row witnesses; no concrete numeric-CNF completeness theorem is claimed.\n\n'
        'The 204 source/evidence payloads consist of 161 unchanged original36 paths, six new sources and '
        '38 actual2/19 proof files, with one identical guard overlap. The exact complete original36 readback '
        '76f0c8ce22bc674bd188ceac920e2dd8420f98a677d49ba80cb72a84de0d085f records UNKNOWN. '
        'That run is only the structural predecessor and supplies no new samples, exclusions or native state.\n\n'
        'All old controls and the sole new-adapter control receipt are copied unchanged. This preparation '
        'performed source transforms, hash checks, Python AST parsing and Bash/YAML syntax checks only. '
        'There is no fabricated preparation_pass.json, dispatch.json, successful run, candidate or new theorem. '
        'Root owns independent final review, immutable publication, runtime preparation and native activation. '
        'The two workflow files remain inert drafts for research/41ada-actual196-direct36-tail.\n')
    install(PACKET/'README.md', note.encode())
    summary = {'schema':'p196-direct36-tail-complete-inert-packet-freeze-v1',
        'status':'FROZEN_FOR_COMPLETE_INDEPENDENT_REVIEW',
        'manifest_sha256':sha((PACKET/'manifest.json').read_bytes()),
        'source_files':204,'source_bytes':assembly['source_bytes'],'source_groups':36,
        'prepare_source_sha256':manifest['prepare_source_sha256'],
        'launch_source_sha256':sha((PACKET/'launch.py').read_bytes()),
        'intake_source_sha256':sha((PACKET/'intake_preparation.py').read_bytes()),
        'workflow_sha256':{r['path']:r['sha256'] for r in ops['files'] if r['path'].endswith('.yml')},
        'separate_proof_scopes':[[9,62],[4,16],[4,10],[2,19]],
        'inactive_tail_proof_pin_sha256':context['pin_sha'],
        'inactive_tail_readback_sha256':context['readback_sha'],
        'predecessor_readback_sha256':PREDECESSOR,
        'branch':'research/41ada-actual196-direct36-tail',
        'repository_prefix':'reproduction/actual196_direct36_tail_41ada',
        'source_imports':0,'preparation_executions':0,'constructor_queries':0,
        'solver_calls':0,'compiler_calls':0,'kernel_replays':0,'controls_repeated':False,
        'independent_constructor_review':'PENDING_ROOT','p196_status':'UNRESOLVED'}
    install(PACKET/'source_freeze_summary.json', enc(summary))
    rows = []
    for path in sorted(PACKET.rglob('*')):
        if path.is_file():
            need(not path.is_symlink(), 'No symlinks in frozen packet')
            raw = path.read_bytes()
            rows.append({'path':path.relative_to(PACKET).as_posix(),'bytes':len(raw),'sha256':sha(raw),
                'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()})
    inventory = {'schema':'p196-direct36-tail-complete-inert-packet-inventory-v1',
        'status':'EXACT_LOCAL_BYTES_FROZEN_PENDING_REVIEW','files':rows,
        'file_count':len(rows),'total_bytes':sum(r['bytes'] for r in rows),
        'manifest_sha256':summary['manifest_sha256'],'source_files':204,
        'proof_or_native_execution':False}
    install(HERE/'packet_inventory.json', enc(inventory))
    install(HERE/'packet_freeze_readback.json', enc(summary))
    print(json.dumps({**summary,'packet_files':len(rows),'packet_bytes':inventory['total_bytes']}))

if __name__ == '__main__':
    main()
