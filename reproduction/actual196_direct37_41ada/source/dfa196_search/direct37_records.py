"""Strict single-query record audit for the full-closure constructor.

The query is scanned without retaining its millions of clause lists.  Candidate
and terminal verdict checks below are copied from the frozen sparse reader;
the additional checks require one fully encoded query and no refinements.
No solver is imported or invoked.
"""
import json
from pathlib import Path
from resume_protocol import enc, require, sha
from warm_ice_records_sparse import PROTOCOL, validate_config, read_candidate
from sparse_dataset_journal import read_dataset_bytes
from direct_query_stream import scan_query
from native_proof_capture import audit_native_proof
from incoming_profile_gate import check_run_gate
from anchored_successor_gate import check_run_gate as check_anchored_run_gate


def audit_history(rd, cfg):
    rd = Path(rd)
    validate_config(cfg)
    proof_gate = check_run_gate(rd, cfg['incoming_profile_gate'])
    require(proof_gate == cfg['sources']['incoming_profile_lean_gate'], 'Saved universal closure gate differs')
    anchored_gate = check_anchored_run_gate(rd, cfg['anchored_successor_gate'])
    require(enc(anchored_gate) == enc(cfg['sources']['anchored_successor_lean_gate']),
            'Saved anchored-successor proof gate differs')
    require(cfg.get('anchored_successor_order') == 'anchor20-symbol19-source-major-first-occurrence',
            'Anchored-successor normalization declaration absent')
    require(cfg.get('full_original_closure') is True and cfg.get('four_case_constraints') is False
            and cfg.get('native_proof_logging') is True,
            'Full-closure query declaration absent')
    require(cfg['states'] == 37, 'Direct37 state count differs')
    require([p.name for p in sorted((rd/'queries').glob('*.json.gz'))] == ['000000.json.gz'],
            'Direct construction must have exactly one completed query')
    require(not list((rd/'queries').glob('*.tmp')), 'Partial query remains')
    require([p.name for p in sorted((rd/'query_commits').glob('*.json'))] == ['000000.json'],
            'Direct construction has an unexpected query commit')
    require(not list((rd/'refinements').iterdir()), 'Full-closure construction cannot refine')
    config_hash = sha(enc(cfg))
    query = scan_query(rd/'queries'/'000000.json.gz')
    require(query['iteration'] == 0 and query['config_sha256'] == config_hash
            and query['parent_sha256'] is None, 'Single-query identity mismatch')
    require(query['total_clauses'] == query['added_clause_count'], 'Initial clause count differs')
    data_raw = read_dataset_bytes(rd, 0)
    data = json.loads(data_raw)
    commit = json.loads((rd/'query_commits'/'000000.json').read_text())
    history = dict(iteration=0, query_sha256=query['query_sha256'],
                   total_clauses=query['total_clauses'], total_variables=query['total_variables'],
                   config_sha256=config_hash)
    for key, value in dict(history, dataset_sha256=sha(data_raw)).items():
        require(commit.get(key) == value, 'Query commit mismatch: '+key)
    require(data.get('config_sha256') == config_hash and data.get('query_sha256') == query['query_sha256']
            and data.get('cumulative_refinements') == 0 and data.get('variables') == query['total_variables']
            and data.get('clauses') == query['total_clauses'] and data.get('states') == cfg['states']
            and data.get('base') == 10 and data.get('seed') == 196,
            'Saved dataset belongs to another query')
    require(commit.get('exact_native_resume_available') is False and commit.get('lean_theorem') is False,
            'Query commit overstates result/resume scope')
    require(json.loads((rd/'checkpoint.json').read_text()) == commit, 'Saved cursor differs')
    extension = json.loads((rd/'encoding_extensions.json').read_text())
    require(extension.get('config_sha256') == config_hash and extension.get('encoding_complete') is True,
            'Encoding did not reach its full-closure endpoint')
    closure = extension['full_closure']
    require(closure.get('closure_clauses') == 16530676 and closure.get('states') == 37
            and closure.get('original_closure_predicate_preserved') is True
            and closure.get('representation') == 'shared-native-incoming-profile-source-sets-before-output'
            and closure.get('canonical_rows_sha256') == 'f4f8e86f83b5dbd830b4776f8aa30a6d3738b88662aa48f621dc272c29dda990'
            and closure.get('source_singleton_aliases') == 26
            and closure.get('route_singleton_aliases') == 4
            and closure.get('native_states') == 45 and closure.get('native_profile_states') == 27
            and closure.get('transducer_arcs') == 872 and closure.get('quotient_arcs') == 503
            and closure.get('native_transition_triples') == 314
            and closure.get('canonical_quotient_rows_sha256') == '51dcfea1f013e4a60d84c58d892455e56612ab1c708feedcfe507bebca5a6ba4'
            and closure.get('source_groups') == 38 and closure.get('source_collect_links') == 25
            and closure.get('source_set_output_applications') == 248
            and closure.get('target_input_pairs') == 62 and closure.get('route_collect_links') == 310
            and closure.get('long_finish_targets') == 19
            and closure.get('partial') is False and closure.get('bfs_symmetry') is False,
            'Full original closure was not completely encoded')
    require(extension['global_safety']['clauses'] == 75*37**2+12*37+1
            and extension['prefix_exclusions']['clauses'] == 213
            and extension['four_cases'] == {'applied': False, 'reason': '21-state theorem is inapplicable at37'},
            'A required necessary-constraint block is incomplete')
    require(enc(extension.get('anchored_successor_order')) == enc({
        'schema': 'p196-original-anchor20-symbol19-prefix-seen-v1',
        'states': 37, 'anchor_labels': 20, 'pair_symbols': 19, 'scan_length': 380,
        'scan_order': 'source-major:19*source+symbol',
        'clause_families': {'initial': 17, 'forward': 6460, 'destination': 6460,
                            'reverse': 6460, 'predecessor': 6080},
        'clauses': 25477, 'new_variables': 6477, 'new_transition_variables': 0,
        'state_reachability_requirement': False,
        'unused_state_occurrence_requirement': False,
        'original_transition_and_final_constraints_replaced': False,
        'solver_calls': 0,
        'lean_normalization_and_equivalence_required_before_dispatch': True,
        'lean_theorem_asserted_by_this_program': False}),
        'Exact anchored-successor constraint block is incomplete')
    proof = audit_native_proof(rd, cfg, query['query_sha256'])
    history['native_proof_sha256'] = proof['sha256']
    return history


def checked_terminal(rd, cfg):
    rd = Path(rd)
    terminal = json.loads((rd/'terminal.json').read_text())
    history = audit_history(rd, cfg)
    require(all(terminal.get(k) == v for k,v in history.items()), 'Terminal logical cursor mismatch')
    require(terminal.get('lean_theorem') is False, 'Computed terminal cannot be a Lean theorem')
    outcome = terminal.get('outcome')
    require(outcome in ['UNSAT_COMPUTED_UNFORMALIZED','CANDIDATE_EXACT_CHECK_PASSED'],
            'Unknown terminal outcome')
    if outcome == 'CANDIDATE_EXACT_CHECK_PASSED':
        candidate, raw = read_candidate(rd, cfg, history['iteration'], history['query_sha256'])
        require(terminal.get('candidate_sha256') == sha(raw)
                and terminal.get('model_sha256') == candidate['model_sha256'],
                'Terminal candidate differs from saved model')
        validation = json.loads((rd/'validation'/f"{history['iteration']:06d}.json").read_text())
        require(validation.get('config_sha256') == history['config_sha256']
                and validation.get('query_sha256') == history['query_sha256']
                and validation.get('candidate_sha256') == sha(raw), 'Validation receipt identity differs')
        require(validation.get('safety_complete') is True and validation.get('safety_witness') is None
                and validation.get('closure_complete') is True and validation.get('closure_witness') is None
                and validation.get('independent_check_complete') is True
                and validation.get('independent_result') is True,
                'Terminal lacks three completed checker verdicts')
        require(validation.get('independent_info') == terminal.get('independent_product_states')
                and validation.get('safety_stats') == terminal.get('safety_stats')
                and validation.get('closure_stats') == terminal.get('closure_stats'),
                'Terminal checker statistics differ')
    expected_candidates = history['iteration'] + (outcome == 'CANDIDATE_EXACT_CHECK_PASSED')
    require([p.name for p in sorted((rd/'candidates').glob('*.json'))] ==
            [f'{i:06d}.json' for i in range(expected_candidates)],
            'Candidate history has a gap or extra record')
    proof = json.loads((rd/'native_proof.json').read_text())
    require(proof['satisfiable'] == (outcome == 'CANDIDATE_EXACT_CHECK_PASSED'),
            'Native proof verdict differs from terminal')
    return terminal
