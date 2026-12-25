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
from reachable_cutoff_gate import check_run_gate as check_reachable_run_gate
from inactive_tail_gate import check_run_gate as check_inactive_run_gate
from inactive_profile_gate import check_run_gate as check_profile_support_run_gate
from reverse_profile_gate import check_run_gate as check_reverse_profile_run_gate
from profile_strengthened_gate import check_run_gate as check_strengthened_run_gate
from profile_transition_image_gate import check_run_gate as check_image_run_gate


# These are expected N=36 record shapes, not an emission receipt.
# Only the seed ID and the two actual inventory digests are run-dependent.
_STRENGTHENED_FIXED_RECORDS = json.loads(r'''{
  "cutoff21_lower_bound": {
    "schema": "p196-original-reachable-cutoff21-unit-v1",
    "states": 36,
    "order": "existing-reachable-prefix-first-free-state20-unit",
    "minimum_reachable_states": 21,
    "inherited_cutoff_interval": [
      20,
      36
    ],
    "effective_cutoff_interval": [
      21,
      36
    ],
    "cutoff_membership_tag": "P196AnchoredReachableCutoffV1",
    "forced_state": 20,
    "clause_families": {
      "first_free_active": 1
    },
    "clauses": 1,
    "literals": 1,
    "maximum_clause_length": 1,
    "new_variables": 0,
    "new_cutoff_variables": 0,
    "parent_clauses_reemitted": 0,
    "cutoff_fixed_in_advance": false,
    "all_states_reachable_requirement": false,
    "same_canonical_reverse_witness_required": true,
    "actual_cutoff_lower_bound_1_8_gate_required_before_dispatch": true,
    "all_inherited_gates_and_candidate_checks_required": true,
    "original_constraints_replaced": false,
    "concrete_CNF_completeness_claimed": false,
    "lean_theorem_asserted_by_this_program": false,
    "solver_calls": 0,
    "native_query_calls": 0
  },
  "profile_rc_init_only": {
    "clauses": 1295,
    "variables": 0,
    "literal_occurrences": 1295,
    "max_clause_length": 1,
    "states": 36,
    "encoding": "native-init-only-start-zero-existing-rc",
    "clause_families": {
      "nonseed_init": 1295
    },
    "native_initial_index": 0,
    "initial_profile_representative": 0,
    "native_initial_state": [
      "INIT"
    ],
    "initial_cells": 1296,
    "original_rc_cells": 34992,
    "initial_seed_coordinates": [
      0,
      0
    ],
    "initial_seed_variable": null,
    "init_id_inventory_sha256": null,
    "original_positive_seed_retained": true,
    "positive_seed_reemitted": false,
    "original_closure_predicate_preserved": true,
    "original_finish_sources": 45,
    "existing_aliases_unchanged": true,
    "fixed_reachable_cutoff": false,
    "old_native_row_census_calls": 0,
    "old_clause_rescans": 0,
    "new_variable_allocations": 0,
    "solver_queries": 0,
    "theorem_source_sha256": "91f37554364dc0207065cc1c323a62a199db8295fe5211718248b19f06d4da01",
    "lean_equivalence_required_before_dispatch": true,
    "lean_theorem_asserted_by_this_program": false
  },
  "profile_output_projection": {
    "clauses": 321408,
    "literals": 11892096,
    "maximum_clause_length": 37,
    "new_variables": 0,
    "schema": "p196-original-profile-output-group-projection-v1",
    "states": 36,
    "order": "source-set-output-major-current-input-current-output-previous-output",
    "retained_quotient_table_sha256": "5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86",
    "clause_families": {
      "output_group_projection": 321408
    },
    "existing_profile_inventory": {
      "Rc": 34992,
      "SuGroup": 15552,
      "SuZ": 321408,
      "SuY": 75168
    },
    "source_set_output_applications": 248,
    "source_groups": 38,
    "source_singleton_aliases_retained": 26,
    "source_group_allocations": 0,
    "new_variable_allocations": 0,
    "parent_clauses_reemitted": 0,
    "original_constraints_replaced": false,
    "original_finish_sources": 45,
    "original_forward_output_rows_retained": true,
    "singleton_source_tuple_order_preserved": true,
    "full_closure_record_required": true,
    "projection_only": true,
    "output_transition_conjunct_encoded": false,
    "projection_converse_claimed": false,
    "full_numeric_CNF_equivalence_claimed": false,
    "simultaneous_output_witness_required": true,
    "same_original_DFA_and_raw_safety_required": true,
    "profile_output_support_1_8_gate_required_before_dispatch": true,
    "independent_source_and_first_controls_required_before_dispatch": true,
    "theorem_source_sha256": "9a258782c2da703bf5d4ee077015375af9e9f63dec34d34c52317ae2ec07c6d9",
    "lean_theorem_asserted_by_this_program": false,
    "original_candidate_checks_still_required": true,
    "repeat_refusal_includes_interrupted_emission": true,
    "fixed_reachable_cutoff": false,
    "old_native_row_census_calls": 0,
    "old_clause_rescans": 0,
    "solver_calls": 0,
    "native_query_calls": 0
  },
  "profile_rc_route_projection": {
    "clauses": 33696,
    "variables": 0,
    "literal_occurrences": 2926368,
    "max_clause_length": 361,
    "schema": "p196-original-profile-rc-route-projection-v1",
    "states": 36,
    "encoding": "noninitial-target-current-input-output-then-input-letter-predecessor",
    "clause_families": {
      "noninitial_rc_to_existing_route": 33696
    },
    "existing_profile_inventory": {
      "Rc": 34992,
      "SuGroup": 15552,
      "SuZ": 321408,
      "SuY": 75168
    },
    "retained_quotient_table_sha256": "5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86",
    "retained_count_receipt_sha256": "657a1ffc5dccec09f3b4a93ea7854353793511cdff24c92393883db19e050660",
    "noninitial_representatives": 26,
    "target_input_pairs": 62,
    "explicit_SuY_families": 58,
    "singleton_Y_to_Z_aliases_retained": 4,
    "singleton_keys_allocated": 0,
    "alias_duplicate_literals_removed": 0,
    "route_id_inventory_sha256": null,
    "INIT_projection_clauses": 0,
    "positive_seed_reemitted": false,
    "original_positive_seed_retained": true,
    "original_closure_predicate_preserved": true,
    "original_finish_sources": 45,
    "existing_aliases_unchanged": true,
    "fixed_reachable_cutoff": false,
    "old_native_row_census_calls": 0,
    "old_clause_rescans": 0,
    "new_variable_allocations": 0,
    "solver_queries": 0,
    "least_witness_source_sha256": "91f37554364dc0207065cc1c323a62a199db8295fe5211718248b19f06d4da01",
    "projection_source_sha256": "ccbc4df255d6150e4945d377ed7b5de0267ab6be5f437610a2c9dc72fb5c280b",
    "full_predecessor_conjunction_retained_in_theorem": true,
    "full_predecessor_conjunction_encoded": false,
    "projection_converse_claimed": false,
    "cyclic_witness_elimination_claimed": false,
    "full_numeric_CNF_equivalence_claimed": false,
    "same_DFA_witness_gates_required_before_dispatch": true,
    "new_controls_required_before_dispatch": true,
    "lean_theorem_asserted_by_this_program": false
  }
}''')
_STRENGTHENED_EXPECTED_ACCOUNTING = json.loads(r'''{
  "schema": "p196-original-profile-strengthened-observed-accounting-v1",
  "states": 36,
  "order": "cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection",
  "clauses_before": 25080963,
  "variables_before": 638502,
  "clauses_after": 25437363,
  "variables_after": 638502,
  "added_clauses": 356400,
  "added_variables": 0,
  "added_literal_occurrences": 14819760,
  "maximum_added_clause_length": 361,
  "all_four_records_complete": true
}''')


def check_strengthened_extension_records(extension, total_clauses, total_variables):
    """Validate new metadata after actual emission, without another query scan."""
    require(type(extension) is dict, 'Missing four-family extension records')
    for name, template in _STRENGTHENED_FIXED_RECORDS.items():
        record = extension.get(name)
        require(type(record) is dict, 'Missing strengthened record: '+name)
        expected = dict(template)
        if name == 'profile_rc_init_only':
            variable = record.get('initial_seed_variable')
            require(type(variable) is int and 0 < variable <= total_variables,
                    'Malformed existing INIT seed variable')
            expected['initial_seed_variable'] = variable
        for digest_name in ('init_id_inventory_sha256', 'route_id_inventory_sha256'):
            if digest_name in expected:
                digest = record.get(digest_name)
                require(type(digest) is str and len(digest) == 64
                        and all(c in '0123456789abcdef' for c in digest),
                        'Malformed actual profile inventory digest')
                expected[digest_name] = digest
        require(enc(record) == enc(expected),
                'The complete strengthened-family record differs: '+name)
    require(enc(extension.get('profile_strengthened_accounting')) ==
            enc(_STRENGTHENED_EXPECTED_ACCOUNTING),
            'The complete four-family accounting record differs')
    require(type(total_clauses) is int and type(total_variables) is int
            and total_clauses == _STRENGTHENED_EXPECTED_ACCOUNTING['clauses_after']
            and total_variables == _STRENGTHENED_EXPECTED_ACCOUNTING['variables_after'],
            'The completed single query differs from predicted four-family accounting')


# The fixed shape comes from accepted NEW-family finite controls, not from a
# native query. The actual fresh-ID digest and full before/after counts are read
# from the new emission; no prospective final query digest or totals are pinned.
_IMAGE_FIXED_RECORD = json.loads(r'''{
  "new_variables": 684,
  "clauses": 380412,
  "literal_occurrences": 831420,
  "max_clause_length": 37,
  "schema": "p196-original-profile-transition-image-v1",
  "states": 36,
  "clause_families": {
    "definition_forward": 24624,
    "definition_reverse": 684,
    "input_image_projection": 33696,
    "output_image_projection": 321408
  },
  "image_key_tag": "P196TransitionImage",
  "image_id_inventory_sha256": null,
  "existing_transition_variables": 24624,
  "existing_profile_inventory": {
    "Rc": 34992,
    "SuGroup": 15552,
    "SuZ": 321408,
    "SuY": 75168
  },
  "existing_ID_map_preserved": true,
  "original_positive_seed_retained": true,
  "original_closure_predicate_preserved": true,
  "original_finish_sources": 45,
  "existing_aliases_unchanged": true,
  "original_constraints_replaced": false,
  "new_variable_allocations": 684,
  "original_clauses_reemitted": 0,
  "original_clause_rescans": 0,
  "old_native_row_census_calls": 0,
  "retained_quotient_table_sha256": "5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86",
  "route_domain_helper_sha256": "878d3134d941b736e5ac48e5f9525bb14cc1b62098b3c89a002b665b9afb244b",
  "transition_image_theorem_source_sha256": "8bbae83122a184bdf517f1d348f488455d47d33a292b3f838e15f4b7264a7ce5",
  "same_JointRows_witness_required": true,
  "actual_Lean_gate_required_before_dispatch": true,
  "independent_source_and_new_controls_required_before_dispatch": true,
  "original_candidate_checks_still_required": true,
  "repeat_refusal_includes_interrupted_allocation_and_emission": true,
  "fixed_reachable_cutoff": false,
  "cyclic_witness_elimination_claimed": false,
  "full_predecessor_conjunction_encoded": false,
  "full_numeric_CNF_equivalence_claimed": false,
  "lean_theorem_asserted_by_this_program": false,
  "solver_calls": 0,
  "native_query_calls": 0
}''')
_IMAGE_ORDER = 'existing-strengthened-then-image-definitions-input-output-projections'

def check_transition_image_extension_records(extension, total_clauses, total_variables):
    """Require the old full block, then validate measured image-only accounting."""
    require(type(extension) is dict, 'Missing transition-image extension')
    record = extension.get('profile_transition_image')
    accounting = extension.get('profile_transition_image_accounting')
    require(type(record) is dict and type(accounting) is dict,
            'Missing measured transition-image records')
    expected = dict(_IMAGE_FIXED_RECORD)
    actual_digest = record.get('image_id_inventory_sha256')
    require(type(actual_digest) is str and len(actual_digest) == 64
            and all(c in '0123456789abcdef' for c in actual_digest),
            'Malformed actual fresh-image ID digest')
    expected['image_id_inventory_sha256'] = actual_digest
    require(enc(record) == enc(expected), 'The complete new image-family record differs')
    count_fields = ('clauses_before', 'variables_before', 'clauses_after', 'variables_after',
                    'added_clauses', 'added_variables', 'added_literal_occurrences',
                    'maximum_added_clause_length')
    require(set(accounting) == set(count_fields) | {'schema', 'states', 'order'}
            and accounting['schema'] == 'p196-transition-image-observed-accounting-v1'
            and type(accounting['states']) is int and accounting['states'] == 36
            and accounting['order'] == _IMAGE_ORDER
            and all(type(accounting[k]) is int and accounting[k] >= 0 for k in count_fields),
            'The measured image accounting schema differs')
    # Apply the unchanged original checker to the actual boundary before images.
    check_strengthened_extension_records(extension, accounting['clauses_before'],
                                         accounting['variables_before'])
    require(type(total_clauses) is int and type(total_variables) is int
            and total_clauses == accounting['clauses_after']
            and total_variables == accounting['variables_after'],
            'Measured query counts differ from the emitted image boundary')
    require(accounting['clauses_after'] - accounting['clauses_before'] ==
            accounting['added_clauses'] == record['clauses']
            and accounting['variables_after'] - accounting['variables_before'] ==
            accounting['added_variables'] == record['new_variables']
            and accounting['added_literal_occurrences'] == record['literal_occurrences']
            and accounting['maximum_added_clause_length'] == record['max_clause_length'],
            'Measured image-only delta differs from the accepted new-family controls')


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
    reachable_gate = check_reachable_run_gate(rd, cfg['reachable_cutoff_gate'])
    require(enc(reachable_gate) == enc(cfg['sources']['reachable_cutoff_lean_gate']),
            'Saved reachable-cutoff proof gate differs')
    require(cfg.get('reachable_cutoff_order') == 'anchor20-symbol19-reachable-prefix-first-occurrence',
            'Reachable-cutoff normalization declaration absent')
    inactive_gate = check_inactive_run_gate(rd, cfg['inactive_tail_gate'])
    require(enc(inactive_gate) == enc(cfg['sources']['inactive_tail_lean_gate']),
            'Saved inactive-tail proof gate differs')
    require(cfg.get('inactive_tail_order') == 'anchor20-symbol19-slot11-inactive-tail-reset-start0',
            'Inactive-tail normalization declaration absent')
    supported_gate = check_profile_support_run_gate(rd, cfg['inactive_profile_gate'])
    require(enc(supported_gate) == enc(cfg['sources']['inactive_profile_lean_gate']),
            'Saved simultaneous profile-support proof differs')
    require(cfg.get('inactive_profile_order') == 'anchor20-profile27-rc-both-coordinates-raw4-active-support'
            and cfg.get('inactive_collector_order') == 'existing-pool-collector-support-left-before-right-diagonal-once',
            'Simultaneous witness-support declaration absent')
    reverse_gate = check_reverse_profile_run_gate(rd, cfg['reverse_profile_gate'])
    require(enc(reverse_gate) == enc(cfg['sources']['reverse_profile_lean_gate']),
            'Saved canonical reverse-collector proof differs')
    require(cfg.get('reverse_profile_order') == 'source-set-major-a-b-then-target-input-major-a-b-output-order',
            'Canonical reverse-collector order differs')
    strengthened_gate = check_strengthened_run_gate(rd, cfg['profile_strengthened_gate'])
    require(enc(strengthened_gate) == enc(cfg['sources']['profile_strengthened_lean_gate'])
            and cfg.get('profile_strengthened_order') == 'cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection',
            'Simultaneous strengthened-witness proof/control binding differs')
    image_gate = check_image_run_gate(rd, cfg['transition_image_gate'])
    require(enc(image_gate) == enc(cfg['sources']['transition_image_lean_gate'])
            and cfg.get('transition_image_order') == 'existing-strengthened-then-image-definitions-input-output-projections',
            'Accepted transition-image proof/control binding differs')
    require(cfg.get('full_original_closure') is True and cfg.get('four_case_constraints') is False
            and cfg.get('native_proof_logging') is True,
            'Full-closure query declaration absent')
    require(cfg['states'] == 36, 'Direct36 state count differs')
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
    require(closure.get('closure_clauses') == 15247441 and closure.get('states') == 36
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
    require(extension['global_safety']['clauses'] == 75*36**2+12*36+1
            and extension['prefix_exclusions']['clauses'] == 213
            and extension['four_cases'] == {'applied': False, 'reason': '21-state theorem is inapplicable at36'},
            'A required necessary-constraint block is incomplete')
    require(enc(extension.get('anchored_successor_order')) == enc({
        'schema': 'p196-original-anchor20-symbol19-prefix-seen-v1',
        'states': 36, 'anchor_labels': 20, 'pair_symbols': 19, 'scan_length': 380,
        'scan_order': 'source-major:19*source+symbol',
        'clause_families': {'initial': 16, 'forward': 6080, 'destination': 6080,
                            'reverse': 6080, 'predecessor': 5700},
        'clauses': 23956, 'new_variables': 6096, 'new_transition_variables': 0,
        'state_reachability_requirement': False,
        'unused_state_occurrence_requirement': False,
        'original_transition_and_final_constraints_replaced': False,
        'solver_calls': 0,
        'lean_normalization_and_equivalence_required_before_dispatch': True,
        'lean_theorem_asserted_by_this_program': False}),
        'Exact anchored-successor constraint block is incomplete')
    require(enc(extension.get('reachable_cutoff_order')) == enc({'schema': 'p196-original-anchor20-symbol19-reachable-cutoff-v1',
 'states': 36,
 'anchor_labels': 20,
 'pair_symbols': 19,
 'order': 'anchor20-symbol19-reachable-prefix-first-occurrence',
 'cutoff_interval': [20, 36],
 'cutoff_fixed_in_advance': False,
 'cutoff_membership_tag': 'P196AnchoredReachableCutoffV1',
 'cutoff_membership_key': ['P196AnchoredReachableCutoffV1', 'q'],
 'clause_families': {'cutoff_prefix': 15,
                     'upward_closure': 8360,
                     'earlier_source_discovery': 16,
                     'reachable_predecessor': 4560},
 'clauses': 12951,
 'literals': 2460166,
 'maximum_clause_length': 685,
 'new_variables': 16,
 'new_transition_variables': 0,
 'new_prefix_seen_variables': 0,
 'anchor_clauses_reemitted': 0,
 'all_states_reachable_requirement': False,
 'unreachable_tail_outgoing_constraints': False,
 'unused_state_occurrence_requirement': False,
 'original_transition_and_final_constraints_replaced': False,
 'native_query_calls': 0,
 'solver_solve_calls': 0,
 'actual_reachable_and_joint_bridge_gates_required_before_dispatch': True,
 'original_candidate_checks_still_required': True,
 'lean_theorem_asserted_by_this_program': False}),
            'Exact reachable-cutoff constraint block is incomplete')
    require(enc(extension.get('inactive_tail_order')) == enc({'schema': 'p196-original-anchor20-symbol19-slot11-inactive-tail-v1',
 'states': 36,
 'anchor_labels': 20,
 'pair_symbols': 19,
 'final_slots': 11,
 'order': 'anchor20-symbol19-slot11-inactive-tail-reset-start0',
 'cutoff_interval': [20, 36],
 'cutoff_fixed_in_advance': False,
 'cutoff_membership_tag': 'P196AnchoredReachableCutoffV1',
 'tail_transition_destination': 0,
 'tail_final_value': False,
 'clause_families': {'inactive_transition': 304, 'inactive_final': 176},
 'clauses': 480,
 'literals': 960,
 'maximum_clause_length': 2,
 'new_variables': 0,
 'new_transition_variables': 0,
 'new_final_variables': 0,
 'new_cutoff_variables': 0,
 'parent_clauses_reemitted': 0,
 'all_states_reachable_requirement': False,
 'unused_state_occurrence_requirement': False,
 'original_transition_and_final_constraints_replaced': False,
 'original_native_closure_and_safety_constraints_replaced': False,
 'native_query_calls': 0,
 'solver_solve_calls': 0,
 'actual_inactive_tail_and_native_witness_gates_required_before_dispatch': True,
 'original_candidate_checks_still_required': True,
 'concrete_CNF_completeness_claimed': False,
 'lean_theorem_asserted_by_this_program': False}),
            'Exact inactive-tail constraint block is incomplete')
    require(enc(extension.get('inactive_profile_support')) == enc({'actual_profile_witness_gate_required_before_dispatch': True,
 'all_states_reachable_requirement': False,
 'anchor_labels': 20,
 'clause_families': {'rc_left': 15552, 'rc_right_off_diagonal': 15120, 'safety_raw': 64},
 'clauses': 30736,
 'collector_zero_propagation_claimed': False,
 'concrete_CNF_completeness_claimed': False,
 'cutoff_fixed_in_advance': False,
 'cutoff_interval': [20, 36],
 'cutoff_membership_tag': 'P196AnchoredReachableCutoffV1',
 'diagonal_duplicate_clauses_omitted': 432,
 'guard_form': 'active(coordinate) OR NOT existing_witness',
 'lean_theorem_asserted_by_this_program': False,
 'literals': 61472,
 'maximum_clause_length': 2,
 'monitor_states': 4,
 'native_profile_states': 27,
 'native_query_calls': 0,
 'native_states': 45,
 'new_collector_variables': 0,
 'new_cutoff_variables': 0,
 'new_transition_variables': 0,
 'new_variables': 0,
 'order': 'anchor20-profile27-rc-both-coordinates-raw4-active-support',
 'original_candidate_checks_still_required': True,
 'original_closure_safety_seed_constraints_replaced': False,
 'parent_clauses_reemitted': 0,
 'raw_coordinates': ['a'],
 'rc_coordinates': ['a', 'b'],
 'schema': 'p196-original-anchor20-profile27-inactive-rc-raw-v1',
 'solver_solve_calls': 0,
 'states': 36}),
            'Exact Rc/raw support block is incomplete')
    require(enc(extension.get('inactive_collector_support')) == enc({'all_states_reachable_requirement': False,
 'allocated_inventory': {'FcFinal': 684, 'SuGroup': 15552, 'SuY': 75168, 'SuZ': 321408},
 'anchor_labels': 20,
 'automatic_collector_zero_propagation_claimed': False,
 'clause_families': {'FcFinal': 304, 'SuGroup': 13632, 'SuY': 65888, 'SuZ': 281728},
 'clauses': 361552,
 'concrete_CNF_completeness_claimed': False,
 'cutoff_fixed_in_advance': False,
 'cutoff_interval': [20, 36],
 'diagonal_duplicates_omitted': 5088,
 'guard_form': 'active(coordinate) OR NOT existing_collector',
 'lean_theorem_asserted_by_this_program': False,
 'literals': 723104,
 'maximum_clause_length': 2,
 'native_query_calls': 0,
 'new_variables': 0,
 'order': 'existing-pool-collector-support-left-before-right-diagonal-once',
 'original_candidate_checks_still_required': True,
 'original_constraints_replaced': False,
 'parent_clauses_reemitted': 0,
 'route_singleton_aliases_retained': 4,
 'same_profile_witness_1_9_gate_required_before_dispatch': True,
 'schema': 'p196-original-inactive-profile-collector-support-v1',
 'simultaneous_supported_witness_required': True,
 'singleton_keys_allocated': 0,
 'solver_calls': 0,
 'source_singleton_aliases_retained': 26,
 'states': 36}),
            'Exact collector support block is incomplete')
    require(enc(extension.get('reverse_profile_collectors')) == enc({'all_states_reachable_requirement': False,
 'clause_families': {'route_reverse': 75168, 'source_reverse': 15552},
 'clauses': 90720,
 'concrete_CNF_completeness_claimed': False,
 'existing_forward_collector_clauses_retained': True,
 'existing_profile_inventory': {'Rc': 34992,
                                'SuGroup': 15552,
                                'SuY': 75168,
                                'SuZ': 321408},
 'lean_theorem_asserted_by_this_program': False,
 'literal_families': {'route_reverse': 476928, 'source_reverse': 47952},
 'literals': 524880,
 'maximum_clause_length': 12,
 'native_query_calls': 0,
 'new_lean_clause_correspondence_gate_required_before_dispatch': True,
 'new_variables': 0,
 'order': 'source-set-major-a-b-then-target-input-major-a-b-output-order',
 'original_candidate_checks_still_required': True,
 'original_constraints_replaced': False,
 'parent_clauses_reemitted': 0,
 'retained_quotient_table_sha256': '5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86',
 'route_singleton_aliases_retained': 4,
 'same_profile_witness_1_9_gate_required_before_dispatch': True,
 'schema': 'p196-original-canonical-reverse-profile-collectors-v1',
 'simultaneous_canonical_supported_witness_required': True,
 'singleton_keys_allocated': 0,
 'singleton_tautologies_emitted': 0,
 'solver_calls': 0,
 'source_singleton_aliases_retained': 26,
 'states': 36}),
            'Exact canonical reverse-collector block is incomplete')
    check_transition_image_extension_records(extension, query['total_clauses'], query['total_variables'])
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
