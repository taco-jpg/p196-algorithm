"""Saved complete-query audit for an UNKNOWN original First38 run.

Derived from the unchanged direct38_records.audit_history body. The only
semantic omission is the final completed native-proof capture requirement;
UNKNOWN cannot supply that completion. No candidate or UNSAT is accepted here.
"""
import json
from pathlib import Path
from resume_protocol import enc, require, sha
from warm_ice_records_sparse import validate_config
from sparse_dataset_journal import read_dataset_bytes
from direct_query_stream import scan_query
from incoming_profile_gate import check_run_gate

def audit_unknown_history(rd, cfg):
    rd = Path(rd)
    validate_config(cfg)
    proof_gate = check_run_gate(rd, cfg['incoming_profile_gate'])
    require(proof_gate == cfg['sources']['incoming_profile_lean_gate'], 'Saved universal closure gate differs')
    require(cfg.get('full_original_closure') is True and cfg.get('four_case_constraints') is False
            and cfg.get('native_proof_logging') is True,
            'Full-closure query declaration absent')
    require(cfg['states'] == 38, 'Direct38 state count differs')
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
    require(closure.get('closure_clauses') == 17883941 and closure.get('states') == 38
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
    require(extension['global_safety']['clauses'] == 75*38**2+12*38+1
            and extension['prefix_exclusions']['clauses'] == 213
            and extension['four_cases'] == {'applied': False, 'reason': '21-state theorem is inapplicable at38'},
            'A required necessary-constraint block is incomplete')
    return history
