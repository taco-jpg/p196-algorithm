"""Read-only integrity checks for warm ICE attempt records; no SAT imports."""
import gzip
import json
from pathlib import Path
from resume_protocol import enc, require, sha, variable_top

PROTOCOL = 'warm-ice-one-owned-attempt-v3'


from sparse_dataset_journal import read_dataset_bytes


def validate_config(cfg, prefixes=None):
    require(cfg.get('protocol') == PROTOCOL, 'Wrong warm ICE record protocol')
    require(cfg.get('base') == 10 and cfg.get('seed') == 196, 'Wrong actual seed/base')
    require(type(cfg.get('states')) is int and cfg['states'] >= 20, 'Invalid total state count')
    require(cfg.get('states_include_all_pair_reading_states') is True and cfg.get('required_sink') is False,
            'Changed pair-state convention')
    labels = cfg.get('prefix_labels')
    require(type(labels) is list and len(labels) == 20 and labels[0] == [], 'Wrong prefix labels')
    require(all(type(p) is list and all(type(a) is int and 0 <= a <= 18 for a in p) for p in labels),
            'Invalid pair-prefix alphabet')
    require(len(set(map(tuple, labels))) == 20, 'Duplicate pinned prefixes')
    if prefixes is not None:
        require(labels == [[]] + [p for p in prefixes if p], 'Prefix pins differ from certificate')


def validate_model(model, cfg):
    n = cfg['states']
    require(type(model) is dict and model.get('base') == 10 and model.get('k') == n,
            'Candidate size/base differs')
    d, f = model.get('delta'), model.get('accept')
    require(type(d) is list and len(d) == n and type(f) is list and len(f) == n,
            'Wrong candidate row count')
    for row in d:
        require(type(row) is list and len(row) == 19 and
                all(type(q) is int and 0 <= q < n for q in row), 'Invalid transition row')
    for row in f:
        require(type(row) is list and len(row) == 11 and all(type(x) is bool for x in row),
                'Invalid terminal row')
    require(f[d[0][7]][10], 'Actual196 seed is rejected')
    for label, prefix in enumerate(cfg['prefix_labels']):
        q = 0
        for a in prefix:
            q = d[q][a]
        require(q == label, 'Candidate violates pinned prefix state')


def read_candidate(rd, cfg, iteration, query_hash):
    path = Path(rd)/'candidates'/f'{iteration:06d}.json'
    raw = path.read_bytes(); candidate = json.loads(raw)
    require(candidate.get('config_sha256') == sha(enc(cfg)), 'Candidate config mismatch')
    require(candidate.get('iteration') == iteration and candidate.get('query_sha256') == query_hash,
            'Candidate query identity mismatch')
    require(candidate.get('model_sha256') == sha(enc(candidate.get('model'))), 'Candidate model hash mismatch')
    validate_model(candidate['model'], cfg)
    return candidate, raw


def audit_history(rd, cfg):
    """Verify every fully committed logical query, without restarting its solver."""
    rd = Path(rd); config_hash = sha(enc(cfg))
    paths = sorted((rd/'queries').glob('*.json.gz'))
    require(paths, 'Terminal record has no saved query')
    parent = None; clauses = variables = 0; rows = []; commits = []
    for i, path in enumerate(paths):
        require(path.name == f'{i:06d}.json.gz', 'Missing logical query fragment')
        raw = gzip.decompress(path.read_bytes()); fragment = json.loads(raw)
        require(fragment.get('iteration') == i and fragment.get('config_sha256') == config_hash,
                'Query fragment identity mismatch')
        require(fragment.get('parent_sha256') == parent, 'Query fragment hash chain broke')
        variables = variable_top(fragment['variables'], variables)
        require(all(type(c) is list and all(type(x) is int and x != 0 and abs(x) <= variables for x in c)
                    for c in fragment['clauses']), 'Invalid saved CNF literal')
        clauses += len(fragment['clauses'])
        require(fragment.get('total_clauses') == clauses and fragment.get('total_variables') == variables,
                'Cumulative query counts differ')
        query_hash = sha(raw)
        dataset_raw = read_dataset_bytes(rd,i)
        dataset = json.loads(dataset_raw)
        commit = json.loads((rd/'query_commits'/f'{i:06d}.json').read_text())
        for key, value in dict(iteration=i, config_sha256=config_hash, query_sha256=query_hash,
                               dataset_sha256=sha(dataset_raw), total_clauses=clauses,
                               total_variables=variables).items():
            require(commit.get(key) == value, 'Query commit mismatch: ' + key)
        require(dataset.get('config_sha256') == config_hash and dataset.get('query_sha256') == query_hash
                and dataset.get('cumulative_refinements') == i and dataset.get('variables') == variables
                and dataset.get('clauses') == clauses and dataset.get('states') == cfg['states']
                and dataset.get('base') == 10 and dataset.get('seed') == 196,
                'Saved dataset belongs to another query')
        require(commit.get('exact_native_resume_available') is False and commit.get('lean_theorem') is False,
                'Query commit overstates result/resume scope')
        rows.append((fragment, query_hash)); commits.append(commit); parent = query_hash
    require(json.loads((rd/'checkpoint.json').read_text()) == commits[-1],
            'Saved cursor is not the latest complete logical query')
    refinements = sorted((rd/'refinements').glob('*.json'))
    require(len(refinements) == len(rows)-1, 'Missing or extra committed refinement')
    for i, path in enumerate(refinements):
        require(path.name == f'{i:06d}.json', 'Refinement history gap')
        record = json.loads(path.read_text()); following, next_hash = rows[i+1]
        candidate, candidate_raw = read_candidate(rd,cfg,i,rows[i][1])
        require(record.get('config_sha256') == config_hash and record.get('iteration') == i
                and record.get('query_sha256') == rows[i][1]
                and record.get('next_query_sha256') == next_hash,
                'Refinement query identity mismatch')
        require(record.get('candidate_sha256') == sha(candidate_raw)
                and record.get('model_sha256') == candidate['model_sha256'],
                'Refinement candidate identity mismatch')
        for left, right in [('added_clauses','clauses'),('new_variables','variables'),
                            ('total_clauses','total_clauses'),('total_variables','total_variables')]:
            require(record.get(left) == following[right], 'Refinement/query delta mismatch: ' + left)
        require(type(record.get('new_negative_chains')) is list, 'Refinement lost its negative evidence')
    return dict(iteration=len(rows)-1, query_sha256=parent, total_clauses=clauses,
                total_variables=variables, config_sha256=config_hash)


def checked_terminal(rd, cfg):
    rd = Path(rd)
    terminal = json.loads((rd/'terminal.json').read_text())
    history = audit_history(rd,cfg)
    require(all(terminal.get(k) == v for k,v in history.items()), 'Terminal logical cursor mismatch')
    require(terminal.get('lean_theorem') is False, 'Computed terminal cannot be a Lean theorem')
    outcome = terminal.get('outcome')
    require(outcome in ['UNSAT_COMPUTED_UNFORMALIZED','CANDIDATE_EXACT_CHECK_PASSED'],
            'Unknown terminal outcome')
    if outcome == 'CANDIDATE_EXACT_CHECK_PASSED':
        candidate, raw = read_candidate(rd,cfg,history['iteration'],history['query_sha256'])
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
    return terminal
