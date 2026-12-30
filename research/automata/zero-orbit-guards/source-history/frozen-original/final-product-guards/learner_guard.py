"""Install the proven necessary preflight on an already-final transition table.

Usage in the existing launcher, after importing its search module:
    from learner_guard import install
    install(search_module, table_stage="final_product")
    search_module.search(args)

This changes only that loaded module's native_completion callback. It neither
starts a search nor changes any original script, saved query, or candidate.
The original callback is called once when the necessary guards survive.
"""
import hashlib
import json
from pathlib import Path
from matrix_guard import load_matrix, preflight

def _require_final_stage(table_stage):
    if table_stage != 'final_product':
        raise ValueError('Only final product tables are supported; a raw learner can be repaired by refinement.')

def install(module, *, table_stage):
    _require_final_stage(table_stage)
    original = getattr(module, 'native_completion', None)
    if not callable(original):
        raise TypeError('Only the legacy native_completion interface is supported, not solve_terminals.')
    if getattr(original, '_manager529_necessary_guard', False):
        return

    def guarded(args, matrix, negatives, result, product_cap=3000000):
        matrix = Path(matrix)
        outcome = preflight(load_matrix(matrix))
        with matrix.open('rb') as stream:
            stamp = hashlib.file_digest(stream, 'sha256').hexdigest()
        outcome.update(matrix_sha256=stamp, matrix_bytes=matrix.stat().st_size,
                       initial_state=0, alphabet_size=19, table_stage='final_product')
        evidence = Path(args.work) / ('necessary-guard-' + stamp + '.json')
        evidence.parent.mkdir(parents=True, exist_ok=True)
        evidence.write_text(json.dumps(outcome, indent=2) + '\n')
        result['necessary_guard'] = dict(status=outcome['status'],
                                         evidence=evidence.name,
                                         zero_states_tested=outcome['zero_states_tested'])
        if outcome['status'] == 'REFUTED':
            result.update(status='REFUTED', proof=outcome['proof'])
            return
        return original(args, matrix, negatives, result, product_cap)

    guarded._manager529_necessary_guard = True
    module.native_completion = guarded

def add_split_constraint(outcome, add, *, table_stage):
    """Constrain the SAME final transition table that preflight tested.

    add(left, right) must assert distinct states after these coefficient words.
    Projection into raw learner variables needs a separate soundness argument.
    Such projection is not supported by this API.
    """
    _require_final_stage(table_stage)
    if outcome['status'] != 'REFUTED':
        return False
    if outcome['reason'] == 'fork79':
        left, right = outcome['left'], outcome['right']
    else:
        left, right = outcome['positive'], outcome['negative']
    left, right = list(left), list(right)
    while left and right and left[-1] == right[-1]:
        left.pop()
        right.pop()
    return add(''.join(chr(97+x) for x in left),
               ''.join(chr(97+x) for x in right))
