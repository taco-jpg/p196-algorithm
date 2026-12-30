"""Optional width32 U5 phase-zero residue filter.

The residue condition is an application of established alternating-charge
machinery. Install only after the companion U5Mod11 Lean endpoint passes
the repository verification gate. A SAT model still needs the full cycle proof.
"""
import hashlib
import json
from u5_cut_interfaces import derive

EXPECTED_INTERFACES_SHA256 = '1afae8f9d38a8542cd25876f79e20ecd71c67bb7c9df4a374f0d0380fb189996'
PHASE_ZERO_RESIDUES = (9, 7, 7, 9, 1)


def add_filter(E, X, L, H, target, selector):
    assert len(X) == 124 and all(len(row) == 32 for row in X)
    data = derive(target)
    digest = hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()
    assert digest == EXPECTED_INTERFACES_SHA256, 'Uncertified U5 target.'
    assert selector.interfaces == data['interfaces']
    selector.attach(E)
    old_variables, old_clauses = E.nv, E.nc
    prefix = E.const(11, 0)
    for index, coefficient in enumerate(X[0]):
        assert len(coefficient) == 19
        following = E.varlits(11)
        E.amo(following)
        E.add(following)
        sign = 1 if index % 2 == 0 else -1
        for residue, previous_literal in enumerate(prefix):
            for value, coefficient_literal in enumerate(coefficient):
                E.add([-previous_literal, -coefficient_literal,
                       following[(residue + sign * value) % 11]])
        prefix = following
    for selected, residue in zip(selector.literals, PHASE_ZERO_RESIDUES):
        E.add([-selected, prefix[residue]])
    return {
        'extension': 'phase0_mod11',
        'width': 32,
        'phase': 0,
        'residues_by_global_cut': list(PHASE_ZERO_RESIDUES),
        'variables_added': E.nv - old_variables,
        'clauses_added': E.nc - old_clauses,
        'target_interfaces_sha256': digest,
        'proof_module': 'P196.Periodic.Bulk.ConditionalInterface124.Mod11',
        'proof_gate': 'Install only after official Lean verification of the physical-prefix endpoint.',
        'scope': 'Necessary residue condition only; no existence or exclusion conclusion.'
    }
