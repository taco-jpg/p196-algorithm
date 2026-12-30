"""Versioned optional U5 verified-constraints bundle.

The standalone residue encoder below is preserved unchanged; the public
callback explicitly composes it with second-column domain units. Install
only after both Lean endpoints and the independent bundle audit pass.
A SAT model still needs the full cycle proof.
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


add_mod11_filter = add_filter


def add_filter(E,X,L,H,target,selector):
    from pathlib import Path
    import second_column_filter
    f2data=second_column_filter.validated_data(X,target)
    old_variables,old_clauses=E.nv,E.nc
    modular=add_mod11_filter(E,X,L,H,target,selector)
    modular.update(component='phase0_mod11',proof_endpoint='U5Mod11.physical_prefix_phase_zero',
                   target_data_sha256=f2data['target_sha256'],
                   standalone_source_sha256=hashlib.sha256(Path(__file__).with_name('phase0_mod11_filter.standalone.py').read_bytes()).hexdigest())
    second=second_column_filter.add_filter(E,X,L,H,target,selector)
    return dict(extension='u5_verified_constraints_v1',transport_name='phase0_mod11',
                components=[modular,second],
                variables_added=E.nv-old_variables,clauses_added=E.nc-old_clauses,
                bundle_source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                proof_gate='Requires both official Lean endpoints and the independent bundle audit.',
                scope='Explicit mod11 plus F2-domain bundle; no existence or exclusion conclusion.')
