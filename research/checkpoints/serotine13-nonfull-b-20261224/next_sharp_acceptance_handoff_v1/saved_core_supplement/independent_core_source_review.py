#!/usr/bin/env python3
"""Read-only literal/type comparison; no graph evaluation or native Lean work."""
from pathlib import Path
import ast
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
SOURCE_SHA = 'c69d090b8a039bd860dd03276f9ad5fd992dc3018ec245c1935d6a2958616265'
AUDIT_SHA = '55af896b2127c5dc3bf355bb81bdf9a85613fcaa782c59f22f06293f6bdb3596'
RANK_SHA = '0455c5128de24b6ac7b0593c7cd80e18e03f906a2a0e484ceb3d0181eafbf6cb'
SPEC_SHA = 'dd0e6c60a2dda114b45112006d2db63b96dbfa682e7505fb3fa042df81087147'


def read(name, expected):
    raw = (BASE / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected
    return raw.decode()


def squish(text):
    return re.sub(r'\s+', ' ', text).strip()


def main():
    source = read('BThirteenthSavedWidth22Core.lean.txt', SOURCE_SHA)
    audit = read('BThirteenthSavedWidth22Core.ImportedAudit.lean.txt', AUDIT_SHA)
    rank_data = json.loads(read('result/rank_certificate.json', RANK_SHA))
    read('BThirteenthLargeWidthSearchSpec.lean.txt', SPEC_SHA)
    matched = {}
    for local, saved in [('physicalNodes', 'physical_node_ids'),
                         ('originalEdgeIds', 'original_edge_ids'),
                         ('ranks', 'ranks'), ('edges', 'labelled_local_edges')]:
        literal = re.search(r'\bdef ' + local + r'\s*:.*?:=\s*(\[.*?\])', source, re.S).group(1)
        value = ast.literal_eval(literal)
        if local == 'edges':
            value = [list(x) for x in value]
        assert value == rank_data[saved]
        matched[local] = len(value)
    endpoints = ['rank_certificate', 'walk_length_le_sixteen',
                 'no_seventeen_saved_core_walk', 'no_qualified_saved_core_walk']
    examples = re.findall(r'^example\b(.*?)\s*:=', audit, re.S | re.M)
    assert len(examples) == len(endpoints) == 4
    for name, example in zip(endpoints, examples):
        header = re.search(r'^theorem ' + name + r'\b(.*?)\s*:=', source, re.S | re.M).group(1)
        assert squish(header) == squish(example), name
    printed = re.findall(r'^#print axioms (\S+)\s*$', audit, re.M)
    assert printed == ['P196Research13.BThirteenthSavedWidth22Core.' + x for x in endpoints]
    result = {
        'status': 'INDEPENDENT_SOURCE_API_AND_FULL_TYPE_REVIEW_PASSED_NATIVE_PENDING',
        'source_sha256': SOURCE_SHA, 'audit_sha256': AUDIT_SHA,
        'rank_data_sha256': RANK_SHA, 'pending_spec_source_sha256': SPEC_SHA,
        'full_type_examples_exact': 4, 'audited_endpoints': printed,
        'literal_tables_match_saved_rank_data': matched,
        'mathematical_review': [
            'Edge is precisely membership in the displayed finite labelled list, with Fin94 source and target; triple projections select source and target correctly.',
            'The closed rank certificate requests rank<=16 and rank(source)+1<=rank(target) for every displayed edge index. Its finite decision procedure remains pending kernel verification.',
            'The private edge lemma transports those inequalities through the exact list-entry equality. Walk induction preserves the same input-label list and yields length<=rank at the endpoint.',
            'The public length<=16 theorem follows by transitivity. A length>=17 premise is contradictory.',
            'The final theorem requires depthCap=min24(word.length). The length bound makes depthCap=24 impossible, so the cap24 Boolean predicate reduces to false. It does not assert a physical-state/vertex correspondence.',
            'All four imported examples repeat the complete public theorem types. Their proof binders are used in the theorem applications; no demonstrated unused-Pi-binder warning pattern occurs.',
        ],
        'scope_qualifications': [
            'Physical node IDs and original edge IDs are preserved provenance labels; no theorem in this module proves extraction from the full saved physical graph.',
            'The finite core is explicitly displayed. No physical graph completeness, future-edge exclusion, original196 membership/exclusion, or resolution of P196 is claimed.',
            'The imported LargeWidthSearchSpec is itself pending native verification; this review does not create an accepted object.',
        ],
        'new_graph_or_mask_queries': 0, 'physical_transition_evaluations': 0,
        'numeric_orbit_evaluations': 0, 'native_processes': 0,
        'source_or_audit_mutations': 0,
        'concrete_blocker_found': False,
    }
    path = BASE / 'independent_core_source_review.json'
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'receipt': str(path),
                      'receipt_sha256': hashlib.sha256(path.read_bytes()).hexdigest()}, indent=2))


if __name__ == '__main__':
    main()
