"""Recover the exact compact certificate from retained, already computed data.
This performs no reverse-add trajectory and no distinction search.
The recovered bytes must match the previously recorded SHA256 exactly.
"""
from pathlib import Path
import argparse
import base64
import gzip
import hashlib
import json

EXPECTED_CERT = '171f1b318f51d2040f92f56d85f51c9a87949aeafdc96abd5a7c7f6f03061d12'
EXPECTED_SAMPLES = '2e1c52854d1b51219c3d731efc3bc835ac20eecef5ef797794ba0848ef1b47c8'
EXPECTED_BASE = '50ca9bb6c4347103e1f828e462e317ffe68f5ee31b364abcd72f6d407a2ac4fb'

def digest(b):
    return hashlib.sha256(b).hexdigest()

def decoded(path):
    b = path.read_bytes()
    return gzip.decompress(base64.b64decode(b)) if path.suffix == '.b64' else b

def key(w):
    return tuple(w[0]), w[1]

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--retained', type=Path, required=True)
    parser.add_argument('--samples', type=Path, required=True)
    parser.add_argument('--base', type=Path, required=True)
    parser.add_argument('--original-extractor', type=Path, required=True)
    parser.add_argument('--outdir', type=Path, required=True)
    args = parser.parse_args()
    retained = json.loads(args.retained.read_text())
    sb, bb = decoded(args.samples), decoded(args.base)
    assert digest(sb) == EXPECTED_SAMPLES
    assert digest(bb) == EXPECTED_BASE
    sample, base = json.loads(sb), json.loads(bb)
    assert retained['base_prefixes'] == base['prefixes']
    assert retained['verified_negative_folds'] == [r['fold'] for r in base['termination_chains']]
    assert len(retained['legacy_edges']) == 337
    assert len(retained['vertices']) == 60
    assert len(retained['old_negative_words']) == 1491
    vertices = retained['vertices']
    bidx = [vertices.index(p) for p in base['prefixes']]
    legacy = {tuple(sorted((a,b))): w for a,b,w in retained['legacy_edges']}
    positives = {i:f for i,f in enumerate(retained['first11'])}
    positives.update({r['time']:r['fold'] for r in retained['short_rows']})
    positive_time = {key(f):t for t,f in positives.items()}
    chains = {key(r['fold']): {'integers':r['integers'], 'provenance':'saved31_dataset'}
              for r in sample['negative_chains']}
    for pair,w in sorted(legacy.items()):
        k = key(w['w'])
        if k in chains:
            if chains[k]['provenance'] == 'legacy27_graph':
                assert chains[k]['integers'] == w['chain']
        else:
            chains[k] = {'integers':w['chain'], 'provenance':'legacy27_graph'}
    oldneg = {key(r['fold']):i for i,r in enumerate(base['termination_chains'])}
    old1491 = set(map(key, retained['old_negative_words']))
    negativeheads, rows, queries = {}, [], []

    def add_negative(neg):
        k = key(neg)
        if k not in negativeheads:
            negativeheads[k] = {'index':len(negativeheads), 'fold':neg, **chains[k],
                                'reuse_twenty_negative_index':oldneg.get(k)}
        return negativeheads[k]['index']

    def row(u,v,suffix,center,origin,pair):
        pos,neg = [vertices[u]+suffix,center],[vertices[v]+suffix,center]
        assert key(pos) in positive_time and key(neg) in chains
        return {'positive_prefix':vertices[u], 'negative_prefix':vertices[v],
                'suffix_pairs':suffix, 'ordinary_center':center,
                'positive_time':positive_time[key(pos)], 'positive_fold':pos,
                'negative_fold':neg, 'negative_index':add_negative(neg),
                'origin':origin, 'graph_pair':list(pair)}

    for query,forced in [([6,13],19),([4,11],16),([13],17),([6,10,4,4,6],10)]:
        q = vertices.index(query)
        requirements = []
        for a,b in enumerate(bidx):
            if a == forced:
                continue
            other = b
            if query == [6,10,4,4,6] and a in [16,19]:
                other = vertices.index([4,11] if a == 16 else [6,13])
            pair = tuple(sorted((q,other)))
            if len(queries) < 3:
                w = legacy[pair]
                r = row(w['u'],w['v'],w['s'],w['c'],'legacy',pair)
                assert r['negative_fold'] == w['w']
            else:
                # This selected completion is forced by the saved full time19 word.
                # There is no candidate scan: all19 required pairs are prescribed.
                assert positives[19] == [query,2]
                neg = [vertices[other],2]
                origin = 'new_positive_context' if key(neg) in old1491 else 'new_saved_negative'
                r = row(q,other,[],2,origin,pair)
            number = len(rows)
            rows.append(r)
            requirements.append({'excluded_anchor':a, 'comparison_row':number,
                                 'comparison_other_prefix':vertices[other]})
        queries.append({'prefix':query,'forced_anchor':forced,'requirements':requirements})
    final_index = add_negative([[13,11],None])
    physical = sample['implications'][3050]
    assert physical == [[[18,7],2],[[9,16,11],None]]
    source_pins = {
        'graph': {'path':'defect_research/short_positive_extension19/finite_graph_v3.json',
                  'sha256':'4f5fb3207d6551d8d2e96c9684c1f787fd018f48c8ae9c4d38796fa60f8d2195'},
        'samples': {'path':'native_artifact_recovery/continuation/actual196_after_actions4589_short19_samples.json',
                    'sha256':EXPECTED_SAMPLES},
        'base': {'path':'defect_research/actual196_twenty_prefix_certificate.json','sha256':EXPECTED_BASE},
        'short': {'path':'defect_research/short_positive_extension19/data.json',
                  'sha256':'32f1e797c103b9c6c75e38b456f82b70bbd576fc4ed78db8ea13b080e74cbb4d'}}
    report = {
        'schema':'p196-exact20-contradiction-compact-slice-v1',
        'status':'COMPUTED_SLICE_LEAN_PENDING',
        'source_pins':source_pins,
        'extractor_sha256':digest(args.original_extractor.read_bytes()),
        'base_prefixes':base['prefixes'],
        'queries':queries,
        'comparisons':rows,
        'negative_witnesses':list(negativeheads.values()),
        'positive_times':sorted({r['positive_time'] for r in rows}|{19}),
        'closure_edge':{'saved_implication_index':3050,'source':physical[0],'target':physical[1]},
        'final_rejected_negative_index':final_index,
        'assumptions':['Original DFA with exactly20 TOTAL pair states',
                       'Original FinitePrefixCertificate.Closed',
                       'Original FinitePrefixCertificate.Safe',
                       'Acceptance of actual196 seed ([7],some18)'],
        'proof_outline':[
            'Reuse existing20-prefix injectivity and finite state coverage.',
            'Use19 recorded inequalities each to force runs of [6,13],[4,11],[13] to anchors19,16,17 respectively.',
            'Use17 direct anchor inequalities plus the two established substitute-prefix identities to force run(time19 prefix) to anchor10=[18,7].',
            'Actual time19 acceptance at ordinary center2 transfers to ([18,7],2).',
            'Saved physical edge3050 and original Closed force acceptance of ([9,16,11],none).',
            'run([13])=run([9,16]) transfers the same suffix11 acceptance to ([13,11],none), contradicting its saved terminating witness.'],
        'new_trajectories':0,'new_solver_calls':0,'long_checkpoint_acceptance_required':False}
    assert len(rows) == 76 and len(negativeheads) == 74
    assert sum(r['reuse_twenty_negative_index'] is not None for r in negativeheads.values()) == 31
    assert sum(len(r['integers'])-1 for r in negativeheads.values()) == 234
    payload = (json.dumps(report,indent=2)+'\n').encode()
    args.outdir.mkdir(parents=True,exist_ok=True)
    actual = digest(payload)
    record = {'expected_certificate_sha256':EXPECTED_CERT,'reconstructed_certificate_sha256':actual,
              'match':actual==EXPECTED_CERT,'retained_input_sha256':digest(args.retained.read_bytes()),
              'original_extractor_sha256':digest(args.original_extractor.read_bytes()),
              'samples_sha256':EXPECTED_SAMPLES,'base_sha256':EXPECTED_BASE,
              'legacy_comparisons_reused':57,'prescribed_time19_completions':19,
              'new_trajectory_steps':0,'new_distinction_searches':0,'sat_solver_calls':0}
    (args.outdir/'recovery_receipt.json').write_text(json.dumps(record,indent=2)+'\n')
    if actual != EXPECTED_CERT:
        (args.outdir/'certificate.recovery_failed.json').write_bytes(payload)
        raise RuntimeError('Exact certificate reconstruction hash mismatch; do not promote')
    with (args.outdir/'certificate.json').open('xb') as f:
        f.write(payload)
    print(json.dumps(record,indent=2))

if __name__ == '__main__':
    main()
