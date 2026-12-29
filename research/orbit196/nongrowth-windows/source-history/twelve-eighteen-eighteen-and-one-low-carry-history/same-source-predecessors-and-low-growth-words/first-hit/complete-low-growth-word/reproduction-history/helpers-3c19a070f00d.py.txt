#!/usr/bin/env python3
"""Complete immutable source/native handoff; this builder never invokes Lean.

Existing object bytes are read only for identities. Historical executions and
uncompiled-source qualifications remain separate from current native success.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
ROOT = BASE.parent
SOURCE = next((BASE / 'sources/P196').glob('*.lean'))
MODULE = 'P196.' + SOURCE.stem
NS = SOURCE.stem
ATTEMPT = BASE / 'attempt003'
OUT = BASE / 'packet'


def pin(b):
    return {'blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b)}


def enc(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2) + '\n').encode()


def declarations(text, namespace):
    matches = list(re.finditer(r'^(?:(private)\s+)?(def|theorem|structure)\s+(\w+)\b', text, re.M))
    stop = text.index('\n#print axioms ')
    out = []
    for i, m in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else stop
        span = text[m.start():end]
        delimiter = ' where' if m[2] == 'structure' else ' :='
        head = span[:span.index(delimiter)]
        out.append({'name': m[3], 'qualified_name': namespace + '.' + m[3], 'kind': m[2],
                    'visibility': 'private' if m[1] else 'public',
                    'start_byte': len(text[:m.start()].encode()), 'end_byte': len(text[:end].encode()),
                    'complete_header': head, 'complete_span': span,
                    'header_identity': pin(head.encode()), 'span_identity': pin(span.encode())})
    return out


def paths():
    out = {'source': SOURCE, 'source_frozen_at_strict_start': ATTEMPT / SOURCE.name,
           'native_closure_original': BASE / 'reports/import-closure.json',
           'closure_correction': BASE / 'reports/complete-import-metadata-correction.json',
           'dedup_qualification': BASE / 'reports/current-dedup-qualification.json',
           'endpoints': BASE / 'reports/current-endpoints.json', 'driver': BASE / 'run_candidate.py',
           'plan': ATTEMPT / 'plan.json', 'result': ATTEMPT / 'result.json',
           'raw_new_object': ATTEMPT / 'candidate.olean',
           'imported_audit_source': ATTEMPT / 'ImportedAudit.lean',
           'parent_root_peer': ROOT / 'orbit-global-k1-word002/reports/parent-current-root-peer.json',
           'parent_additive_qualification': ROOT / 'orbit-global-k1-constraints001/publication/current-root-peer-qualification.json',
           'parent_native_result': ROOT / 'orbit-global-k1-constraints001/attempt001/result.json'}
    for stage in ['strict', 'official-replay', 'imported-axioms']:
        out[stage + '_receipt'] = ATTEMPT / (stage + '.json')
        out[stage + '_log'] = ATTEMPT / (stage + '.log')
    closure = json.loads(out['native_closure_original'].read_bytes())
    for row in closure['rows']:
        for kind in ['source', 'object']:
            out['input_' + kind + ':' + row['module']] = Path(row[kind + '_path'])
    for p in sorted((BASE / 'reports').iterdir()):
        if p.is_file() and p not in out.values():
            out['preparation:' + p.name] = p
    for directory in sorted(BASE.glob('attempt*')):
        if directory != ATTEMPT and directory.is_dir():
            for p in sorted(directory.iterdir()):
                if p.is_file() and p.suffix in ['.json', '.log', '.lean']:
                    out['historical:' + directory.name + '/' + p.name] = p
    qual = json.loads(out['dedup_qualification'].read_bytes())
    for role, row in qual['bounded_current_checkout_inputs'].items():
        out['historical_overlap:' + role] = Path(row['path'])
    return out


def build(raw):
    src = raw['source'].decode()
    result, plan, closure, correction, dedup = [json.loads(raw[x]) for x in
        ['result', 'plan', 'native_closure_original', 'closure_correction', 'dedup_qualification']]
    eps = json.loads(raw['endpoints'])
    parent_peer = json.loads(raw['parent_root_peer'])
    ids = {role: pin(body) for role, body in raw.items()}
    decl = declarations(src, NS)
    parent_text = raw['input_source:P196.Actual196OneGrowthFirstHitNine'].decode()
    parent_decl = declarations(parent_text, 'Actual196OneGrowthFirstHitNine')
    parent_by_name = {x['name']: x for x in parent_decl}
    checks = []

    def ck(name, ok):
        checks.append({'check': name, 'status': 'PASS' if ok else 'FAIL'})

    ck('final source equals frozen strict source', raw['source'] == raw['source_frozen_at_strict_start'])
    ck('whole source bound by plan and result', ids['source'] == plan['source'] == result['source'])
    ck('whole new object exact', ids['raw_new_object'] == result['object'])
    ck('strict replay imported audit all closed', result['status'] == 'PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT')
    ck('same native object unchanged', result['same_object_unchanged'] is True)
    ck('existing objects unchanged', result['inputs_unchanged'] is True)
    ck('three actual existing import rows', len(closure['rows']) == result['input_modules'] == 3)
    ck('native original closure unchanged', ids['native_closure_original'] == plan['input_closure'] == correction['original_frozen_native_closure'])
    ck('actual source import exact', re.findall(r'^import (\S+)$', src, re.M) == plan['imports'] == ['P196.Actual196OneGrowthFirstHitNine'])
    ck('inherited stale descriptive imports explicitly corrected', correction['findings'][1]['current'] == plan['imports'])
    ck('driver binding exact', ids['driver'] == result['driver'])
    ck('whole plan binding exact', ids['plan'] == result['plan'])
    ck('no parent proof replays', plan['historical_proof_replays'] == 0)
    ck('no accepted proof rebuild', closure['accepted_rebuilds'] == result['accepted_rebuilds'] == 0)
    ck('no prior proof decode', closure['new_decodes'] == 0)
    ck('global conjecture unresolved', result['actual196_resolved'] is False)
    ck('no prohibited proof mechanism', not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b', src, re.M))
    printed = [NS + '.' + s for s in re.findall(r'^#print axioms (\w+)$', src, re.M)]
    public = [x['qualified_name'] for x in decl if x['kind'] == 'theorem' and x['visibility'] == 'public']
    ck('all public endpoints printed in order', eps == printed == public)
    ck('exact endpoint count', len(eps) == (7 if NS.endswith('Word') else 2))
    ck('strict imported endpoint maps match', result['strict_axioms'] == result['imported_axioms'] and list(result['strict_axioms']) == eps)
    edges, std = [], []
    for row in closure['rows']:
        for kind in ['source', 'object']:
            ck('whole imported ' + kind + ': ' + row['module'], ids['input_' + kind + ':' + row['module']] == row[kind])
        imports = re.findall(r'^import (\S+)$', raw['input_source:' + row['module']].decode(), re.M)
        ck('all imported defining-source imports: ' + row['module'], imports == row['imports'])
        for imp in imports:
            (edges if imp.startswith('P196.') else std).append([row['module'], imp])
    edges.append([MODULE, 'P196.Actual196OneGrowthFirstHitNine'])
    ck('complete current graph derived from every defining source', edges == correction['complete_current_project_edges'] and std == correction['complete_current_standard_edges'])
    ck('all original input rows preserved', correction['complete_current_rows'] == closure['rows'])
    ck('current actual Root parent review pinned', ids['parent_root_peer'] == correction['current_parent_peer'])
    ck('parent reviewer is Root', parent_peer['reviewer'] == '/root')
    ck('parent canonical adoption not invented', correction['canonical_adoption'] is None)
    ck('historical Criterion is explicitly uncompiled', dedup['old_criterion_status']['status'] == 'SOURCE_COMPLETE_UNCOMPILED_PENDING_R8_DEPENDENCY_INTAKE' and dedup['old_criterion_status']['verification_credit'] == 0)
    ck('no novelty credit invented for old grammar', 'Compiled interface/completion evidence' in dedup['word_scope'])
    ck('old completed History010 modules retained', len(dedup['checked_history010_modules']) == 6)
    for role, p in dedup['bounded_current_checkout_inputs'].items():
        ck('whole historical overlap input: ' + role, ids['historical_overlap:' + role] == {k:p[k] for k in ['blob','sha256','bytes']})
    for i, stage in enumerate(['strict', 'official-replay', 'imported-axioms']):
        rec = json.loads(raw[stage + '_receipt'])
        ck(stage + ' whole receipt bound', rec == result['stages'][i])
        ck(stage + ' successful and bounded', rec['exit_code'] == 0 and rec['status'] == 'PASS' and rec['wall_timeout'] is False and rec['limits'] == closure['limits'])
        ck(stage + ' whole log bound', ids[stage + '_log'] == rec['log_pin'])
    for ep, axs in result['imported_axioms'].items():
        ck('axiom set: ' + ep, len(axs) == len(set(axs)) and set(axs) <= {'propext','Classical.choice','Quot.sound'})
    for row in decl:
        span = raw['source'][row['start_byte']:row['end_byte']]
        ck('complete span: ' + row['qualified_name'], span.decode() == row['complete_span'] and pin(span) == row['span_identity'])
        ck('complete header: ' + row['qualified_name'], row['complete_span'].startswith(row['complete_header']) and pin(row['complete_header'].encode()) == row['header_identity'])
    histories = {r: {'identity': ids[r], 'complete_text': b.decode()} for r,b in raw.items() if r.startswith(('historical:', 'preparation:'))}
    if NS.endswith('Word'):
        dispositions = [
          'The inherited bounded scalar identity removes the two outer carry inputs only when both adjacent source coefficients differ from nine.',
          'Every actual ordinary adjacent emission is low, giving its exact digitWeight bound.',
          'Induction through the same finite word and reflection determine both actual carry ports at each isolated or high-flanked nine.',
          'The forward and converse directions retain admissibility, the exact entire word, all ordinary adjacencies, all nines and both outer columns.',
          'The returned CompleteWordEntry retains the entire original EntryRestrictions and FirstHitSegment, including supplied canonical rows and full maps.',
          'A violating ordinary adjacency contradicts the bound on that same supplied actual row, without an independently chosen occurrence.',
          'The three arithmetic regimes preserve their explicit non-nine and low/high hypotheses.']
    else:
        dispositions = [
          'A growing all-low word headed eighteen has second coefficient exactly zero or nine; both alternatives remain.',
          'The same original first-hit segment forces two preceding nongrowing canonical rows with one correlated v, full maps, equal widths and stated actual ports. The earlier prefix is [4,10+2*v]. No exclusion or Fourteen entrance is asserted.']
    scope = {'author':'/root/orbit_route', 'independent_current_peer':None, 'canonical_adoption':None,
             'native_complete':True, 'global_conjecture_resolved':False, 'complete_k1_exclusion':False,
             'fourteen_entrance':False, 'historical_proof_replays':0, 'accepted_rebuilds':0, 'old_raw_decodes':0,
             'dedup_boundary': dedup, 'resolved_author_metadata_findings': correction['findings'],
             'source_changes_after_final_strict': [], 'parent_review_is_additive':True,
             'old_parent_creation_labels_preserved':True}
    complete_closure = {'schema':'p196.orbit.k1.current-complete-defining-closure.v1',
        'candidate_module':MODULE, 'candidate_source':ids['source'], 'candidate_imports':plan['imports'],
        'complete_rows':closure['rows'], 'complete_project_edges':edges, 'complete_standard_edges':std,
        'native_original_closure':ids['native_closure_original'], 'correction':ids['closure_correction'],
        'current_parent_review':ids['parent_root_peer'], 'current_parent_qualification':ids['parent_additive_qualification']}
    api = {'schema':'p196.orbit.k1.complete-source-api.v1', 'module':MODULE, 'source':ids['source'],
        'complete_source_text':src, 'complete_declarations':decl, 'endpoints':eps,
        'axioms':result['imported_axioms'], 'complete_current_closure':complete_closure,
        'complete_input_defining_sources':[{'module':row['module'], 'source':row['source'], 'object':row['object'],
            'complete_source_text':raw['input_source:' + row['module']].decode(), 'imports':row['imports']} for row in closure['rows']],
        'scope':scope}
    contract = {'schema':'p196.orbit.k1.complete-native-mathematics-contract.v1','module':MODULE,
        'source':ids['source'],'object':ids['raw_new_object'], 'complete_source_api':pin(enc(api)),
        'complete_current_closure':complete_closure, 'complete_native_result':result,
        'complete_original_first_hit_segment':parent_by_name['FirstHitSegment'],
        'complete_original_returned_entry':parent_by_name['EntryRestrictions'],
        'complete_new_definitions_and_records':[x for x in decl if x['kind'] in ['def','structure']],
        'complete_public_endpoint_headers':[x for x in decl if x['kind']=='theorem' and x['visibility']=='public'],
        'mathematical_dispositions':[{'endpoint':ep,'disposition':d}for ep,d in zip(eps,dispositions)],
        'complete_parent_root_peer':parent_peer, 'scope':scope}
    audit = {'schema':'p196.orbit.k1.complete-author-data-audit.v1',
        'status':'PASS' if all(c['status']=='PASS' for c in checks) else 'FAIL',
        'counts':{'data':len(checks),'failures':sum(c['status']!='PASS' for c in checks),'math_dispositions':len(dispositions),'inputs':len(raw)},
        'checks':checks,'contract':pin(enc(contract)),'source_api':pin(enc(api)),
        'candidate_source_changes_after_final_strict':[],'resolved_metadata_findings':correction['findings'],'scope':scope}
    return {'source-api.json':enc(api), 'mathematical-contract.json':enc(contract),
            'author-audit.json':enc(audit), 'complete-history.json':enc(histories),
            'current-import-closure.json':enc(complete_closure)}


def main():
    p=argparse.ArgumentParser();p.add_argument('--reproduce',action='store_true');args=p.parse_args()
    ps=paths();raw={k:p.read_bytes() for k,p in ps.items()};out=build(raw);OUT.mkdir(exist_ok=True)
    audit=json.loads(out['author-audit.json'])
    if args.reproduce:
        index=json.loads((OUT/'full-inputs.json').read_bytes())
        checks=[{'check':'whole input: '+r,'ok':pin(b)=={k:index['inputs'][r][k] for k in ['blob','sha256','bytes']}} for r,b in raw.items()]
        checks += [{'check':'whole output: '+n,'ok':b==(OUT/n).read_bytes() and pin(b)==index['outputs'][n]}for n,b in out.items()]
        checks += [{'check':'builder exact','ok':pin(Path(__file__).read_bytes())==index['builder']}]
        report={'schema':'p196.orbit.k1.standalone-author-reproduction.v1','status':'PASS'if all(x['ok']for x in checks)else'FAIL',
                'inputs':len(raw),'whole_outputs':len(out),'checks':checks,'check_count':len(checks),
                'proof_invocations':0,'object_decodes':0,'object_encodings':0}
        body=enc(report);dest=OUT/'reproduction.json'
        if dest.exists():assert dest.read_bytes()==body
        else:dest.write_bytes(body)
        assert report['status']=='PASS';print(json.dumps({k:report[k]for k in ['status','inputs','whole_outputs','check_count']}))
    else:
        for n,b in out.items():
            dest=OUT/n
            if dest.exists():assert dest.read_bytes()==b,('immutable output differs',n)
            else:dest.write_bytes(b)
        index={'schema':'p196.orbit.k1.complete-author-input-index.v1','inputs':{r:{'path':str(ps[r]),**pin(b)}for r,b in raw.items()},
               'outputs':{n:pin(b)for n,b in out.items()},'builder':pin(Path(__file__).read_bytes())}
        dest=OUT/'full-inputs.json';body=enc(index)
        if dest.exists():assert dest.read_bytes()==body
        else:dest.write_bytes(body)
        assert audit['status']=='PASS',[x for x in audit['checks']if x['status']=='FAIL']
        print(json.dumps({'status':audit['status'],'counts':audit['counts'],'outputs':index['outputs']}))


if __name__=='__main__':main()
