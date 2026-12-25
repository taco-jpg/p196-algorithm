#!/usr/bin/env python3
"""Prepare a new source split from preserved declarations; no Lean execution."""
from pathlib import Path
import difflib
import hashlib
import json
import re

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OUT = Path(__file__).resolve().parent
OLD = ROOT / 'tooling/depth4_preserved_source_closure_v1'
MOD = 'P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4'
NS = 'NeutralNineCap.EightBulkDepthChainProduction'
NAMES = ['domain4', 'cache4', 'ports4', 'kept4', 'candidateLookup4',
         'rawRank4', 'out4', 'rank4', 'inverse4', 'sourceCheck4',
         'all_source_checks4']


def digest(b):
    return hashlib.sha256(b).hexdigest()


def read_pinned(p, sha):
    b = p.read_bytes()
    if digest(b) != sha:
        raise RuntimeError(f'Pinned input differs: {p}')
    return b


def write_fresh(rel, b):
    p = OUT / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open('xb') as f:
        f.write(b)
    return {'path': rel, 'sha256': digest(b), 'bytes': len(b)}


def write_json(rel, value):
    return write_fresh(rel, (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode())


def declarations(b):
    starts = list(re.finditer(rb'^(?:private )?(?:abbrev|def|theorem) ([A-Za-z_][A-Za-z0-9_]*)\b', b, re.M))
    answer = {}
    for j, m in enumerate(starts):
        end = starts[j + 1].start() if j + 1 < len(starts) else len(b)
        raw = b[m.start():end]
        trailing = re.search(rb'\n(?:/--|/-!|#print|end )', raw)
        if trailing:
            raw = raw[:trailing.start()]
        raw = raw.rstrip(b'\n') + b'\n'
        name = m.group(1).decode()
        if name in answer:
            raise RuntimeError(f'Duplicate declaration: {name}')
        answer[name] = {'start': m.start(), 'end': m.start() + len(raw), 'bytes': raw}
    return answer


def main():
    if (OUT / 'SOURCE_PACKET.json').exists() or (OUT / 'source').exists():
        raise RuntimeError('Source packet output already exists')
    original_path = OLD / 'references/original_b141_monolith.lean'
    original = read_pinned(original_path, 'b14177fdb2dc5822e7b3a1f3d65fa90e680c7a73e1b88fb6b48d4436560cc813')
    d3_path = ROOT / 'intakes/native316/payload/sources/P196/NeutralNineCap/EightBulkDepthChainProduction/Depth3.lean'
    d3 = read_pinned(d3_path, '8fad50294bb2d515c5ee19a22b3d89be8beef2a9365893bca960ddc37c5622f4')
    review = read_pinned(OLD / 'references/original_split_peer_review.json', 'bf67c93cf89375cb11b3fd4d81d3b470f9fc09c9c2c13ee6f48a3b16a1277b58')
    locator = read_pinned(ROOT / 'tooling/depth4_original_source_locator_v1/LOCATOR_REVIEW.json', 'e98ae5f03e8ba3319d549914a7e3748c29b16cf8390f4d1d5ed0c2e8f17f8241')
    modules_b = read_pinned(ROOT / 'intakes/native316/modules.json', 'ab4639cb504240a75c2d2757cdc4f639beef07b9c4647905a8e97d2419b21324')
    modules = json.loads(modules_b)
    d3_entry = modules['P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3']
    if d3_entry['source_sha256'] != digest(d3):
        raise RuntimeError('Accepted Depth3 source binding differs')
    old_decls = declarations(original)
    if len(old_decls) != 63 or json.loads(review)['sources']['Depth4']['names'] != NAMES:
        raise RuntimeError('Original declaration inventory differs')

    imports = ['P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3',
               'P196.NeutralNineCap.RetainedTreeRecovered.Depth4']
    namespace_scaffold = d3[d3.index(b'namespace '):d3.index(b'abbrev D2Inverse')]
    if namespace_scaffold.count(b'namespace ') != 1:
        raise RuntimeError('Unexpected Depth3 namespace scaffold')
    header = ('\n'.join('import ' + x for x in imports) + '\n\n' +
              '/-! New depth-four source split, version 1.\n'
              'The eleven declarations below come from the preserved b141 monolith.\n'
              'This is a new source version after the historical split bytes were not recovered.\n'
              'The explicit D2 inverse and complete successor obligations are retained.\n'
              'No finite range is certified in this module. -/\n').encode() + namespace_scaffold
    doc = (b'/-- Every actual successor uses the SAME production rank at both endpoints,\n'
           b'including the incoming-direction condition at the target. -/\n')
    if doc + b'def sourceCheck4' not in original:
        raise RuntimeError('Original sourceCheck4 documentation differs')
    selected = []
    for name in NAMES:
        raw = old_decls[name]['bytes']
        if name == 'inverse4':
            if not raw.startswith(b'private theorem inverse4 '):
                raise RuntimeError('Original inverse4 visibility differs')
            raw = raw[len(b'private '):]
        elif raw.startswith(b'private '):
            raise RuntimeError(f'Unexpected private target: {name}')
        if name == 'sourceCheck4':
            selected.append(doc + raw)
        else:
            selected.append(raw)
    source = header + b'\n'.join(selected) + (
        '\n#print axioms inverse4\n#print axioms all_source_checks4\nend ' + NS + '\n').encode()
    new_decls = declarations(source)
    if list(new_decls) != NAMES:
        raise RuntimeError('New declaration inventory differs')
    comparison = []
    for name in NAMES:
        old = old_decls[name]['bytes']
        new = new_decls[name]['bytes']
        normalized = old[len(b'private '):] if name == 'inverse4' else old
        if normalized != new:
            raise RuntimeError(f'Declaration bytes changed: {name}')
        old_header, old_body = normalized.split(b':=', 1)
        new_header, new_body = new.split(b':=', 1)
        if old_header != new_header or old_body != new_body:
            raise RuntimeError(f'Statement or body changed: {name}')
        comparison.append({
            'name': name, 'original_byte_start': old_decls[name]['start'],
            'original_byte_end': old_decls[name]['end'],
            'new_byte_start': new_decls[name]['start'], 'new_byte_end': new_decls[name]['end'],
            'original_sha256': digest(old), 'new_sha256': digest(new),
            'original_text': old.decode(), 'new_text': new.decode(),
            'visibility_change': 'private theorem -> theorem' if name == 'inverse4' else None,
            'statement_after_visibility_byte_identical': True,
            'proof_or_definition_body_byte_identical': True,
        })
    options = re.findall(rb'^set_option .*$', source, re.M)
    if options != re.findall(rb'^set_option .*$', d3, re.M) or options != re.findall(rb'^set_option .*$', original, re.M):
        raise RuntimeError('Options differ from accepted scaffold or original')
    if len(re.findall(rb'^#print axioms ', source, re.M)) != 2:
        raise RuntimeError('Unexpected endpoint audit count')

    members = []
    members.append(write_fresh('source/P196/NeutralNineCap/EightBulkDepthChainProduction/Depth4.lean', source))
    members.append(write_fresh('history/original_b141_monolith.lean', original))
    members.append(write_fresh('references/accepted_Depth3.lean', d3))
    members.append(write_fresh('references/original_split_peer_review.95b8.bf67.json', review))
    members.append(write_fresh('references/original_source_locator.e98.json', locator))
    members.append(write_json('references/accepted_Depth3_binding.json', {
        'original316_map_sha256': digest(modules_b), 'module': imports[0], 'entry': d3_entry,
        'original_map_path': str(ROOT / 'intakes/native316/modules.json')}))
    direct = []
    for rel, sha in [
        ('P196/NeutralNineCap/RankDataRecovered/Depth4.lean', 'f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a'),
        ('P196/NeutralNineCap/RetainedTreeRecovered/Depth4.lean', '090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f')]:
        p = OLD / 'source' / rel
        b = read_pinned(p, sha)
        direct.append({'module': rel[:-5].replace('/', '.'), 'path': str(p),
                       'sha256': digest(b), 'bytes': len(b), 'accepted_in_actual316': False,
                       'status': 'EXACT_PRESERVED_SOURCE_PENDING_OWN_STRICT_GATE'})
    for filename in ['CLOSURE_RECORD.json', 'BYTE_RESTORATION_RECEIPT.json']:
        members.append(write_fresh('references/' + filename, (OLD / filename).read_bytes()))
    members.append(write_json('DECLARATION_COMPARISON.json', {
        'schema': 'p196-new-depth4-declaration-comparison-v1',
        'status': 'BYTE_COMPARISON_PASS_NO_LEAN_EXECUTION',
        'historical_monolith_sha256': digest(original), 'new_source_sha256': digest(source),
        'original_declaration_count': 63, 'selected_count': 11,
        'comparison_boundary': 'Declaration keyword through final body newline; inter-declaration blank lines and leading documentation are recorded separately.',
        'declarations': comparison}))
    selected_old = b'\n'.join(old_decls[n]['bytes'] for n in NAMES)
    selected_new = b'\n'.join(new_decls[n]['bytes'] for n in NAMES)
    members.append(write_fresh('selected_declarations.diff', ''.join(difflib.unified_diff(
        selected_old.decode().splitlines(keepends=True), selected_new.decode().splitlines(keepends=True),
        fromfile='b141_selected_declarations', tofile='new_Depth4_selected_declarations')).encode()))
    members.append(write_fresh('new_split_from_monolith.diff', ''.join(difflib.unified_diff(
        original.decode().splitlines(keepends=True), source.decode().splitlines(keepends=True),
        fromfile='original_b141_monolith.lean', tofile='new_split_v1/Depth4.lean')).encode()))
    endpoint_types = {
        NS + '.inverse4': '∀ hI : D2Inverse, ∀ j, candidateLookup4 hI (kept4 hI j) = some j',
        NS + '.all_source_checks4': '∀ (hI : D2Inverse) (h : ValidRange (sourceCheck4 hI) 0 (domain4 hI).count), ∀ i, (candidateSuccessors (domain4 hI) (cache4 hI) i).all (edgeCheck (rank4 hI) (out4 hI) i) = true',
    }
    provenance = {
        'schema': 'p196-new-depth4-split-source-v1', 'status': 'UNCOMPILED_PENDING_INDEPENDENT_REVIEW_AND_STRICT_GATE',
        'module': MOD, 'namespace': NS, 'source': members[0], 'imports': imports,
        'endpoints': list(endpoint_types), 'expanded_endpoint_types': endpoint_types,
        'endpoint_count': 2, 'accepted_new_endpoints': 0,
        'options': [x.decode() for x in options],
        'original_monolith': {'git_blob': '40393a69c644d47bde17ad6b3f1601aad564956a', 'sha256': digest(original)},
        'unavailable_historical_split': {'sha256': '46279cf5ed7aac658d04d50e7516571c04514d0ca9fc57eadd6cae855e58b05b', 'bytes': 2728, 'not_claimed_recovered': True},
        'historical_review': {'git_blob': '95b8daffecbc2352e5510ebe95b296a6600b43ad', 'sha256': digest(review)},
        'missing_byte_locator_sha256': digest(locator), 'accepted_Depth3': d3_entry,
        'unchanged_preserved_depth4_dependencies': direct,
        'scaffold_changes': [
            'The monolithic imports are replaced by the accepted split Depth3 and exact preserved RetainedTreeRecovered.Depth4. The monolith itself is not imported.',
            'The namespace is unchanged. The four open lines and four option lines are copied byte-for-byte from accepted Depth3, and are an unchanged subset of the monolith scaffold.',
            'The original eleven Depth4 declarations are selected in their original order; every mathematical statement and body is byte-identical. Only the leading private token on inverse4 is removed for downstream imports.',
            'The original sourceCheck4 documentation is copied exactly. The module documentation explicitly identifies this as a newly prepared split version.',
            'Other monolithic declarations are omitted; accepted Depth3 supplies the unchanged predecessor declarations and shared checkAt/checkAt_all.',
            'The endpoint print list is inverse4 and all_source_checks4. Both remain symbolic conditional interfaces; no finite source range is asserted.'
        ],
        'integration': {'required_order': ['P196.NeutralNineCap.RankDataRecovered.Depth4', 'P196.NeutralNineCap.RetainedTreeRecovered.Depth4', MOD],
                        'reuse_accepted_Depth3_object_sha256': d3_entry['object_sha256'],
                        'accepted_Depth3_receipt_sha256': d3_entry['provenance']['target_receipt_sha256'],
                        'grouped87ff_unchanged': True, 'D2_D3_profiles_unchanged': True,
                        'future_D4_profile_change_requires_separate_review': True},
        'unresolved_kernel_obligations': ['Preserved Data4 and Tree4 must pass their own strict gates.',
            'This new split must elaborate against those exact dependencies and the accepted Depth3 object.',
            'The existing rfl candidate-count transports and imported theorem applications have not been compiled for this new source.'],
        'execution': {'source_preparation': True, 'byte_comparison': True, 'compiler_calls': 0,
                      'checker_calls': 0, 'predicate_evaluations': 0, 'graph_or_SCC_queries': 0,
                      'data_generation': 0, 'intake_calls': 0, 'source_checkout_mutations': 0,
                      'workflow_or_ref_actions': 0},
        'mathematical_scope': 'New source packaging of existing uncompiled monolith declarations; no new theorem, finite range, HeadRigid7, or P196 acceptance claimed.'}
    members.append(write_json('SOURCE_PROVENANCE.json', provenance))
    readme = (
        '# New Depth4 split source, version 1\n\n'
        'Status: UNCOMPILED. This is a new source version prepared from the surviving b141 monolith; '
        'the unavailable historical 46279 source is not claimed recovered.\n\n'
        'All eleven original mathematical declarations retain their exact statement and body bytes. '
        'The sole declaration-token change makes inverse4 public. The namespace is unchanged; '
        'the imports use accepted Depth3 and the exact preserved Tree4. The scaffold and options '
        'are pinned in SOURCE_PROVENANCE.json. DECLARATION_COMPARISON.json includes both complete '
        'texts and their byte offsets/hashes for every selected declaration.\n\n'
        'Data4 and Tree4 remain separate preserved-source dependencies requiring their own gates. '
        'The accepted Depth3 source/object/receipt is reused. No finite range, actual successor '
        'certificate, or HeadRigid7 result is added by this preparation.\n\n'
        'The grouped assembler and existing D2/D3 profiles are unchanged. A future D4 profile '
        'binding must be reviewed separately after this new source is actually accepted.\n')
    members.append(write_fresh('README.md', readme.encode()))
    script = Path(__file__).read_bytes()
    members.append({'path': 'prepare_source_packet.py', 'sha256': digest(script), 'bytes': len(script)})
    packet = write_json('SOURCE_PACKET.json', {
        'schema': 'p196-new-depth4-split-source-packet-v1',
        'status': 'UNCOMPILED_PENDING_INDEPENDENT_REVIEW_AND_STRICT_GATE',
        'source': members[0], 'files': sorted(members, key=lambda x: x['path']),
        'all_listed_members_readback_verified': all((OUT / x['path']).read_bytes().__len__() == x['bytes'] and digest((OUT / x['path']).read_bytes()) == x['sha256'] for x in members),
        'compiler_calls': 0, 'checker_calls': 0, 'predicate_evaluations': 0,
        'graph_or_SCC_queries': 0, 'data_generation': 0, 'intake_calls': 0,
    })
    print(json.dumps({'status': 'NEW_SOURCE_PREPARED_UNCOMPILED', 'source': members[0],
                      'packet': packet, 'declarations': len(comparison), 'endpoints': list(endpoint_types)}, indent=2))


if __name__ == '__main__':
    main()
