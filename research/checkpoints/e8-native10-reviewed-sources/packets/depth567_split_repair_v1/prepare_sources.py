#!/usr/bin/env python3
"""Copy four explicitly new source splits from the preserved b141 declarations.

This program performs source copying 和 metadata comparisons only. It never
imports a Lean file, evaluates a predicate, or invokes a compiler or intake.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OUT = ROOT / 'tooling/depth567_split_repair_v1'
MONO = ROOT / 'tooling/depth4_preserved_source_closure_v1/references/original_b141_monolith.lean'
OLD_REVIEW = ROOT / 'tooling/depth4_preserved_source_closure_v1/references/original_split_peer_review.json'
NAMESPACE = 'NeutralNineCap.EightBulkDepthChainProduction'
MODULE = 'P196.' + NAMESPACE
PINS = {
    'monolith': 'b14177fdb2dc5822e7b3a1f3d65fa90e680c7a73e1b88fb6b48d4436560cc813',
    'old_review': 'bf67c93cf89375cb11b3fd4d81d3b470f9fc09c9c2c13ee6f48a3b16a1277b58',
    'locator': '1e7f98c27cea0dec7347fbf9ef637458c868b1293a4d40d2bb4c3a1e0482a65c',
    'plan': 'f34f4d1598b964c977466048ff0274055cd958236272c10bc27251f1b8ba1de4',
    'restoration': '07a8c89c984e22a301ad9e91cf014c0b81520f919f44b9601b95c8478bd83263',
    'data_review': '58219d28af6451349f25183372a9b115207b87958782f06dadf8a2987d43af5d',
    'depth4': '100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7',
    'depth4_review': 'cdbc0c2ef9864f41c7810bf683d7fd146202ae1c27f3d5cea2de6e989a0708f7',
    'accepted_map': 'ab4639cb504240a75c2d2757cdc4f639beef07b9c4647905a8e97d2419b21324',
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def checked(path, wanted):
    assert path == path.resolve() and path.is_file() and not path.is_symlink()
    raw = path.read_bytes()
    assert sha(raw) == wanted
    return raw


def write(path, raw):
    assert path == path.resolve() and not path.exists()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw)
    assert path.read_bytes() == raw


def write_json(path, value):
    write(path, (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + '\n').encode())


def declarations(text):
    pattern = re.compile(r'(?m)^(?:private )?(?:abbrev|def|theorem) ([A-Za-z0-9_]+)\b')
    matches = list(pattern.finditer(text))
    result = {}
    for i, match in enumerate(matches):
        start = match.start()
        stop = matches[i+1].start() if i+1 < len(matches) else text.index('#print axioms', start)
        chunk = text[start:stop]
        trailing_doc = re.search(r'\n/--[\s\S]*?-\/\s*\Z', chunk)
        if trailing_doc is not None:
            stop = start + trailing_doc.start()
            chunk = text[start:stop]
        body = chunk.rstrip()
        stop = start + len(body)
        assert match[1] not in result
        previous = text[:start]
        doc_start = previous.rfind('/--')
        doc = ''
        if doc_start >= 0:
            suffix = previous[doc_start:]
            if suffix.endswith('-/\n') or suffix.endswith('-/\n\n'):
                assert suffix.count('/--') == suffix.count('-/') == 1
                doc = suffix.rstrip() + '\n'
        result[match[1]] = {'text': body, 'doc': doc, 'char_start': start,
                            'char_end': stop, 'byte_start': len(text[:start].encode()),
                            'byte_end': len(text[:stop].encode())}
    return result


def main():
    if not __debug__:
        raise RuntimeError('Optimized Python is unsupported')
    assert not (OUT / 'source').exists() and not (OUT / 'SOURCE_PACKET.json').exists()
    mono_raw = checked(MONO, PINS['monolith'])
    old_raw = checked(OLD_REVIEW, PINS['old_review'])
    mono, old = mono_raw.decode(), json.loads(old_raw)
    all_decls = declarations(mono)
    assert len(all_decls) == 63
    parts = ['Depth5', 'Depth6', 'Depth7', 'Assembly']
    selected = [name for part in parts for name in old['sources'][part]['names']]
    assert len(selected) == len(set(selected)) == 38
    assert set(selected) <= set(all_decls)
    remaining = set(old['sources']['Depth3']['names'] + old['sources']['Depth4']['names'])
    assert set(selected).isdisjoint(remaining) and set(selected) | remaining == set(all_decls)
    references = {
        'original_b141_monolith.lean': (MONO, PINS['monolith']),
        'original_split_peer_review.json': (OLD_REVIEW, PINS['old_review']),
        'ORIGINAL_SPLIT_LOCATOR.json': (ROOT/'tooling/depth567_preserved_sources_review_v1/ORIGINAL_SPLIT_LOCATOR.json', PINS['locator']),
        'CONTINUATION_PLAN.json': (ROOT/'tooling/depth567_preserved_sources_review_v1/CONTINUATION_PLAN.json', PINS['plan']),
        'BYTE_RESTORATION_RECEIPT.json': (ROOT/'tooling/depth567_preserved_sources_v1/BYTE_RESTORATION_RECEIPT.json', PINS['restoration']),
        'PRESERVED_SOURCE_REVIEW.json': (ROOT/'tooling/depth567_preserved_sources_review_v1/SOURCE_REVIEW.json', PINS['data_review']),
        'PendingProductionDepth4.100d.lean': (ROOT/'tooling/depth4_split_repair_v1/source/P196/NeutralNineCap/EightBulkDepthChainProduction/Depth4.lean', PINS['depth4']),
        'PendingProductionDepth4.source_review.json': (ROOT/'tooling/depth4_split_repair_review_v1/source_review.periodic_gluing.json', PINS['depth4_review']),
    }
    originals = {name: checked(path, wanted) for name, (path, wanted) in references.items()}
    accepted_raw = checked(ROOT/'intakes/native316/modules.json', PINS['accepted_map'])
    accepted = json.loads(accepted_raw)
    accepted_names = ['P196.PackedRankData', 'P196.CertifiedKeptRank',
        'P196.NeutralNineCap.EightBulkRetainedTreeDomain',
        MODULE+'.Depth3', 'P196.NeutralNineCap.EightBulkGuardedHeadRank',
        'P196.NeutralNineCap.EightBulkHeadRigidityAssembly',
        'P196.NeutralNineCap.EightBulkLiftedRawCache']
    accepted_subset = {name: accepted[name] for name in accepted_names}
    common = mono[mono.index('open P196.'):mono.index('abbrev D2Inverse')].rstrip()
    simple = '\n'.join(common.splitlines()[:4]) + '\n\n' + common[common.index('set_option'):]
    final7 = simple.replace('\n\nset_option', '\nopen NeutralNineCap.EightBulkGuardedHeadRank\n\nset_option', 1)
    endpoints = {
        'Depth5': ['inverse5', 'all_source_checks5'],
        'Depth6': ['inverse6', 'all_source_checks6'],
        'Depth7': ['all_source_checks7'],
        'Assembly': ['candidate_counts', 'source_predicates_proof_irrel',
                     'head_rigid_seven_of_ranges', 'head_rigid_seven_of_complete_ranges'],
    }
    comparisons, inventory = [], []
    for part in parts:
        meta = old['sources'][part]
        body = []
        for name in meta['names']:
            origin = all_decls[name]
            updated = origin['text']
            changed = name in ('inverse5', 'inverse6')
            if changed:
                assert updated.startswith('private theorem ')
                updated = updated[len('private '):]
            body.append(origin['doc'] + updated)
            comparisons.append({'module': MODULE+'.'+part, 'name': name,
                'original_char_start': origin['char_start'], 'original_char_end': origin['char_end'],
                'original_byte_start': origin['byte_start'], 'original_byte_end': origin['byte_end'],
                'original_text': origin['text'], 'new_text': updated,
                'original_sha256': sha(origin['text'].encode()), 'new_sha256': sha(updated.encode()),
                'visibility_change': 'private_to_public' if changed else None,
                'statement_and_body_unchanged': updated == (origin['text'][8:] if changed else origin['text'])})
        header = '\n'.join('import '+name for name in meta['imports'])
        header += ('\n\n/-! Explicitly new '+part+' source split, version 1.\n'
            'The selected declarations are copied from the preserved b141 monolith.\n'
            'Historical split bytes were unavailable in the bounded locator search.\n'
            'All original proof parameters 和 complete-range obligations are retained.\n'
            'This source establishes no concrete finite certificate. -/\n'
            'namespace '+NAMESPACE+'\n\n')
        opens = common if part == 'Assembly' else final7 if part == 'Depth7' else simple
        content = header + opens + '\n\n' + '\n\n'.join(body) + '\n\n'
        full_eps = [NAMESPACE+'.'+name for name in endpoints[part]]
        content += '\n'.join('#print axioms '+name for name in full_eps) + '\nend '+NAMESPACE+'\n'
        raw = content.encode()
        new_decls = declarations(content)
        assert list(new_decls) == meta['names']
        for c in comparisons:
            if c['module'] == MODULE+'.'+part:
                assert new_decls[c['name']]['text'] == c['new_text']
        assert sha(raw) != meta['sha256']
        assert MODULE+'.'+part not in accepted
        rel = 'source/'+(MODULE+'.'+part).replace('.', '/')+'.lean'
        write(OUT/rel, raw)
        inventory.append({'module': MODULE+'.'+part, 'path': rel,
            'sha256': sha(raw), 'bytes': len(raw), 'imports': meta['imports'],
            'options': re.findall(r'^set_option .+$', content, re.M),
            'declarations': meta['names'], 'endpoints': full_eps,
            'historical_unavailable_sha256': meta['sha256'],
            'source_identity_status': 'EXPLICIT_NEW_SPLIT_NOT_RECOVERED_ORIGINAL',
            'status': 'UNCOMPILED_SOURCE_ONLY', 'object_sha256': None})
    assert len(comparisons) == 38 and all(c['statement_and_body_unchanged'] for c in comparisons)
    for name, raw in originals.items():
        write(OUT/'references'/name, raw)
    write_json(OUT/'references/ACCEPTED316_DEPENDENCY_METADATA.json', {
        'source_map_sha256': PINS['accepted_map'], 'pairs': accepted_subset,
        'object_bytes_read': False, 'existing_acceptance_only': True})
    write_json(OUT/'DECLARATION_COMPARISON.json', {
        'schema': 'e8-depth567-new-split-declaration-comparison-v1',
        'status': 'SOURCE_TEXT_COMPARISON_ONLY', 'original_monolith_sha256': PINS['monolith'],
        'original_declarations': 63, 'selected_declarations': 38,
        'missing_or_duplicated_selected_declarations': [], 'declarations': comparisons,
        'visibility_changes': ['inverse5', 'inverse6'], 'all_bodies_unchanged': True})
    restored = json.loads(originals['BYTE_RESTORATION_RECEIPT.json'])
    write_json(OUT/'SOURCE_PROVENANCE.json', {
        'schema': 'e8-depth567-explicit-new-split-provenance-v1',
        'status': 'SOURCE_PREPARED_KERNEL_PENDING', 'source_monolith_sha256': PINS['monolith'],
        'historical_monolith_status': 'UNCOMPILED_KEPT_OUTSIDE_SPLIT_IMPORT_CLOSURE',
        'old_split_bytes_recovered': False, 'locator_sha256': PINS['locator'],
        'prior_source_plan_sha256': PINS['plan'], 'original_split_review_sha256': PINS['old_review'],
        'accepted_metadata_map_sha256': PINS['accepted_map'],
        'accepted_Depth3': {k: accepted[MODULE+'.Depth3'][k] for k in ('source_sha256', 'object_sha256')},
        'pending_Depth4': {'sha256': PINS['depth4'], 'object_sha256': None, 'status':'SOURCE_REVIEWED_UNCOMPILED'},
        'exact_pending_data_tree_sources': restored['files'],
        'preserved_full_source_ranges': [219488, 78964, 237443, 382470, 701955, 771457],
        'D2_retained_inverse_range': 4156,
        'same_rank_policy': 'certifiedRank at depths5/6; headGuardedRank at depth7; complete candidateSuccessors at every source.',
        'profile_changes': 0, 'compiler_calls': 0, 'checker_calls': 0, 'intake_calls': 0,
        'predicate_evaluations': 0, 'graph_queries': 0, 'root_repo_mutations': 0,
        'HeadRigid7_proved': False, 'P196_status':'UNDECIDED'})
    write_json(OUT/'SOURCE_INVENTORY.json', {'schema':'e8-depth567-new-split-source-inventory-v1',
        'status':'SOURCE_ONLY_NOT_GATED', 'modules':inventory,
        'new_module_count':4, 'mathematical_declarations':38,
        'printed_endpoints':9, 'finite_certificate_premises_discharged':0})
    for name,(path,wanted) in references.items():
        assert checked(path,wanted) == originals[name]
    assert checked(ROOT/'intakes/native316/modules.json',PINS['accepted_map']) == accepted_raw
    files=[]
    for path in sorted(OUT.rglob('*')):
        if path.is_file():
            files.append({'path':str(path.relative_to(OUT)), 'bytes':path.stat().st_size,
                          'sha256':sha(path.read_bytes())})
    write_json(OUT/'SOURCE_PACKET.json', {'schema':'e8-depth567-new-split-packet-v1',
        'status':'EXPLICIT_NEW_SOURCES_PENDING_INDEPENDENT_REVIEW',
        'producer_sha256':sha(Path(__file__).read_bytes()),'modules':inventory,'files':files,
        'source_emissions':4,'compiler_or_checker_invocations':0,'intake_invocations':0,
        'predicate_or_graph_queries':0,'root_repo_mutations':0,'assembler_profile_edits':0})
    print(json.dumps({'status':'EXPLICIT_NEW_SOURCES_PREPARED_NO_PROOF_EXECUTION',
        'source_packet_sha256':sha((OUT/'SOURCE_PACKET.json').read_bytes()),
        'modules':[{k:x[k] for k in ('module','sha256','bytes','endpoints')} for x in inventory]}))


if __name__ == '__main__':
    main()
