"""Classify exact loose historical Lean files without admitting them to the active build."""
import hashlib
import json
from pathlib import PurePosixPath
import re
import stat

MANIFEST = 'docs/audit/archived_lean_paths.json'


# Fixed mathematical locations preserve all original receipt keys and bytes.
ORIGINAL_ROOT = 'research/checkpoints/n76-flat-completeness'
CURRENT_ROOT = 'research/boundaries/seam228/flat-realization-and-eight-band-gaps'
ARCHIVE_ROOTS = {
    "research/checkpoints/n76-flat-completeness": "research/boundaries/seam228/flat-realization-and-eight-band-gaps",
    "research/checkpoints/earlier010-native533": "research/orbit196/nongrowth-windows/history-010-carry-restrictions/source-history/frozen-original",
    "research/checkpoints/earlier100-second-column": "research/orbit196/nongrowth-windows/history-100-second-column/source-history/frozen-original",
    "research/checkpoints/earlier100-ten-sixteen-two607": "research/orbit196/nongrowth-windows/history-100-ten-sixteen-two/source-history/frozen-original",
    "research/checkpoints/earlier100-u18-ancestry607": "research/orbit196/nongrowth-windows/history-100-upper-eighteen-ancestry/source-history/frozen-original",
    "research/checkpoints/earlier100-u18-f5-607": "research/orbit196/nongrowth-windows/history-100-upper-eighteen-five-edge/source-history/frozen-original",
    "research/checkpoints/manager529-k3-mandatory-fields": "research/orbit196/nongrowth-windows/earlier-history-profiles/source-history/frozen-original/k3-mandatory-fields",
    "research/checkpoints/manager529-terminal-tail-head": "research/orbit196/nongrowth-windows/earlier-history-profiles/source-history/frozen-original/terminal-tail-head",
    "research/checkpoints/494839-source-progress-cp431/root61_eleven_fifteen": "research/boundaries/terminal-carry/terminal-57-and-61/source-history/frozen-original/source-progress/phase-sixty-one-eleven-fifteen",
    "research/checkpoints/494839-source-progress-cp431/root61_ten_peer": "research/boundaries/terminal-carry/terminal-57-and-61/source-history/frozen-original/source-progress/phase-sixty-one-twelve-ten-review",
    "research/checkpoints/494839-source-progress-cp431": "research/boundaries/terminal-carry/terminal-57-and-61/source-history/frozen-original/source-progress",
    "research/checkpoints/494839-source-progress-cp432/frontier17_seventh": "research/boundaries/terminal-carry/terminal-57-and-61/fourth-column-seventeen/seventh-column-bounds",
    "research/checkpoints/494839-source-progress-cp432/frontier43_additional": "research/boundaries/terminal-carry/source-repairs/closed-frontier-followups",
    "research/checkpoints/494839-source-progress-cp432/frontier43_repairs": "research/boundaries/terminal-carry/source-repairs/closed-frontier-algebra",
    "research/checkpoints/494839-source-progress-cp432/frontier_refined_peer": "research/boundaries/terminal-carry/terminal-57-and-61/refined-eleven-fifteen/review",
    "research/checkpoints/494839-source-progress-cp432/native44_draft": "docs/history/infrastructure/verification/terminal-carry-successor-batch/initial-draft",
    "research/checkpoints/494839-source-progress-cp432/original43": "docs/history/infrastructure/artifact-recovery/original-runs/52651592740/attempt1/initial-records",
    "research/checkpoints/494839-source-progress-cp432/root43_seven_repairs": "research/boundaries/terminal-carry/source-repairs/seven-original-rejections",
    "research/checkpoints/494839-source-progress-cp432/root61_fifteen_refined_current": "research/boundaries/terminal-carry/terminal-57-and-61/refined-eleven-fifteen/source-packet",
    "research/checkpoints/494839-source-progress-cp432/root69_ten_fourth": "research/boundaries/terminal-carry/terminal-69/second-column-ten/fourth-column-search",
    "research/checkpoints/494839-source-progress-cp432/semantic43_copied": "research/boundaries/terminal-carry/source-repairs/actual-profile-normalization",
    "research/checkpoints/494839-source-progress-cp432/semantic43_repairs": "research/boundaries/terminal-carry/source-repairs/actual-history-profiles",
    "research/checkpoints/494839-source-progress-cp432/semantic69_future": "research/boundaries/terminal-carry/terminal-65-through-73/small-late-profiles",
    "research/checkpoints/494839-source-progress-cp433/frontier17_sixth_nine": "research/boundaries/terminal-carry/terminal-57-and-61/fourth-column-seventeen/sixth-column-nine",
    "research/checkpoints/494839-source-progress-cp433/legacy39_zero_peer": "research/boundaries/terminal-carry/source-repairs/eighth-column-resource-bound/review",
    "research/checkpoints/494839-source-progress-cp433/legacy39_zero_repair": "research/boundaries/terminal-carry/source-repairs/eighth-column-resource-bound/source-packet",
    "research/checkpoints/494839-source-progress-cp433/native44": "docs/history/infrastructure/verification/terminal-carry-successor-batch/reviewed-draft",
    "research/checkpoints/494839-source-progress-cp433/native44_lexical_peer": "docs/history/infrastructure/verification/terminal-carry-successor-batch/lexical-review",
    "research/checkpoints/494839-source-progress-cp433/root43_oom_peer": "research/boundaries/terminal-carry/source-repairs/seven-original-rejections/resource-review",
    "research/checkpoints/494839-source-progress-cp433/semantic13_seven_late": "research/boundaries/terminal-carry/terminal-65-through-73/original-fourth-thirteen"
}
# Multi-subject checkpoint metadata has an exact document route, not a source prefix.
ARCHIVE_EXACT_PATHS = {
    "research/checkpoints/494839-source-progress-cp432/CHECKPOINT.json": "docs/history/research-intake/terminal-carry/source-continuation-432.json",
    "research/checkpoints/494839-source-progress-cp433/CHECKPOINT.json": "docs/history/research-intake/terminal-carry/source-continuation-433.json"
}

# Exact old provider sources are historical inputs, separate from active sources.
HISTORICAL_PROVIDER_PATHS = {
    "lean/P196/Foundations/LychrelDigitSums.lean": "research/digit-carry/alternating-sums/source-history/mod-121-and-1331/continuation-r627/imports/P196/Foundations/LychrelDigitSums.lean.in",
    "lean/P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.lean": "research/orbit196/nongrowth-windows/history-100-upper-eighteen-five-edge/source-history/frozen-original/cache-export/providers/PrefixObstruction.lean"
}


def current_path(paths, name):
    mapped = ARCHIVE_EXACT_PATHS.get(name, name)
    for original, current in ARCHIVE_ROOTS.items():
        if name.startswith(original + '/'):
            mapped = current + name[len(original):]
            if original == ORIGINAL_ROOT and mapped.endswith('.lean'):
                mapped += '.in'
            break
    require(not (mapped != name and name in paths and mapped in paths),
            'ambiguous original/current archive path ' + name)
    return name if name in paths else mapped


def historical_provider_path(paths, name):
    retained = HISTORICAL_PROVIDER_PATHS.get(name)
    return retained if retained in paths else name


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError('Archived Lean classification: ' + message)


def regular(root, paths, name):
    name = current_path(paths, name)
    path = PurePosixPath(name)
    require(path.as_posix() == name and not path.is_absolute() and '..' not in path.parts,
            'unsafe path ' + name)
    require(name in paths, 'missing pinned file ' + name)
    file = root / name
    mode = file.lstat().st_mode
    require(stat.S_ISREG(mode) and not mode & stat.S_IXUSR, 'unexpected file mode ' + name)
    return file.read_bytes()


def load_manager529(root, paths, entry, archived):
    """Original author receipts are historical evidence, not independent acceptance."""
    prefix = entry['root']
    layout = entry['layout']
    k3 = layout == 'manager529-k3'
    require(prefix == 'research/checkpoints/manager529-' +
            ('k3-mandatory-fields' if k3 else 'terminal-tail-head'), 'wrong receipt layout root')
    require(re.fullmatch(r'[0-9a-f]{40}', entry['original_head']), 'invalid original head')
    pins = entry['evidence_git_blobs']
    require(set(pins) == {'MANIFEST.json', 'RESULT.json', 'DEPENDENCIES.json'}, 'missing original evidence pins')
    def pinned_json(name):
        raw = regular(root, paths, prefix + '/' + name)
        require(git_blob(raw) == pins[name], 'original evidence bytes differ: ' + name)
        return json.loads(raw)
    manifest, result, deps = (pinned_json(n) for n in ('MANIFEST.json', 'RESULT.json', 'DEPENDENCIES.json'))
    expected = ('COMPILE_SAME_OBJECT_OFFICIAL_REPLAY_FULL_IMPORTED_CONTRACT_AUDIT_PASS' if k3 else
                'FOUR_NEW_MODULES_COMPILE_REPLAY_FULL_CONTRACT_AUDITS_PASS')
    require(result['status'] == expected, 'original result status differs')
    records = {}
    for row in manifest['original_files' if k3 else 'files']:
        rel = row['checkpoint_path' if k3 else 'relative']
        if not rel.endswith('.lean'):
            continue
        name = prefix + '/' + rel
        require(name not in records, 'duplicate original raw path: ' + name)
        if k3:
            require(row['storage'] == 'raw' and row['original_path'] == rel and
                    row['original_sha256'] == row['stored_sha256'] and
                    row['original_bytes'] == row['stored_bytes'], 'original raw custody differs: ' + name)
        else:
            require(row['path'] == name, 'original raw path differs: ' + name)
        records[name] = (rel, row['stored_sha256' if k3 else 'sha256'],
                         row['stored_bytes' if k3 else 'bytes'], row['git_blob'])
    require(set(records) == set(entry['git_blobs']) == set(entry['roles']), 'original raw path set differs')
    if k3:
        modules = {m['source_path']: m for m in result['modules']}
        stages = []
        for summary in result['stages']:
            if summary['returncode'] != 0:
                continue  # Retain failed historical attempts; never classify them as checked.
            raw = regular(root, paths, prefix + '/' + summary['receipt'])
            require(digest(raw) == summary['receipt_sha256'], 'original stage receipt differs')
            stage = json.loads(raw)
            require(stage['stage'] == summary['stage'], 'original stage name differs')
            stages.append(stage)
    else:
        modules = {m['source'].split('/P196/', 1)[-1]: m for m in result['modules'].values()}
        modules = {'P196/' + name: m for name, m in modules.items()}
        stages = list(result['stages'].values())
    require(len(modules) == (2 if k3 else 4), 'original module count differs')
    providers = {}
    for row in deps['providers']:
        if k3:
            rel = row['path']
            require(row['copied_without_native_execution'] is True, 'provider was not unchanged reuse')
        else:
            require(row['operation'] == 'UNCHANGED_REUSE' and '/P196/' in row['destination'], 'provider was not unchanged reuse')
            rel = 'P196/' + row['destination'].split('/P196/', 1)[1]
        require(rel.startswith('P196/') and rel.endswith(('.lean', '.olean')) and
                re.fullmatch(r'[0-9a-f]{64}', row['sha256']), 'invalid original provider identity')
        stem, ext = rel.rsplit('.', 1)
        group = providers.setdefault(stem.replace('/', '.'), {})
        require(ext not in group, 'duplicate original provider identity')
        group[ext] = row['sha256']
    require(len(providers) == entry['provider_count'] and all(set(p) == {'lean', 'olean'} for p in providers.values()),
            'original provider pairs differ')
    closure = frozenset(providers) | {name[:-5].replace('/', '.') for name in modules}
    for name, (rel, sha, size, git) in records.items():
        require(name not in archived and git == entry['git_blobs'][name], 'duplicate or unpinned original raw path: ' + name)
        raw = regular(root, paths, name)
        require(len(raw) == size and digest(raw) == sha and git_blob(raw) == git, 'historical source bytes differ: ' + name)
        matching = [s for s in stages if s['returncode'] == 0 and s['source'].endswith('/' + rel)
                    and s['source_sha256'] == s['source_sha256_after'] == sha]
        if rel in modules:
            m = modules[rel]
            require(m['source_sha256'] == sha and re.fullmatch(r'[0-9a-f]{64}', m['object_sha256']), 'original module source/object differs')
            require(any(PurePosixPath(s['argv'][0]).name == 'lean' and '-o' in s['argv'] and
                        s['object_sha256'] == m['object_sha256'] for s in matching) and
                    any(PurePosixPath(s['argv'][0]).name == 'lean4checker' and
                        s['object_sha256'] == m['object_sha256'] for s in matching), 'original compile/replay pair absent: ' + name)
            role = 'archived-original-checked-source'
        else:
            require(k3 or result['audit_sources'].get(rel) == sha, 'original audit identity differs: ' + name)
            require(any(PurePosixPath(s['argv'][0]).name == 'lean' and '-o' not in s['argv'] and
                        s['object_sha256'] is None for s in matching), 'original audit receipt absent: ' + name)
            role = 'archived-original-audit-input'
        require(entry['roles'][name] == role, 'original role differs: ' + name)
        archived[name] = (role, closure)
    require(set(modules) <= {r[0] for r in records.values()}, 'original receipt module missing from raw inventory')


# PR541's 72-file scoped native checkpoint is a different historical layout.
# Exact independent review: PR541 comment 8175520581 (#633), four modules / ten
# endpoints. The original 7affa01a tree is preserved in b4b33459's ancestry.
# Do not add this entry to the manifest until the original checkpoint is present.
EARLIER010_ENTRY = {
    'layout': 'earlier010-native533-v1',
    'root': 'research/checkpoints/earlier010-native533',
    'original_head': '7affa01a2f0b7a7d489da727447cf3e0d6d24692',
    'independent_receipt': 'https://github.com/taco-jpg/p196-algorithm/pull/541#issuecomment-8175520581',
}
EARLIER010_MODULES = (
    'Earlier010SecondColumn', 'Earlier010TenNineCounterexample',
    'Earlier010TenNineThirdColumn', 'Earlier010Actual196',
)
EARLIER010_NAMESPACE = 'P196.Direct196Nongrowth.'
EARLIER010_PROVIDERS = {
    'P196.Foundations.LychrelDigitSums': (
        '8a865176625283648a8a20dd2411ed77670eb0a2',
        'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57',
    ),
    'P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction': (
        'bddb63494cb05566e4013ecc37bb0ad00c35c7d6',
        '16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da',
    ),
}
# These original native input/result records pin the historical provider objects,
# all four accepted source/audit/object identities and ten audited endpoints.
# The last index explicitly records the malformed original as native pending.
EARLIER010_METADATA = {
    'INPUT.json': ('d61330fb3df8ebc9741061fc869a5207efdb9d6c', 'fdbfc74d0511df75bb6563e56a97bf91b577d1a715d7408434a0292ab6bf8dcd'),
    'RESULT.json': ('eaf6f78292444db1c7e0e94df75f09d958fee9b3', 'b86c4c1dfe82284d17886e731f6d2f6a8f5736c21d66944720ba9b38c562d769'),
    'EXTRA_INPUT.json': ('3edc7be284d71fe42c8adbc4c05a6bf64f36d23d', 'd9eb9011225c77b5ceb5151635d4a8cb8f365c6cd345dd1bbdaf8581d3222f72'),
    'EXTRA_RESULT.json': ('9d08085f2cae3986009208096a49619be9c75017', '182a811541ebc3c717148624269eae2fc6af8c7fabea902a3dff334130c466d6'),
    'SUPPLIED_INPUT.json': ('fe9347e570a46181a0d614adb54bb6b7dc4b142d', 'd7961dc02c4441356a8bf4328cfb6ac56d8c6ddefebff1425323893850cddd51'),
    'SUPPLIED_RESULT.json': ('ee7ed46ea8b2adf6d68ea0418efb8fff991feed3', 'f6c1cae8e7650d1fb5c7ef48f34b84dc36b4a292e9f0c54f6e21e0a87eafc9f1'),
    'attempts/supplied010_original/PublicationIndex436.json': ('b1e284bb1eb7225b51b9c4cb5ddff684e54448ee', 'a69be7c533033af94b750993b228ac255738702e6204dd1d3d919f644426fe14'),
}
EARLIER010_CHECKED = {
    # Pairs in module order: source pin, original audit pin.
    'Earlier010SecondColumn': (
        ('f196122a7d036bf965d2d4b1c3a2634dace98225', '9cf075e8271fb5b4511b6d3faa102e97e98219e3f7c9f5efab74efe112e6a039'),
        ('0a59e7083f3146111792a656b1e3000c4d5d9367', '930bac17b882dd7b54811f2f132d9a0c7df42b7efaef81e77e6405cd7fd9339b'),
    ),
    'Earlier010TenNineCounterexample': (
        ('6b7e015210f6aae41976dba2456acbbc66dd1e7b', '6c90fb57bd52bb05ed5322e6af1a918bc720e3d578eae61a4092f42b440915c5'),
        ('24b97fadb6310ec872480fe58061085706df8ff2', 'a1bfc92310eb099633ab0d24e9f04ff89c19e8b380c495154bdca3ba76d4cbb4'),
    ),
    'Earlier010TenNineThirdColumn': (
        ('377041e75f274d3e5be9f08e39fe9ae62071ddf0', 'ef523f8c01aa203919728ed5a83cab0af1961472b926541e19a086fba63ef921'),
        ('35d9998d3cd74a73f9eda184be58115adc50f670', '950cb1918420913cd3451086659bef273910d289e9ec2715396082be9f70c361'),
    ),
    'Earlier010Actual196': (
        ('3a7b5084ff726db2d6cc2aeaa277def819fe2d0c', 'def7bfcf31bb62eee933a87744678cfa0fd6f95ab2096c70b8d39b6c468b51ab'),
        ('1229acbe1123a8c4f09081998f39f9e5c4ac6202', '41cb2bd7578635d9af39a9635ee0f1660b1402358f0c9833be60011096b94940'),
    ),
}
EARLIER010_MALFORMED = (
    ('9d17f4f5455e569c3b58104a0873880430ea8b42', 'e868b40f1006db341a4059ce407c05b64bf64bdf095ce41c289075434badd51e'),
    ('354a9c9b75e788b25857a0bd7e29cfeb354b4495', '66f816b07a29551abecb56edc1989e0cf83135ecf92b926b760941202d670220'),
)


def pinned(root, paths, name, pin):
    raw = regular(root, paths, name)
    require((git_blob(raw), digest(raw)) == pin, 'historical evidence bytes differ: ' + name)
    return raw


def load_earlier010(root, paths, entry):
    """Recognize only PR541's exact twelve paths; not a general archive exemption."""
    require(entry == EARLIER010_ENTRY, 'earlier010 manifest scope differs')
    prefix = entry['root'] + '/'
    for name, pin in EARLIER010_METADATA.items():
        pinned(root, paths, prefix + name, pin)
    for module, pin in EARLIER010_PROVIDERS.items():
        original = 'lean/' + module.replace('.', '/') + '.lean'
        pinned(root, paths, historical_provider_path(paths, original), pin)
    require(set(EARLIER010_CHECKED) == set(EARLIER010_MODULES), 'earlier010 module set differs')
    closure = frozenset(EARLIER010_PROVIDERS) | {EARLIER010_NAMESPACE + m for m in EARLIER010_MODULES}
    archive = {}
    def record(relative, pin, role):
        name = prefix + relative
        require(name not in archive, 'duplicate earlier010 path: ' + name)
        raw = pinned(root, paths, name, pin)
        archive[name] = (role, closure)
        return raw
    actual_pair = None
    for module in EARLIER010_MODULES:
        source_pin, audit_pin = EARLIER010_CHECKED[module]
        source = record('P196/Direct196Nongrowth/' + module + '.lean', source_pin,
                        'archived-independently-checked-source')
        audit = record(module + 'Audit.lean', audit_pin, 'archived-original-audit-input')
        if module == 'Earlier010Actual196':
            actual_pair = source, audit
    source_pin, audit_pin = EARLIER010_CHECKED['Earlier010Actual196']
    corrected = 'attempts/supplied010_corrected_first/'
    copies = (
        record(corrected + 'Earlier010Actual196.lean', source_pin, 'archived-corrected-duplicate-source'),
        record(corrected + 'Earlier010Actual196Audit.lean', audit_pin, 'archived-corrected-duplicate-audit-input'),
    )
    require(copies == actual_pair, 'earlier010 corrected copies differ from checked pair')
    original = 'attempts/supplied010_original/'
    record(original + 'Earlier010Actual196.lean', EARLIER010_MALFORMED[0], 'archived-malformed-unexecuted-source')
    record(original + 'ImportedFullAudit.lean', EARLIER010_MALFORMED[1], 'archived-malformed-unexecuted-audit-input')
    require(len(archive) == 12, 'earlier010 raw path count differs')
    return archive


def load_earlier100_516(root, paths, entry, archived):
    """Preserve exact PR516 loose evidence without promoting any active proof."""
    import lean_source
    from collections import Counter

    expected_roots = ["research/checkpoints/earlier100-second-column","research/checkpoints/earlier100-ten-sixteen-two607","research/checkpoints/earlier100-u18-ancestry607","research/checkpoints/earlier100-u18-f5-607"]
    expected_roles = {"author-native checked source; independent specification review":3,"independently replayed source":11,"inert attempt/diagnostic source":14,"inert earlier source-only snapshot (same bytes later checked)":2,"inert historical accepted-provider copy":1,"inert historical duplicate input":2,"inert native-stage input copy":6,"original audit input":3,"original audit input (scoped independent receipt)":11}
    require(entry['root'] == expected_roots[0] and entry['roots'] == expected_roots,
            'PR516 checkpoint roots differ')
    require(entry['original_head'] == '4789a79820f276fb070458f719352aa8654484b6' and
            entry['observed_head'] == 'e6048383e2d3319ef87ca42c023a4f754cef378f',
            'PR516 historical heads differ')
    require(entry['receipt'] == 'docs/audit/earlier100-516-archive-custody.json',
            'PR516 receipt path differs')
    receipt_raw = regular(root, paths, entry['receipt'])
    require(digest(receipt_raw) == entry['receipt_sha256'], 'PR516 receipt digest differs')
    receipt = json.loads(receipt_raw)
    require(receipt['schema'] == 1 and receipt['pr'] == 516 and
            receipt['original_head'] == entry['original_head'] and
            receipt['observed_head'] == entry['observed_head'] and
            receipt['scope'] == 'archive-only; no active proof promotion' and
            receipt['roots'] == expected_roots and receipt['role_counts'] == expected_roles and
            receipt['owner_receipt'] == 'https://github.com/taco-jpg/p196-algorithm/pull/516#issuecomment-8200989045' and
            receipt['independent_receipt'] == 'https://github.com/taco-jpg/p196-algorithm/pull/516#issuecomment-8175223732',
            'PR516 archival receipt scope differs')
    rows = receipt['files']
    require(len(rows) == 53 and Counter(x['role'] for x in rows) == expected_roles,
            'PR516 archival role coverage differs')
    roles = {
        'independently replayed source': 'archived-independently-checked-source',
        'original audit input (scoped independent receipt)': 'archived-original-audit-input',
        'author-native checked source; independent specification review': 'archived-author-checked-source',
        'original audit input': 'archived-original-audit-input',
        'inert attempt/diagnostic source': 'archived-inert-attempt',
        'inert historical duplicate input': 'archived-inert-historical-duplicate',
        'inert earlier source-only snapshot (same bytes later checked)': 'archived-inert-source-only',
        'inert historical accepted-provider copy': 'archived-inert-provider-copy',
        'inert native-stage input copy': 'archived-inert-stage-copy',
    }
    seen = set()
    for row in rows:
        name = row['path']
        require(name.endswith('.lean') and any(name.startswith(p + '/') for p in expected_roots)
                and name not in seen and name not in archived and name in entry['git_blobs'],
                'PR516 duplicate, out-of-scope or unpinned path: ' + name)
        raw = regular(root, paths, name)
        require(len(raw) == row['bytes'] and digest(raw) == row['sha256'] and
                git_blob(raw) == row['git_blob'] == entry['git_blobs'][name],
                'PR516 historical source bytes differ: ' + name)
        imports = lean_source.imports(raw.decode('utf-8'))
        require(imports == row['imports'], 'PR516 historical import references differ: ' + name)
        # These are pinned historical lexical references, not a certification of
        # reconstructed providers. check_imports still forbids active -> archive.
        archived[name] = (roles[row['role']], frozenset(imports))
        seen.add(name)
    require(seen == set(entry['git_blobs']), 'PR516 manifest contains unclassified paths')

# CP431 (published 5be4e22a) contains four never-invoked new sources and
# two exact copies of the source-only CP430 Root61Ten bounded-peer packet.
# Owner status: issue505 comment8201783935; Native43 failure is unrelated to
# acceptance of these exact six inputs, which are outside its frozen cohort.
CP431_ROOT = 'research/checkpoints/494839-source-progress-cp431'
CP431_LAYOUT = 'cp431-source-only-v1'
CP431_HEAD = '5be4e22a9ecc94a87535ce7be5c8fc768266fdb5'
CP431_EVIDENCE = {
    'CHECKPOINT.json': '56286c97570bf78ae5d0ecd77e961e965cc60ce6',
    'ancestry/CP430_CHECKPOINT.json': '6b0f91b07d13e9ba88442cbff5af0eec6acc6991',
    'frontier_seventeen_incoming/INDEX.json': '2804bd047eca0bd63efd019793ecea2fe20c35bd',
    'root61_eleven_fifteen/INDEX.json': 'eed8308f313031f75811506bff1bf00f7c8dc605',
    'root61_ten_peer/INDEX.json': 'c595b49aa9efeac0a1245f40ac11e28a93486233',
    'root61_ten_peer/REVIEW.json': '15c038c6b6a965bb16a1e7ff1d011db202a7f862',
    'root61_ten_peer/HANDOFF.json': 'b814afe3b6bd4253cf9db958e3c3b8b536f11851',
}
CP431_GROUPS = {
    'frontier_seventeen_incoming': ('Terminal57FiveSeventeenIncoming', 'SOURCE_ONLY_NEVER_INVOKED'),
    'root61_eleven_fifteen': ('Terminal61EightElevenFifteen', 'SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE43'),
    'root61_ten_peer': ('Terminal61EightTwelveTen', 'SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE43'),
}
CP431_ROLE = 'archived-inert-source-only'


def load_cp431(root, paths, entry, archived):
    """Exact source-only custody; never infer native acceptance from a peer review."""
    import lean_source
    require(entry['root'] == CP431_ROOT and entry['original_head'] == CP431_HEAD and
            entry['evidence_git_blobs'] == CP431_EVIDENCE,
            'CP431 checkpoint/evidence pins differ')
    def evidence(name):
        raw = regular(root, paths, CP431_ROOT + '/' + name)
        require(git_blob(raw) == CP431_EVIDENCE[name], 'CP431 original evidence bytes differ: ' + name)
        return json.loads(raw)
    current = evidence('CHECKPOINT.json')
    parent = evidence('ancestry/CP430_CHECKPOINT.json')
    require(current['checkpoint'] == 'CP431' and parent['checkpoint'] == 'CP430' and
            current['status'] == 'SOURCE_PROGRESS_AND_ORIGINAL43_EVIDENCE_RECOVERY' and
            current['parent_checkpoint']['checkpoint']['git_blob'] == CP431_EVIDENCE['ancestry/CP430_CHECKPOINT.json'],
            'CP431 original checkpoint lineage differs')
    current_subjects = {row['module']: row for row in current['new_subjects']}
    require(len(current_subjects) == len(current['new_subjects']) == 4,
            'CP431 current source-only subject set differs')
    parent_subjects = {row['module']: row for row in parent['new_sources']}
    inventory = {row['path']: row for row in current['files']}
    require(len(inventory) == len(current['files']), 'CP431 duplicate checkpoint file path')
    expected_paths = set()
    for group, (stem, status) in CP431_GROUPS.items():
        group_index = evidence(group + '/INDEX.json')
        is_peer = group == 'root61_ten_peer'
        if is_peer:
            review = evidence(group + '/REVIEW.json')
            handoff = evidence(group + '/HANDOFF.json')
            require(group_index['native_invocations'] == 0 and
                    review['status'] == handoff['status'] == 'CLOSED_NO_CONCRETE_FINDING_SOURCE_ONLY' and
                    handoff['operations']['compiler'] == handoff['operations']['accepted_replay'] == 0 and
                    handoff['native_status'] == 'Uninvoked outside Native43. This peer does not establish mathematical acceptance or timing.',
                    'CP431 peer is not source-only')
            packet_files = {row['path']: row for row in group_index['leaves']}
            require(len(packet_files) == len(group_index['leaves']) == 4,
                    'CP431 peer source inventory differs')
            packet_subjects = {row['module']: row for row in review['subjects']}
            require(len(packet_subjects) == len(review['subjects']) == 2,
                    'CP431 peer subject set differs')
        else:
            require(group_index['status'] in ('SOURCE_ONLY_CURRENT_OUTSIDE_FROZEN_NATIVE43',
                                              'SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE43') and
                    (group_index['author_actions']['compiler_invocations'] == 0
                     if group == 'frontier_seventeen_incoming' else group_index['compiler_invocations'] == 0),
                    'CP431 original packet is not source-only')
            packet_files = {row['path']: row for row in group_index['files']}
            packet_subjects = {row['module']: row for row in group_index['subjects']}
            require(len(packet_subjects) == len(group_index['subjects']) == 2,
                    'CP431 original packet subject set differs')
        for suffix in ('Algebra', 'Actual'):
            module = 'P196.W20ScalarT240.' + stem + suffix
            rel = 'source/' + module.replace('.', '/') + '.lean'
            file_path = group + '/' + rel
            name = CP431_ROOT + '/' + file_path
            subject = (parent_subjects if is_peer else current_subjects)[module]
            source = subject['source']
            require(subject['status'] == status and subject['relative_source'] == rel[7:] and
                    packet_subjects[module]['source'] == source and
                    (is_peer or packet_subjects[module]['status'] == status),
                    'CP431 source status or packet identity differs: ' + name)
            require(all(inventory[file_path][field] == packet_files[rel][field] == source[field]
                        for field in ('bytes', 'sha256', 'git_blob')),
                    'CP431 original source custody differs: ' + name)
            if is_peer:
                require(source in handoff['sources'], 'CP431 peer handoff source identity differs: ' + name)
            raw = regular(root, paths, name)
            require(name not in archived and len(raw) == source['bytes'] and digest(raw) == source['sha256'] and
                    git_blob(raw) == source['git_blob'] == entry['git_blobs'].get(name) and
                    entry['roles'].get(name) == CP431_ROLE,
                    'CP431 historical source bytes/role differ: ' + name)
            imports = lean_source.imports(raw.decode('utf-8'))
            require(imports == subject['imports'], 'CP431 historical lexical imports differ: ' + name)
            # Exact historical import references only; no provider build/acceptance.
            archived[name] = (CP431_ROLE, frozenset(imports))
            expected_paths.add(name)
    require(len(expected_paths) == 6 and set(entry['git_blobs']) == set(entry['roles']) == expected_paths,
            'CP431 manifest contains unclassified paths')


# CP432 native43 evidence custody, not the active registry. Original43 batch
# includes PASS receipts separately; all loose files in this exact checkpoint are
# either rejected original source copies or uninvoked source revisions/subjects.
CP432_ROOT = 'research/checkpoints/494839-source-progress-cp432'
CP432_LAYOUT = 'cp432-source-and-rejected-originals-v1'
CP432_HEAD = '2c7b21138ae427edaa7877cd32496f68392c48be'
CP432_ORIGINAL_HEAD = 'e842f750f386a39290991e77ef97a7d8bdc684d0'
CP432_EVIDENCE = {'CHECKPOINT.json': '434ccfd964dabe6ab70b116b886d1211d9443985',
 'original43/BATCH_RECEIPT.json': 'f95605239dd3e9e2d12b2cd4776147fced554f1e',
 'root61_fifteen_refined_current/EXACT_REVISIONS.json': '81aba203e0acfdc4027349122104e2e12b91defd',
 'frontier17_seventh/INDEX.json': 'bba15668fc28c45ca11fc382450f59643b97fcfd',
 'frontier43_additional/INDEX.json': '3135fdffa2e0b6911d640d5b82c9d6ac221e6026',
 'frontier43_repairs/INDEX.json': '9342758d94e5d114f94330307041dbb3a083c072',
 'root43_seven_repairs/INDEX.json': 'd41873b44979ad91725d36d5bfd4b44397ecd319',
 'root61_fifteen_refined_current/INDEX.json': '212086a6bbe7a74729ef1d69a7a9bcdc11260168',
 'semantic43_copied/INDEX.json': 'd93e70b3340445110b8aa43858789d298f548801',
 'semantic43_repairs/INDEX.json': 'cd919a065369201b2025658c54e32d27775eba77',
 'semantic69_future/INDEX.json': '4087e0ac63e9e92e5dae14554d4aabe72bcda537'}
CP432_GROUP_STATUSES = {'frontier17_seventh': 'SOURCE_ONLY_CURRENT_OUTSIDE_FROZEN_NATIVE43',
 'frontier43_additional': 'SOURCE_ONLY_UNINVOKED_SUCCESSORS',
 'frontier43_repairs': 'SOURCE_ONLY_UNINVOKED_SUCCESSORS',
 'root43_seven_repairs': 'SOURCE_ONLY_UNINVOKED',
 'root61_fifteen_refined_current': 'SOURCE_ONLY_UNINVOKED',
 'semantic43_copied': 'SOURCE_ONLY_UNINVOKED',
 'semantic43_repairs': 'SOURCE_ONLY_UNINVOKED_MEASURED_REPAIRS',
 'semantic69_future': 'SOURCE_ONLY_UNINVOKED_OUTSIDE43'}


def load_cp432(root, paths, entry, archived):
    """Content-bind the exact 48 CP432 raw sources, without proof promotion."""
    import lean_source
    require(entry['root'] == CP432_ROOT and entry['original_head'] == CP432_ORIGINAL_HEAD and
            entry['observed_head'] == CP432_HEAD and entry['evidence_git_blobs'] == CP432_EVIDENCE,
            'CP432 checkpoint/evidence pins differ')
    def evidence(name):
        raw = regular(root, paths, CP432_ROOT + '/' + name)
        require(git_blob(raw) == CP432_EVIDENCE[name], 'CP432 original evidence bytes differ: ' + name)
        return json.loads(raw)
    cp = evidence('CHECKPOINT.json')
    batch = evidence('original43/BATCH_RECEIPT.json')
    revisions = evidence('root61_fifteen_refined_current/EXACT_REVISIONS.json')
    require(cp['checkpoint'] == 'CP432' and cp['status'] == 'ORIGINAL43_RESULTS_MEASURED_REPAIRS_AND_NEW_ACTUAL_HISTORY_SOURCES' and
            cp['original43']['run'] == 52651592740 and cp['original43']['head'] == '537dfe3809f84be83ea39509db1202dfcdf7af85' and
            cp['original43']['batch']['git_blob'] == CP432_EVIDENCE['original43/BATCH_RECEIPT.json'] and
            cp['native44']['compiler_invocations'] == cp['native44']['workflow_mutations'] == 0 and
            revisions['status'] == 'ALL_THREE_REVISIONS_NEVER_INVOKED', 'CP432 original scope/status differs')
    original_results = {row['source']['git_blob']: row for row in batch['results']}
    require(len(original_results) == len(batch['results']) == 60 and
            batch['selected_source_count'] == 163 and batch['automatic_reentry_allowed'] is False and
            sum(row['status'] == 'REJECTED' for row in original_results.values()) == 19 and
            sum(row['status'] == 'PASS' for row in original_results.values()) == 41,
            'CP432 original batch scope differs')
    repaired = {r['source']['git_blob']: r for r in cp['measured_repairs']}
    rejected = {r['old']['git_blob']: r for r in cp['measured_repairs']}
    require(len(repaired) == len(rejected) == len(cp['measured_repairs']) == 19,
            'CP432 measured repairs differ')
    for blob, row in rejected.items():
        original = original_results[blob]
        require(original['status'] == 'REJECTED' and original['module'] == row['module'] and
                original['source'] == row['old'] and original['adoptable_object'] is False and
                original['original_invocations'] == 1 and original['exit_code'] != 0,
                'CP432 rejected original receipt differs: ' + blob)
    inventory = {r['path']: r for r in cp['files'] if r['path'].endswith('.lean')}
    require(len(inventory) == 48 and set(entry['git_blobs']) == set(entry['roles']) ==
            {CP432_ROOT + '/' + name for name in inventory}, 'CP432 exact raw inventory differs')
    retired = {step['old']['git_blob']: step['old'] for step in revisions['steps']}
    require(len(retired) == 2, 'CP432 historical revision scope differs')
    classified = set()
    for group, status in CP432_GROUP_STATUSES.items():
        index = evidence(group + '/INDEX.json')
        require(index['status'] == status, 'CP432 original packet status differs: ' + group)
        packet_rows = index.get('files', index.get('leaves'))
        packet = {r['path']: r for r in packet_rows if r['path'].endswith('.lean')}
        subjects = {r['source']['git_blob']: r for r in index['subjects']}
        require(len(subjects) == len(index['subjects']) and all(
            r['status'].startswith('SOURCE_ONLY_') for r in subjects.values()),
            'CP432 packet source statuses differ: ' + group)
        old_packets = {pin['git_blob']: (pin, r) for r in subjects.values()
                       for pin in [r.get('old_source', r.get('original_source'))] if pin is not None}
        expected = {name.split('/', 1)[1] for name in inventory if name.startswith(group + '/')}
        require(set(packet) == expected and len(packet) == sum(r['path'].endswith('.lean') for r in packet_rows),
                'CP432 exact packet raw paths differ: ' + group)
        for rel, record in packet.items():
            full_rel = group + '/' + rel
            name = CP432_ROOT + '/' + full_rel
            pin = {key: record[key] for key in ('git_blob', 'bytes', 'sha256')}
            blob = pin['git_blob']
            require(all(inventory[full_rel][key] == value for key, value in pin.items()),
                    'CP432 checkpoint/packet raw pin differs: ' + name)
            if blob in subjects:
                subject = subjects[blob]
                require(subject['source'] == pin and blob not in original_results,
                        'CP432 purported uninvoked source was entered or changed: ' + name)
                role = 'archived-inert-source-only'
                if blob in repaired:
                    require(repaired[blob]['source'] == pin and repaired[blob]['module'] == subject['module'],
                            'CP432 measured successor source differs: ' + name)
            elif blob in rejected:
                require(blob in old_packets and rejected[blob]['old'] == pin == old_packets[blob][0],
                        'CP432 rejected original copy differs: ' + name)
                role = 'archived-inert-attempt'
            elif blob in old_packets:
                old_pin, old_subject = old_packets[blob]
                require(old_pin == pin and old_subject.get('old_status') == 'UNINVOKED_MISSING_ACCEPTED_SUPPLIER' and
                        blob not in original_results, 'CP432 preentry source status differs: ' + name)
                role = 'archived-inert-source-only'
            else:
                require(group == 'root61_fifteen_refined_current' and blob in retired and retired[blob] == pin and
                        blob not in original_results, 'CP432 historical uninvoked revision differs: ' + name)
                role = 'archived-inert-source-only'
            raw = regular(root, paths, name)
            require(name not in archived and len(raw) == pin['bytes'] and digest(raw) == pin['sha256'] and
                    git_blob(raw) == blob == entry['git_blobs'][name] and entry['roles'][name] == role,
                    'CP432 original raw bytes/role differ: ' + name)
            imports = lean_source.imports(raw.decode('utf-8'))
            if blob in subjects:
                declared = [m.removeprefix('import ') for m in subjects[blob]['imports']]
                require(imports == declared, 'CP432 lexical source imports differ: ' + name)
            # Pin historical lexical references; never admit providers or count proof credit.
            archived[name] = (role, frozenset(imports))
            classified.add(name)
    require(classified == set(entry['git_blobs']) and
            sum(archived[name][0] == 'archived-inert-attempt' for name in classified) == 15,
            'CP432 archive coverage/role count differs')


# CP433 keeps five exact SOURCE_ONLY_UNINVOKED raw inputs. Original43's
# separate adopted receipts/objects do not confer acceptance on these sources.
CP433_ROOT = 'research/checkpoints/494839-source-progress-cp433'
CP433_LAYOUT = 'cp433-source-only-v1'
CP433_HEAD = '04d9b2376cec924175eb4010865af3065fe06eef'
CP433_EVIDENCE = {
    'CHECKPOINT.json': '006705599087bead446eded201dc51c704d91c25',
    'frontier17_sixth_nine/INDEX.json': 'de9bef3389177c8fb5661635142bfb786fbe37fd',
    'legacy39_zero_repair/INDEX.json': '0a86f1c9da2562150a757e55d724ae949c67be49',
    'semantic13_seven_late/INDEX.json': '6b9343cee449e393da00d4b31992f2a862754857',
}
CP433_GROUPS = {'frontier17_sixth_nine': 2, 'legacy39_zero_repair': 1, 'semantic13_seven_late': 2}


def load_cp433(root, paths, entry, archived):
    """Preserve exact uninvoked CP433 source-only inputs; do not promote them."""
    import lean_source
    require(entry['root'] == CP433_ROOT and entry['original_head'] == CP433_HEAD and
            entry['evidence_git_blobs'] == CP433_EVIDENCE, 'CP433 checkpoint/evidence pins differ')
    def evidence(name):
        raw = regular(root, paths, CP433_ROOT + '/' + name)
        require(git_blob(raw) == CP433_EVIDENCE[name], 'CP433 original evidence bytes differ: ' + name)
        return json.loads(raw)
    cp = evidence('CHECKPOINT.json')
    require(cp['checkpoint'] == 'CP433' and
            cp['status'] == 'COMPLETE_ORIGINAL43_CUSTODY_915_ADOPTION_AND_NEW_SOURCE_PROGRESS' and
            cp['native44_preparation']['status'] == 'NOT_FROZEN_NOT_ACTIVATED' and
            {r['packet'] for r in cp['current_source_only_work']} == set(CP433_GROUPS) and
            all(r['status'].startswith('SOURCE_ONLY_UNINVOKED') for r in cp['current_source_only_work']),
            'CP433 original source-only scope differs')
    inventory = {r['path']: r for r in cp['files'] if r['path'].endswith('.lean')}
    require(len(inventory) == 5 and set(inventory) == set(entry['git_blobs']) == set(entry['roles']),
            'CP433 exact raw inventory differs')
    seen = set()
    for group, count in CP433_GROUPS.items():
        index = evidence(group + '/INDEX.json')
        require(index['status'] == 'SOURCE_ONLY_UNINVOKED', 'CP433 group source status differs: ' + group)
        if group == 'legacy39_zero_repair':
            require(index['original_status'] == 'TIMEOUT_CONSUMED_COMPLETE' and index['original_index39'] == 0 and
                    index['native_invocations'] == index['provider_replays'] == 0,
                    'CP433 uninvoked timeout repair evidence differs')
            subjects = {index['current']['git_blob']: {'source': index['current'], 'imports': index['current_imports'],
                        'status': index['status']}}
        else:
            require(index['author_actions']['native'] in (False, 0), 'CP433 uninvoked group differs: ' + group)
            subjects = {r['source']['git_blob']: r for r in index['subjects']}
        packet_rows = index.get('files', index.get('leaves'))
        packet = {r['path']: r for r in packet_rows if r['path'].endswith('.lean')}
        expect = {name.removeprefix(CP433_ROOT + '/' + group + '/') for name in inventory
                  if name.startswith(CP433_ROOT + '/' + group + '/')}
        require(len(subjects) == len(packet) == count and set(packet) == expect,
                'CP433 packet raw source scope differs: ' + group)
        for rel, row in packet.items():
            name = CP433_ROOT + '/' + group + '/' + rel
            pin = {k: row[k] for k in ('git_blob', 'bytes', 'sha256')}
            subject = subjects[pin['git_blob']]
            require(subject['source'] == pin and subject['status'] == 'SOURCE_ONLY_UNINVOKED' and
                    all(inventory[name][k] == value for k,value in pin.items()),
                    'CP433 source status/identity differs: ' + name)
            raw = regular(root, paths, name)
            require(name not in archived and len(raw) == pin['bytes'] and digest(raw) == pin['sha256'] and
                    git_blob(raw) == pin['git_blob'] == entry['git_blobs'][name] and
                    entry['roles'][name] == 'archived-inert-source-only',
                    'CP433 historical raw bytes/role differ: ' + name)
            imports = lean_source.imports(raw.decode('utf-8'))
            require(imports == [m.removeprefix('import ') for m in subject['imports']],
                    'CP433 lexical historical imports differ: ' + name)
            archived[name] = ('archived-inert-source-only', frozenset(imports))
            seen.add(name)
    require(seen == set(inventory), 'CP433 incomplete archival coverage')


def load(root, paths):
    """Return path -> (evidence role, original checkpoint import universe)."""
    paths = set(paths)
    if MANIFEST not in paths:
        return {}
    manifest = json.loads(regular(root, paths, MANIFEST))
    require(manifest.get('schema') == 1 and isinstance(manifest.get('checkpoints'), list), 'invalid manifest')
    archived = {}
    for entry in manifest['checkpoints']:
        prefix = entry['root']
        require(re.fullmatch(r'research/checkpoints/[A-Za-z0-9_-]+', prefix), 'invalid checkpoint root')
        layout = entry.get('layout', 'independent-n76')
        if layout == CP433_LAYOUT:
            load_cp433(root, paths, entry, archived)
            continue
        if layout == CP432_LAYOUT:
            load_cp432(root, paths, entry, archived)
            continue
        if layout == CP431_LAYOUT:
            load_cp431(root, paths, entry, archived)
            continue
        if layout == 'earlier100-archive516-v1':
            load_earlier100_516(root, paths, entry, archived)
            continue
        if layout in ('manager529-k3', 'manager529-tail'):
            load_manager529(root, paths, entry, archived)
            continue
        if layout == EARLIER010_ENTRY['layout']:
            classified = load_earlier010(root, paths, entry)
            require(not (archived.keys() & classified.keys()), 'duplicate archived path')
            archived.update(classified)
            continue
        require(layout == 'independent-n76', 'unknown archive receipt layout')
        receipt_raw = regular(root, paths, entry['receipt'])
        require(digest(receipt_raw) == entry['receipt_sha256'], 'independent receipt digest differs')
        receipt = json.loads(receipt_raw)
        require(receipt['exact_head'] == entry['original_head'] and receipt['native_verification'] == 'PASS'
                and receipt['integration_readiness'] == 'BLOCKED', 'receipt scope differs')
        providers_path = prefix + '/evidence/providers.json'
        provider_raw = regular(root, paths, providers_path)
        require(git_blob(provider_raw) == entry['providers_git_blob'], 'provider manifest differs')
        providers = json.loads(provider_raw)
        require(len(providers) == entry['provider_count'], 'provider count differs')
        require(all(re.fullmatch(r'[0-9a-f]{64}', p.get('source', '')) and
                    re.fullmatch(r'[0-9a-f]{64}', p.get('olean', '')) for p in providers.values()),
                'provider identities missing')
        modules = receipt['modules']
        names = {m['module'] for m in modules}
        require(len(names) == len(modules) == receipt['accepted_modules'] == receipt['selected_modules'],
                'receipt module counts differ')
        closure = frozenset(providers) | names
        seen = set()
        for m in modules:
            module = m['module']
            require(re.fullmatch(r'P196(?:\.[A-Za-z0-9_]+)+', module), 'invalid module name')
            require(m['status'] == 'PASS' and m['retained_inputs_revalidated'] is True and
                    {s['stage'] for s in m['stages']} == {'compile', 'replay', 'audit'},
                    'module lacks independent scoped checks: ' + module)
            src = prefix + '/src/' + module.replace('.', '/') + '.lean'
            audit = prefix + '/audit/' + module.rsplit('.', 1)[-1] + '.lean'
            snapshot = 'snapshots/' + str(receipt['pr']) + '/'
            for name, receipt_path, sha, role in (
                (src, m['source'], m['source_sha256'], 'archived-independently-checked-source'),
                (audit, m['original_audit'], m['original_audit_sha256'], 'archived-original-audit-input'),
            ):
                require(receipt_path == snapshot + name, 'receipt path differs: ' + name)
                require(name not in archived and name in entry['git_blobs'], 'duplicate or unpinned path: ' + name)
                raw = regular(root, paths, name)
                require(digest(raw) == sha and git_blob(raw) == entry['git_blobs'][name],
                        'historical source bytes differ: ' + name)
                archived[name] = (role, closure)
                seen.add(name)
        require(seen == set(entry['git_blobs']), 'manifest contains unclassified paths')
    selected = {}
    for name, record in archived.items():
        current = current_path(paths, name)
        require(current not in selected, 'duplicate current archived path ' + current)
        selected[current] = record
    return selected


def partition(paths, registered, archived):
    """Every raw Lean path must be registered or explicitly content-bound historical evidence."""
    raw = {p for p in paths if p.endswith('.lean') or p in archived}
    require(not (set(archived) & registered), 'archive overlaps active registry')
    require(set(archived) <= raw, 'archived path missing from inventory')
    active = raw - set(archived)
    if active != registered:
        raise ValueError(f'Lean registry mismatch: unregistered={sorted(active-registered)}, missing={sorted(registered-active)}')
    return active


def check_imports(imports, active, archived, module_path):
    """Do not allow an archival input to satisfy a current active dependency."""
    missing = []
    historical_missing = []
    for path, module in imports:
        if module != 'P196' and not module.startswith('P196.'):
            continue
        if path in archived:
            if module not in archived[path][1]:
                historical_missing.append((path, module))
        elif module_path(module) not in active:
            missing.append((path, module))
    if missing:
        raise ValueError(f'Missing repository Lean imports: {missing}')
    require(not historical_missing, f'imports outside pinned checkpoint closure: {historical_missing}')
