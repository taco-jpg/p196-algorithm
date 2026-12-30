"""Classify exact loose historical Lean files without admitting them to the active build."""
import hashlib
import json
from pathlib import PurePosixPath
import re
import stat

MANIFEST = 'docs/audit/archived_lean_paths.json'


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError('Archived Lean classification: ' + message)


def regular(root, paths, name):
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
        pinned(root, paths, 'lean/' + module.replace('.', '/') + '.lean', pin)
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

# Exact historical inputs from the failed original maintenance candidate.
# This fixed receipt does not authorize active modules or new native acceptance.
MAINTENANCE01_ENTRY = {
    "layout": "root797-maintenance01-history-v1",
    "root": "research/checkpoints/494839-source-progress-cp431",
    "roots": [
        "research/checkpoints/494839-source-progress-cp431",
        "research/checkpoints/four-small-base-future-filter-core-hosted245",
        "research/checkpoints/original-native243-full-failure"
    ],
    "original_head": "db9b1cee88d24250c6ebe69032b199fc2f9cd119",
    "receipt": "docs/audit/root797-maintenance01-historical-lean.json",
    "receipt_git_blob": "23350f75b5760028525f8b47abaa201368f43627",
    "receipt_sha256": "2348dec22031193c58e0fd70410ff24f3a2415eaef7597a85107aac1143aef0a"
}


def load_maintenance01_history(root, paths, entry, archived):
    """Classify only eleven content-pinned historical paths, preserving source status."""
    import lean_source
    from collections import Counter

    require(entry == MAINTENANCE01_ENTRY, 'maintenance01 manifest scope differs')
    receipt_raw = pinned(root, paths, entry['receipt'],
                         (entry['receipt_git_blob'], entry['receipt_sha256']))
    receipt = json.loads(receipt_raw)
    require(receipt['schema'] == 'p196-root797-maintenance01-historical-lean-v1' and
            receipt['scope'] == 'archive-only; no active proof promotion' and
            receipt['original_candidate'] == entry['original_head'] and
            receipt['roots'] == entry['roots'], 'maintenance01 receipt scope differs')
    for item in receipt['evidence']:
        raw = pinned(root, paths, item['path'], (item['git_blob_sha1'], item['sha256']))
        require(len(raw) == item['bytes'], 'maintenance01 evidence size differs: ' + item['path'])
    rows = receipt['files']
    expected_roles = {
        'archived-inert-source-only': 6,
        'archived-inert-provider-copy': 2,
        'archived-original-audit-input': 1,
        'archived-inert-attempt': 1,
        'archived-inert-stage-copy': 1,
    }
    require(len(rows) == 11 and Counter(row['role'] for row in rows) == expected_roles
            and receipt['role_counts'] == expected_roles,
            'maintenance01 historical role coverage differs')
    seen = set()
    for row in rows:
        name = row['path']
        require(name.endswith('.lean') and
                any(name.startswith(prefix + '/') for prefix in entry['roots']) and
                name not in seen and name not in archived,
                'maintenance01 duplicate or out-of-scope path: ' + name)
        raw = pinned(root, paths, name, (row['git_blob_sha1'], row['sha256']))
        require(len(raw) == row['bytes'], 'maintenance01 historical source size differs: ' + name)
        imports = lean_source.imports(raw.decode('utf-8'))
        require(imports == row['imports'], 'maintenance01 historical import references differ: ' + name)
        # These exact lexical references cannot satisfy an active dependency.
        archived[name] = (row['role'], frozenset(imports))
        seen.add(name)
    require(len(seen) == 11, 'maintenance01 historical path coverage differs')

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
        if layout == MAINTENANCE01_ENTRY['layout']:
            load_maintenance01_history(root, paths, entry, archived)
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
    return archived


def partition(paths, registered, archived):
    """Every raw Lean path must be registered or explicitly content-bound historical evidence."""
    raw = {p for p in paths if p.endswith('.lean')}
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
