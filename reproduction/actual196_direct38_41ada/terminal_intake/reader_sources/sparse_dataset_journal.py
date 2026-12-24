"""Exact warm-ICE dataset storage; no solver, folded-DFA, or probe imports.

Canonical dataset bytes are unchanged.  A full gzip is written at iteration 0
and every 128 iterations; other snapshots name the already durable refinement.
The reader verifies every file used after its checkpoint, including the
checkpoint's immediate predecessor receipt and journal.  Full history remains
the responsibility of warm_ice_records_sparse.audit_history.
"""
import copy
import gzip
import hashlib
import json
import os
from collections import OrderedDict
from pathlib import Path

SCHEMA = 'p196-sparse-dataset-journal-v1'
CHECKPOINT_INTERVAL = 128
JOURNAL_ONLY = {
    'next_query_sha256', 'added_clauses', 'new_variables', 'total_clauses',
    'total_variables', 'new_negative_chains', 'safety_witness',
    'closure_witness', 'native_search_state_saved',
}
_CACHE = OrderedDict()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def enc(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical_dataset_bytes(data):
    return enc(data) + b'\n'


def word(value):
    body, center = value
    require(all(type(x) is int and 0 <= x <= 18 for x in body), 'Invalid folded body')
    require(center is None or type(center) is int and 0 <= center <= 9, 'Invalid center')
    require((body and body[0] > 0) or
            (not body and type(center) is int and center > 0), 'Invalid leading fold')
    return tuple(body), center


def apply_refinement(data, journal):
    """Pure replay of derive_continuation.apply, with explicit runtime guards.

This is the globally safe monitor driver: a non-null direct safety negative is
an error in that driver, so this codec rejects it instead of inventing evidence.
No arithmetic trajectory or DFA computation occurs here.
"""
    d, j = data, journal
    i = j['iteration']
    require(type(i) is int and i >= 0 and
            d['cumulative_refinements'] == i == len(d['iterations']), 'Journal iteration mismatch')
    require(d['query_sha256'] == j['query_sha256'] and
            d['config_sha256'] == j['config_sha256'], 'Journal parent query/config mismatch')
    fragment = dict(iteration=i + 1, config_sha256=d['config_sha256'],
        parent_sha256=d['query_sha256'], clauses=j['added_clauses'],
        variables=j['new_variables'], total_clauses=j['total_clauses'],
        total_variables=j['total_variables'])
    require(sha(enc(fragment)) == j['next_query_sha256'], 'Journal next-query hash mismatch')
    require(d['clauses'] + len(j['added_clauses']) == j['total_clauses'], 'Clause delta mismatch')
    require(type(d['variables']) is int and d['variables'] >= 0 and
            type(j['total_variables']) is int and
            j['total_variables'] >= d['variables'] and
            len(j['new_variables']) == j['total_variables'] - d['variables'] and
            [v[0] for v in j['new_variables']] ==
            list(range(d['variables'] + 1, j['total_variables'] + 1)), 'Variable delta mismatch')
    neg = {word(r['fold']): r['integers'] for r in d['negative_chains']}
    require(len(neg) == len(d['negative_chains']) == len(d['negatives']) and
            set(neg) == set(map(word, d['negatives'])), 'Negative evidence differs from labels')
    new = set()
    for row in j['new_negative_chains']:
        w = word(row['fold'])
        require(w not in neg and w not in new, 'Duplicate new negative')
        neg[w] = row['integers']
        new.add(w)
    require(new == set(map(word, j['extra_negatives'])) and j['negative'] is None,
            'Journal negative additions differ from stored evidence')
    edges = {(word(u), word(v)) for u, v in d['implications']}
    require(len(edges) == len(d['implications']), 'Duplicate inherited implication')
    if j['implication'] is not None:
        edge = tuple(map(word, j['implication']))
        require(len(edge) == 2 and edge not in edges, 'Invalid or repeated implication')
        edges.add(edge)
    out = copy.deepcopy(d)
    out.update(negatives=sorted(neg, key=repr),
        negative_chains=[dict(fold=w, integers=neg[w]) for w in sorted(neg, key=repr)],
        implications=sorted(edges, key=repr), variables=j['total_variables'],
        clauses=j['total_clauses'], query_sha256=j['next_query_sha256'],
        cumulative_refinements=i + 1, bounded_probe_summary=j['bounded_probe_summary'])
    out['iterations'].append({k: v for k, v in j.items() if k not in JOURNAL_ONLY})
    return json.loads(enc(out)), fragment


def _index(iteration):
    require(type(iteration) is int and iteration >= 0, 'Invalid snapshot iteration')
    return f'{iteration:06d}'


def _receipt_path(rd, iteration):
    return rd / 'dataset_storage' / (_index(iteration) + '.json')


def _read_json(path):
    raw = path.read_bytes()
    value = json.loads(raw)
    require(enc(value) + b'\n' == raw, 'Noncanonical or truncated JSON: ' + str(path))
    return value, raw


def _atomic_immutable(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        require(path.read_bytes() == raw, 'Conflicting immutable snapshot: ' + str(path))
        return
    temporary = path.with_name(path.name + f'.pending-{os.getpid()}')
    require(not temporary.exists(), 'Unfinished owned storage write requires inspection')
    with temporary.open('xb') as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    # A hard-link commit cannot overwrite an unexpected concurrent writer.
    try:
        os.link(temporary, path)
    except FileExistsError:
        require(path.read_bytes() == raw, 'Concurrent snapshot differs')
    temporary.unlink()
    descriptor = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)


def _digest(value):
    return isinstance(value, str) and len(value) == 64 and all(c in '0123456789abcdef' for c in value)


def _load_receipt(rd, iteration):
    meta, raw = _read_json(_receipt_path(rd, iteration))
    require(meta.get('schema') == SCHEMA and meta.get('iteration') == iteration and
            meta.get('checkpoint_interval') == CHECKPOINT_INTERVAL, 'Snapshot receipt identity differs')
    require(all(type(meta.get(k)) is int and meta[k] >= 0 for k in ['clauses', 'variables']),
            'Invalid snapshot clause/variable counts')
    expected = 'gzip_checkpoint' if iteration % CHECKPOINT_INTERVAL == 0 else 'journal_delta'
    require(meta.get('kind') == expected, 'Snapshot violates periodic-checkpoint policy')
    require(type(meta.get('dataset_bytes')) is int and meta['dataset_bytes'] > 0 and
            all(_digest(meta.get(k)) for k in ['dataset_sha256', 'query_sha256', 'config_sha256']),
            'Invalid snapshot byte/query pins')
    return meta, raw


def _cache_put(rd, iteration, fingerprint, raw):
    key = (str(rd), iteration)
    _CACHE[key] = (fingerprint, raw)
    _CACHE.move_to_end(key)
    while len(_CACHE) > 2:
        _CACHE.popitem(last=False)


def _read_plan(rd, iteration):
    """Rehash all used storage/journal bytes even when a decoded value is cached."""
    base = iteration - iteration % CHECKPOINT_INTERVAL
    previous = _load_receipt(rd, base - 1) if base else None
    plans = []
    fingerprint = None
    packed = None
    for current in range(base, iteration + 1):
        meta, metadata_raw = _load_receipt(rd, current)
        require(all(type(meta.get(k)) is int and meta[k] >= 0 for k in ['clauses', 'variables']),
                'Invalid snapshot clause/variable counts')
        journal = None
        if current == 0:
            require(all(meta.get(k) is None for k in ['parent_iteration', 'parent_storage_sha256',
                'parent_dataset_sha256', 'journal_path', 'journal_sha256', 'journal_bytes']),
                'Initial snapshot unexpectedly has a parent')
        else:
            parent, parent_raw = previous
            require(meta.get('parent_iteration') == current - 1 and
                    meta.get('parent_storage_sha256') == sha(parent_raw) and
                    meta.get('parent_dataset_sha256') == parent['dataset_sha256'],
                    'Snapshot parent receipt/data hash differs')
            journal_name = f'refinements/{current - 1:06d}.json'
            require(meta.get('journal_path') == journal_name, 'Unexpected refinement path')
            journal, journal_raw = _read_json(rd / journal_name)
            require(meta.get('journal_sha256') == sha(journal_raw) and
                    meta.get('journal_bytes') == len(journal_raw), 'Refinement journal bytes differ')
            require(journal.get('iteration') == current - 1 and
                    journal.get('config_sha256') == parent['config_sha256'] == meta['config_sha256'] and
                    journal.get('query_sha256') == parent['query_sha256'] and
                    journal.get('next_query_sha256') == meta['query_sha256'],
                    'Refinement journal identity differs')
            fragment = dict(iteration=current, config_sha256=meta['config_sha256'],
                parent_sha256=parent['query_sha256'], clauses=journal['added_clauses'],
                variables=journal['new_variables'], total_clauses=journal['total_clauses'],
                total_variables=journal['total_variables'])
            require(sha(enc(fragment)) == meta['query_sha256'] and
                    parent['clauses'] + len(journal['added_clauses']) == meta['clauses'] == journal['total_clauses'] and
                    meta['variables'] == journal['total_variables'] and
                    meta['variables'] >= parent['variables'] and
                    len(journal['new_variables']) == meta['variables'] - parent['variables'] and
                    [v[0] for v in journal['new_variables']] ==
                    list(range(parent['variables'] + 1, meta['variables'] + 1)),
                    'Refinement fragment hash/counts differ')
        if current == base:
            packed_name = f'datasets/{current:06d}.json.gz'
            require(meta.get('gzip_path') == packed_name, 'Checkpoint payload path differs')
            packed = (rd / packed_name).read_bytes()
            require(meta.get('gzip_sha256') == sha(packed) and meta.get('gzip_bytes') == len(packed),
                    'Checkpoint gzip bytes differ')
        else:
            require(all(meta.get(k) is None for k in ['gzip_path', 'gzip_sha256', 'gzip_bytes']),
                    'Journal delta unexpectedly includes a full payload')
        commit_path = rd / 'query_commits' / f'{current:06d}.json'
        if commit_path.exists():
            commit, _ = _read_json(commit_path)
            for key, value in dict(iteration=current, dataset_sha256=meta['dataset_sha256'],
                    query_sha256=meta['query_sha256'], config_sha256=meta['config_sha256'],
                    total_clauses=meta['clauses'], total_variables=meta['variables']).items():
                require(commit.get(key) == value, 'Existing query commit differs: ' + key)
        fingerprint = sha(enc(dict(previous=fingerprint, receipt=sha(metadata_raw),
            journal=meta.get('journal_sha256'), checkpoint=meta.get('gzip_sha256'))))
        plans.append((meta, journal, fingerprint))
        previous = meta, metadata_raw
    return plans, packed


def _verify_raw(meta, raw):
    require(len(raw) == meta['dataset_bytes'] and sha(raw) == meta['dataset_sha256'],
            'Reconstructed canonical dataset bytes differ')
    data = json.loads(raw)
    require(canonical_dataset_bytes(data) == raw and
            data.get('cumulative_refinements') == meta['iteration'] == len(data['iterations']) and
            all(data.get(k) == meta[k] for k in ['query_sha256', 'config_sha256', 'clauses', 'variables']),
            'Dataset logical identity/canonical encoding differs')
    return data


def read_dataset_bytes(rd, iteration):
    """Reconstruct canonical bytes, failing closed on every required changed file."""
    _index(iteration)
    rd = Path(rd).resolve()
    plans, packed = _read_plan(rd, iteration)
    start = 0
    raw = None
    for offset in range(len(plans) - 1, -1, -1):
        meta, _, fingerprint = plans[offset]
        cached = _CACHE.get((str(rd), meta['iteration']))
        if cached is not None and cached[0] == fingerprint:
            raw = cached[1]
            data = _verify_raw(meta, raw)
            start = offset + 1
            break
    if raw is None:
        raw = gzip.decompress(packed)
        meta, journal, fingerprint = plans[0]
        data = _verify_raw(meta, raw)
        if journal is not None:
            require(data['iterations'][-1] == {k: v for k, v in journal.items() if k not in JOURNAL_ONLY}
                    and data['bounded_probe_summary'] == journal['bounded_probe_summary'],
                    'Checkpoint final journal projection differs')
        _cache_put(rd, meta['iteration'], fingerprint, raw)
        start = 1
    for meta, journal, fingerprint in plans[start:]:
        require(sha(raw) == meta['parent_dataset_sha256'], 'Decoded parent hash differs')
        data, _ = apply_refinement(data, journal)
        raw = canonical_dataset_bytes(data)
        _verify_raw(meta, raw)
        _cache_put(rd, meta['iteration'], fingerprint, raw)
    return raw


def write_snapshot(rd, iteration, data, last_journal):
    """Durably store exactly data; last_journal is its durable path or journal dict.

An identical existing snapshot is reusable.  Conflicting bytes, missing
parentage, or an unfinished owned temporary file are errors, never overwrites.
"""
    _index(iteration)
    rd = Path(rd).resolve()
    rd.mkdir(parents=True, exist_ok=True)
    raw = canonical_dataset_bytes(data)
    normalized = json.loads(raw)
    require(normalized.get('cumulative_refinements') == iteration == len(normalized['iterations']),
            'Snapshot iteration differs from dataset')
    parent_fields = dict(parent_iteration=None, parent_storage_sha256=None,
        parent_dataset_sha256=None, journal_path=None, journal_sha256=None, journal_bytes=None)
    if iteration == 0:
        require(last_journal is None, 'Initial snapshot cannot use a prior journal')
    else:
        journal_path = rd / 'refinements' / f'{iteration - 1:06d}.json'
        journal, journal_raw = _read_json(journal_path)
        if isinstance(last_journal, dict):
            require(enc(last_journal) == enc(journal), 'Supplied journal differs from durable bytes')
        else:
            require(last_journal is not None and Path(last_journal).resolve() == journal_path,
                    'Supplied journal path is not the preceding durable record')
        parent_raw = read_dataset_bytes(rd, iteration - 1)
        parent, parent_metadata = _load_receipt(rd, iteration - 1)
        derived, _ = apply_refinement(json.loads(parent_raw), journal)
        require(canonical_dataset_bytes(derived) == raw, 'Journal does not reconstruct the supplied dataset')
        parent_fields.update(parent_iteration=iteration - 1, parent_storage_sha256=sha(parent_metadata),
            parent_dataset_sha256=sha(parent_raw), journal_path=str(journal_path.relative_to(rd)),
            journal_sha256=sha(journal_raw), journal_bytes=len(journal_raw))
    checkpoint = iteration % CHECKPOINT_INTERVAL == 0
    receipt = dict(schema=SCHEMA, iteration=iteration, checkpoint_interval=CHECKPOINT_INTERVAL,
        kind='gzip_checkpoint' if checkpoint else 'journal_delta',
        dataset_sha256=sha(raw), dataset_bytes=len(raw),
        query_sha256=normalized['query_sha256'], config_sha256=normalized['config_sha256'],
        clauses=normalized['clauses'], variables=normalized['variables'],
        gzip_path=None, gzip_sha256=None, gzip_bytes=None, **parent_fields)
    if checkpoint:
        payload = gzip.compress(raw, mtime=0)
        relative = f'datasets/{iteration:06d}.json.gz'
        receipt.update(gzip_path=relative, gzip_sha256=sha(payload), gzip_bytes=len(payload))
        _atomic_immutable(rd / relative, payload)
    _atomic_immutable(_receipt_path(rd, iteration), enc(receipt) + b'\n')
    # All pins are re-read after commit.  Only then may the already checked raw
    # value enter the bounded cache; subsequent reads rehash its complete plan.
    plans, _ = _read_plan(rd, iteration)
    require(plans[-1][0] == receipt, 'Stored receipt changed during commit')
    _verify_raw(receipt, raw)
    _cache_put(rd, iteration, plans[-1][2], raw)
    return receipt
