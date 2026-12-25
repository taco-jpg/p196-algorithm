"""Data-only coverage from immutable window7; no inverse/physical evaluation."""
from pathlib import Path
import collections, datetime, gzip, hashlib, json, resource, sqlite3, time

BASE = Path('/workspace/scratch/4b38b451f007')
DB = BASE / 'p196_thirteenth_backward_zero_v1/result/backward_zero.sqlite3'
OUT = Path(__file__).resolve().parent
EXPECTED = 'a8ff92cf134bb116714ac0f191df7a6fa588e335b7b4eb081c3056dd570708db'

def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1048576), b''):
            h.update(block)
    return h.hexdigest()

def main():
    started = time.monotonic()
    assert not (OUT / 'report.json').exists(), 'Do not repeat the data query.'
    resource.setrlimit(resource.RLIMIT_AS, (536870912, 536870912))
    resource.setrlimit(resource.RLIMIT_CPU, (20, 20))
    assert sha(DB) == EXPECTED
    db = sqlite3.connect('file:' + str(DB) + '?mode=ro', uri=True)
    db.row_factory = sqlite3.Row
    db.execute('PRAGMA query_only=ON')
    empty = {bytes(r['key']): dict(r) for r in db.execute(
        'SELECT key,n,y,complete,records,chain FROM queries WHERE complete=1 AND records=0')}
    assert all(r['y'] == 0 and r['n'] == len(k)-1 for k, r in empty.items())
    counts, classes, records = collections.Counter(), collections.Counter(), []
    complete_dead = pending_dead = 0
    for row in db.execute('SELECT id,ports,centre_mask,complete FROM nodes WHERE id=root_id ORDER BY id'):
        ports = bytes(row['ports'])
        hit = next((b'\0' + ports[-n:] for n in range(1, 14)
                    if b'\0' + ports[-n:] in empty), None)
        if hit is None:
            counts['no_known_empty_suffix'] += 1
        else:
            counts[str(len(hit)-1)] += 1
            classes[hit.hex()] += 1
            if row['complete']:
                complete_dead += 1
            else:
                pending_dead += 1
        records.append({'root': row['id'], 'ports': ports.hex(),
            'centre_mask': row['centre_mask'], 'full_target_complete': bool(row['complete']),
            'shortest_known_empty_suffix_key': None if hit is None else hit.hex()})
    assert len(records) == 125268
    db.close()
    assert sha(DB) == EXPECTED
    used = []
    for key, coverage in sorted(classes.items(), key=lambda item: (len(item[0]), item[0])):
        k = bytes.fromhex(key)
        assert not any(b'\0' + k[-n:] in empty for n in range(1, len(k)-1))
        q = empty[k]
        used.append({'key': key, 'length': q['n'], 'records': 0,
            'original_complete_query_chain': q['chain'], 'covered_roots': coverage,
            'ports': [[c & 1, (c >> 1) & 1, (c >> 2) & 1, (c >> 4)-1, True]
                      for c in k[1:]]})
    raw = (json.dumps(records, separators=(',', ':')) + '\n').encode()
    output = OUT / 'root_classification.json.gz'
    with output.open('wb') as f:
        with gzip.GzipFile(filename='', fileobj=f, mode='wb', mtime=0) as z:
            z.write(raw)
    suffixes = OUT / 'minimal_used_empty_suffixes.json'
    suffixes.write_text(json.dumps(used, indent=2) + '\n')
    report = {'status': 'SAVED_CACHE_SUFFIX_COVERAGE_ONLY',
        'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'input_commit': '526b8bba772653a243716635ed757041ce0eb5ba',
        'database_sha256': EXPECTED, 'roots': len(records),
        'coverage_by_shortest_known_empty_suffix_length': dict(counts),
        'distinct_used_minimal_empty_suffixes': len(used),
        'complete_dead_roots': complete_dead,
        'pending_roots_already_forced_dead_by_saved_suffix': pending_dead,
        'root_classification': {'path': str(output), 'bytes': output.stat().st_size,
            'sha256': sha(output), 'uncompressed_sha256': hashlib.sha256(raw).hexdigest()},
        'minimal_suffixes': {'path': str(suffixes), 'bytes': suffixes.stat().st_size,
            'sha256': sha(suffixes)},
        'algorithm_seconds': time.monotonic() - started,
        'peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        'new_inverse_queries': 0, 'physical_calls': 0, 'native_processes': 0,
        'scope': 'Complete empty suffixes force full inverseFeed empty by tail-first flatMap. Unknown is not empty. Data-only coverage, pending Lean certificate; no graph closure or196 exclusion.'}
    path = OUT / 'report.json'
    path.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))
    print('REPORT_SHA256', sha(path))

if __name__ == '__main__':
    main()
