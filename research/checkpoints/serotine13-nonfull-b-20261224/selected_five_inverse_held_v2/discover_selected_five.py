"""Held source: five labelled ancestor graphs using the authoritative old cache.

This adapter does not edit or copy the original inverse-query implementation.
The global FIFO graph is paused. Only original cache journal events may append
to its database; every other global state field remains exactly unchanged.
Selected graph states retain their terminal label, centre digit, and tail data.
No finite-height, original196 membership, or P196 result is asserted.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
import resource
import sqlite3
import time

ROOT = Path(__file__).resolve().parent
PINS = ROOT / 'pins.json'
LABELS = ROOT / 'terminal_labels.json'
OUT = ROOT / 'result'
DBFILE = OUT / 'selected_five.sqlite3'
EMPTY = hashlib.sha256(b'').hexdigest()
CLOCK = (0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0)
CACHE_FIELDS = {'seq', 'head', 'cache_queries', 'cache_complete',
                'cache_empty', 'cache_records'}
CACHE_EVENTS = {'cache_query_created', 'cache_empty_suffix_identity',
                'cache_query_complete', 'cache_query_advanced'}
LIMITS = {'algorithm_seconds': 20, 'memory_bytes': 536870912,
          'cpu_seconds': 30, 'nodes': 250000, 'edges': 1000000,
          'launch_free_disk_bytes': 104857600,
          'disk_reserve_bytes': 33554432}


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            h.update(block)
    return h.hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat()


def free_bytes():
    stat = os.statvfs(ROOT)
    return stat.f_bavail * stat.f_frsize


def atomic_json(path, value):
    temporary = path.with_suffix(path.suffix + '.tmp')
    with temporary.open('w') as stream:
        stream.write(canonical(value) + '\n')
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)
    descriptor = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)


def fifo_frame(state):
    return {key: value for key, value in state.items()
            if key not in CACHE_FIELDS}


def load_engine(path):
    spec = importlib.util.spec_from_file_location('p196_exact_old_cache_engine', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def cache_authorizer(action, table, column, database, trigger):
    if action in (sqlite3.SQLITE_INSERT, sqlite3.SQLITE_UPDATE, sqlite3.SQLITE_DELETE):
        if table not in {'meta', 'queries', 'answers', 'journal'}:
            return sqlite3.SQLITE_DENY
        if table == 'journal' and action != sqlite3.SQLITE_INSERT:
            return sqlite3.SQLITE_DENY
        if table in {'queries', 'answers'} and action == sqlite3.SQLITE_DELETE:
            return sqlite3.SQLITE_DENY
    if action in (sqlite3.SQLITE_CREATE_TABLE, sqlite3.SQLITE_DROP_TABLE,
                  sqlite3.SQLITE_ALTER_TABLE):
        return sqlite3.SQLITE_DENY
    return sqlite3.SQLITE_OK


def borrow_cache(engine, database, original_pins, frame, start):
    class Cache(engine.Search):
        def commit(self, kind, payload):
            assert kind in CACHE_EVENTS, 'Selected adapter may append only original cache events.'
            assert fifo_frame(self.state) == self.frozen_fifo
            engine.Search.commit(self, kind, payload)
            assert fifo_frame(self.state) == self.frozen_fifo

    # Deliberately do not call Search.__init__, seed, graph, or run.
    cache = Cache.__new__(Cache)
    cache.db = database
    cache.pins = original_pins
    cache.start = start
    cache.started = utc()
    cache.primitive = Path(original_pins['primitive']['path'])
    cache.seedfile = Path(original_pins['terminal_vectors']['path'])
    cache.pin_hash = file_hash(engine.PINS)
    cache.inverse = None
    cache.window_component_calls = 0
    cache.status = 'SELECTED_CACHE_ONLY'
    cache.state = json.loads(database.execute(
        "SELECT value FROM meta WHERE key='state'").fetchone()[0])
    cache.frozen_fifo = frame
    assert fifo_frame(cache.state) == frame
    assert cache.state['components'] == 836
    assert not cache.state['window_active']
    assert cache.state['pins_sha256'] == cache.pin_hash
    return cache


SCHEMA = '''
CREATE TABLE meta(key TEXT PRIMARY KEY,value TEXT NOT NULL);
CREATE TABLE terminals(label INTEGER PRIMARY KEY,record TEXT NOT NULL);
CREATE TABLE nodes(id INTEGER PRIMARY KEY,terminal_label INTEGER NOT NULL,
 ports BLOB NOT NULL,depth INTEGER NOT NULL,parent INTEGER,parent_answer INTEGER,
 parent_input INTEGER,complete INTEGER NOT NULL,UNIQUE(terminal_label,ports));
CREATE TABLE edges(id INTEGER PRIMARY KEY,previous INTEGER NOT NULL,
 current INTEGER NOT NULL,input INTEGER NOT NULL,answer_index INTEGER NOT NULL);
CREATE TABLE journal(seq INTEGER PRIMARY KEY,kind TEXT NOT NULL,payload TEXT NOT NULL,
 previous_hash TEXT NOT NULL,hash TEXT NOT NULL);
'''


class SelectedSearch:
    def __init__(self, pins, labels, engine, original_pins, resume):
        self.pins = pins
        self.labels = labels
        self.engine = engine
        self.started = utc()
        self.start = time.monotonic()
        self.pin_hash = file_hash(PINS)
        self.status = 'RUNNING'
        self.global_path = Path(pins['authoritative']['database'])
        self.global_out = self.global_path.parent
        self.global_input_hash = file_hash(self.global_path)
        global_latest = json.loads((self.global_out / 'latest.json').read_text())
        assert global_latest['database_sha256'] == self.global_input_hash
        assert file_hash(self.global_out / global_latest['report']) == global_latest['report_sha256']
        assert not Path(str(self.global_path) + '-wal').exists() or \
            Path(str(self.global_path) + '-wal').stat().st_size == 0
        if resume:
            assert DBFILE.exists() and (OUT / 'latest.json').exists()
            prior = json.loads((OUT / 'latest.json').read_text())
            assert file_hash(OUT / prior['report']) == prior['report_sha256']
            assert prior['selected_database_sha256'] == file_hash(DBFILE)
            assert prior['authoritative_database_sha256'] == self.global_input_hash
            assert not Path(str(DBFILE) + '-wal').exists() or \
                Path(str(DBFILE) + '-wal').stat().st_size == 0
        else:
            assert not OUT.exists(), 'Never replace selected progress.'
            assert self.global_input_hash == pins['authoritative']['initial_database_sha256']
            assert file_hash(self.global_out / 'latest.json') == pins['authoritative']['initial_latest_sha256']
            OUT.mkdir()
        self.global_db = sqlite3.connect(self.global_path, isolation_level=None)
        self.global_db.row_factory = sqlite3.Row
        for pragma in ['journal_mode=WAL', 'synchronous=FULL', 'wal_autocheckpoint=128',
                       'cache_size=-8192', 'temp_store=FILE']:
            self.global_db.execute('PRAGMA ' + pragma)
        global_state = json.loads(self.global_db.execute(
            "SELECT value FROM meta WHERE key='state'").fetchone()[0])
        assert global_state['seq'] == global_latest['journal_sequence']
        assert global_state['head'] == global_latest['journal_head']
        assert global_state['components'] == 836 and not global_state['window_active']
        self.global_before = json.loads(canonical(global_state))
        self.frame = fifo_frame(global_state)
        assert self.frame['window'] == pins['authoritative']['frozen_window']
        assert self.frame['next_source'] == pins['authoritative']['frozen_next_source']
        assert self.frame['active_source'] == pins['authoritative']['frozen_active_source']
        assert self.frame['child_cursor'] == pins['authoritative']['frozen_child_cursor']
        assert self.frame['nodes'] == pins['authoritative']['frozen_nodes']
        assert self.frame['edges'] == pins['authoritative']['frozen_edges']
        self.db = sqlite3.connect(DBFILE, isolation_level=None)
        self.db.row_factory = sqlite3.Row
        for pragma in ['journal_mode=WAL', 'synchronous=FULL', 'wal_autocheckpoint=128',
                       'cache_size=-4096', 'temp_store=FILE']:
            self.db.execute('PRAGMA ' + pragma)
        if resume:
            self.state = json.loads(self.db.execute(
                "SELECT value FROM meta WHERE key='state'").fetchone()[0])
            assert self.state['pins_sha256'] == self.pin_hash
            assert not self.state['window_active']
            assert self.state['seq'] == prior['journal_sequence']
            assert self.state['head'] == prior['journal_head']
            assert self.state['global_fifo_frame'] == self.frame
            saved = [json.loads(row['record']) for row in self.db.execute(
                'SELECT record FROM terminals ORDER BY label')]
            assert saved == (labels if self.state['seeded'] else [])
        else:
            self.db.executescript(SCHEMA)
            self.state = {'seq': 0, 'head': EMPTY, 'window': 0, 'window_active': False,
                          'nodes': 0, 'edges': 0, 'completed': 0, 'next_source': 0,
                          'active_source': None, 'child_cursor': 0, 'seeded': False,
                          'max_min_distance': 0, 'pins_sha256': self.pin_hash,
                          'global_fifo_frame': self.frame}
            self.begin()
            self.commit('initialized', {'driver_sha256': pins['driver_sha256'],
                                       'global_input': self.global_input_hash})
        self.validate_terminal_labels()
        self.global_db.set_authorizer(cache_authorizer)
        self.cache = borrow_cache(engine, self.global_db, original_pins, self.frame, self.start)
        self.begin()
        self.state['window'] += 1
        self.state['window_active'] = True
        self.commit('window_started', {'utc': self.started, 'pid': os.getpid(),
                                      'global_input': self.global_input_hash,
                                      'global_sequence': global_state['seq'],
                                      'global_head': global_state['head']})

    def validate_terminal_labels(self):
        assert len(self.labels) == 5
        assert [r['terminal_label'] for r in self.labels] == list(range(5))
        for row in self.labels:
            ports = bytes.fromhex(row['ports_hex'])
            self.engine.validate_ports(ports)
            assert row['clock'] == list(CLOCK)
            assert row['source_tail'] == {'pairs': [], 'center': 2 * row['centre_digit']}
            assert row['cut12_tail'] == {'pairs': [15, 5], 'center': 0}
            assert row['final_tail'] == {'pairs': [11, 11], 'center': 0}
            assert row['terminal_residue'] == (11 - row['centre_digit']) % 11
            original = self.global_db.execute('SELECT * FROM nodes WHERE id=?',
                                              (row['global_root_id'],)).fetchone()
            assert original is not None and original['ports'] == ports
            assert original['root_id'] == original['id'] and original['depth'] == 0
            assert original['centre_digit'] == row['centre_digit']
            assert original['centre_mask'] == 1 << row['centre_digit']

    def check(self):
        self.cache.check()

    def begin(self):
        self.db.execute('BEGIN IMMEDIATE')

    def commit(self, kind, payload):
        assert self.db.in_transaction
        sequence = self.state['seq'] + 1
        previous = self.state['head']
        data = canonical({'payload': payload, 'state_after': {
            k: v for k, v in self.state.items() if k not in ('seq', 'head')}})
        head = digest(bytes.fromhex(previous) + kind.encode() + data.encode())
        self.db.execute('INSERT INTO journal VALUES(?,?,?,?,?)',
                        (sequence, kind, data, previous, head))
        self.state['seq'] = sequence
        self.state['head'] = head
        self.db.execute("INSERT OR REPLACE INTO meta VALUES('state',?)", (canonical(self.state),))
        self.db.execute('COMMIT')

    def seed(self):
        if self.state['seeded']:
            return
        self.check()
        assert self.frame['nodes'] + 5 <= self.pins['limits']['nodes']
        self.begin()
        for row in self.labels:
            label = row['terminal_label']
            self.db.execute('INSERT INTO terminals VALUES(?,?)', (label, canonical(row)))
            self.db.execute('INSERT INTO nodes VALUES(?,?,?,?,?,?,?,?)',
                            (label, label, bytes.fromhex(row['ports_hex']), 0,
                             None, None, None, 0))
        self.state['nodes'] = 5
        self.state['seeded'] = True
        self.commit('five_terminals_seeded', {'labels': self.labels})

    def graph(self):
        while True:
            self.check()
            if self.state['active_source'] is None:
                source = self.state['next_source']
                if source == self.state['nodes']:
                    assert self.state['completed'] == self.state['nodes']
                    self.status = 'COMPLETE_SELECTED_FIVE_ANCESTOR_GRAPH'
                    return
                self.begin()
                self.state['active_source'] = source
                self.state['child_cursor'] = 0
                self.commit('source_started', {'source': source})
            source = self.state['active_source']
            node = self.db.execute('SELECT * FROM nodes WHERE id=?', (source,)).fetchone()
            assert node is not None and not node['complete']
            key = bytes([0]) + node['ports']
            query = self.cache.ensure_query(key)
            assert query['complete'] and query['n'] == 13 and query['y'] == 0
            if self.state['child_cursor'] == query['records']:
                self.begin()
                self.db.execute('UPDATE nodes SET complete=1 WHERE id=?', (source,))
                self.state['completed'] += 1
                self.state['next_source'] = source + 1
                self.state['active_source'] = None
                self.state['child_cursor'] = 0
                self.commit('source_complete', {'source': source, 'key': key.hex(),
                                               'answers': query['records'], 'chain': query['chain']})
            else:
                self.advance_graph(node, key, query)

    def advance_graph(self, node, key, query):
        cursor = self.state['child_cursor']
        new_nodes, new_ids, edges = [], {}, []
        stop = None
        rows = self.global_db.execute(
            'SELECT * FROM answers WHERE key=? AND idx>=? ORDER BY idx LIMIT 128',
            (key, cursor)).fetchall()
        assert rows
        for row in rows:
            assert row['idx'] == cursor
            if self.frame['edges'] + self.state['edges'] + len(edges) >= self.pins['limits']['edges']:
                stop = 'COMBINED_EDGE_BOUND'
                break
            ports = row['ports']
            self.engine.validate_ports(ports)
            old = self.db.execute('SELECT id FROM nodes WHERE terminal_label=? AND ports=?',
                                  (node['terminal_label'], ports)).fetchone()
            previous = old['id'] if old is not None else new_ids.get(ports)
            if previous is None:
                if self.frame['nodes'] + self.state['nodes'] + len(new_nodes) >= self.pins['limits']['nodes']:
                    stop = 'COMBINED_NODE_BOUND'
                    break
                previous = self.state['nodes'] + len(new_nodes)
                new_ids[ports] = previous
                new_nodes.append((previous, node['terminal_label'], ports, node['depth'] + 1,
                                  node['id'], row['idx'], row['a'], 0))
            edges.append((self.state['edges'] + len(edges), previous,
                          node['id'], row['a'], row['idx']))
            cursor += 1
        if not edges:
            assert stop
            raise self.engine.Bound(stop)
        self.begin()
        self.db.executemany('INSERT INTO nodes VALUES(?,?,?,?,?,?,?,?)', new_nodes)
        self.db.executemany('INSERT INTO edges VALUES(?,?,?,?,?)', edges)
        self.state['nodes'] += len(new_nodes)
        self.state['edges'] += len(edges)
        self.state['child_cursor'] = cursor
        if new_nodes:
            self.state['max_min_distance'] = max(self.state['max_min_distance'], node['depth'] + 1)
        self.commit('source_advanced', {
            'source': node['id'], 'terminal_label': node['terminal_label'],
            'key': key.hex(), 'complete_query_chain': query['chain'], 'next_child': cursor,
            'new_nodes': [[x[0], x[1], x[2].hex(), *x[3:]] for x in new_nodes],
            'ordered_edges': edges})
        if stop:
            raise self.engine.Bound(stop)

    def run(self):
        error = None
        try:
            # components==836 was checked first, so this unchanged method only
            # reads the completed table; it never imports the physical primitive.
            self.cache.component_table()
            assert self.cache.window_component_calls == 0
            self.seed()
            self.graph()
        except self.engine.Bound as bound:
            self.status = str(bound)
        except BaseException as failure:
            self.status = 'ERROR_PRESERVED'
            error = failure
        finally:
            self.finish(error)
        if error is not None:
            raise error

    def finish(self, error):
        for db in (self.db, self.global_db):
            if db.in_transaction:
                db.execute('ROLLBACK')
        self.state = json.loads(self.db.execute(
            "SELECT value FROM meta WHERE key='state'").fetchone()[0])
        self.cache.state = json.loads(self.global_db.execute(
            "SELECT value FROM meta WHERE key='state'").fetchone()[0])
        assert fifo_frame(self.cache.state) == self.frame
        assert self.cache.window_component_calls == 0
        global_after = json.loads(canonical(self.cache.state))
        self.begin()
        self.state['window_active'] = False
        self.commit('window_finished', {
            'status': self.status, 'utc': utc(),
            'global_sequence': global_after['seq'], 'global_head': global_after['head'],
            'error': None if error is None else {'type': type(error).__name__, 'message': str(error)}})
        partial = self.global_db.execute('SELECT COUNT(*) FROM queries WHERE complete=0').fetchone()[0]
        selected_counts = {k: self.state[k] for k in ('nodes', 'edges', 'completed', 'max_min_distance')}
        global_counts = {k: global_after[k] for k in ('components', 'roots', 'nodes', 'edges',
                         'completed', 'cache_queries', 'cache_complete', 'cache_empty', 'cache_records')}
        for db in (self.db, self.global_db):
            db.execute('PRAGMA wal_checkpoint(TRUNCATE)')
            db.close()
        global_hash = file_hash(self.global_path)
        selected_hash = file_hash(DBFILE)
        number = str(self.state['window']).zfill(4)
        report_name = 'window' + number + '.json'
        handoff_name = 'selected_five_cache_' + self.pin_hash[:16] + '_' + number + '.json'
        report = {
            'schema': 'p196-selected-five-window-v1', 'status': self.status,
            'window': self.state['window'], 'started_at_utc': self.started, 'finished_at_utc': utc(),
            'algorithm_seconds': time.monotonic() - self.start,
            'peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            'selected_counts': selected_counts, 'global_counts': global_counts,
            'pending': {'source': self.state['active_source'], 'child_cursor': self.state['child_cursor'],
                        'unfinished_shared_queries': partial},
            'global_fifo_frame_before_and_after': self.frame,
            'global_before': {'database_sha256': self.global_input_hash,
                              'journal_sequence': self.global_before['seq'], 'journal_head': self.global_before['head']},
            'global_after': {'database_sha256': global_hash, 'journal_sequence': global_after['seq'],
                             'journal_head': global_after['head']},
            'journal_sequence': self.state['seq'], 'journal_head': self.state['head'],
            'selected_database_sha256': selected_hash, 'selected_database_bytes': DBFILE.stat().st_size,
            'pins_sha256': self.pin_hash, 'driver_sha256': file_hash(Path(__file__)),
            'original_driver_sha256': self.pins['engine']['sha256'],
            'terminal_labels_sha256': file_hash(LABELS), 'terminal_labels': self.labels,
            'original_nexts_calls': 0, 'ordinary_orbit_evaluations': 0, 'native_processes': 0,
            'global_fifo_mutations': 0, 'global_graph_mutations': 0,
            'authoritative_cache_events_appended': global_after['seq'] - self.global_before['seq'],
            'other_terminal_roots_out_of_scope': 125263,
            'scope': 'Full bounded predecessors of five labelled saved terminals only; no global terminal coverage.',
            'depth_scope': 'Minimum discovery distances are not maximum walk lengths.',
            'verification': 'NUMERICAL_ONLY_PENDING_LEAN', 'P196_resolved': False,
            'global_handoff_report': handoff_name}
        handoff = {
            'schema': 'p196-selected-cache-handoff-v1', 'status': 'CACHE_ONLY_SELECTED_WINDOW_SEALED',
            'global_fifo_window_unchanged': self.frame['window'],
            'database_sha256': global_hash, 'database_bytes': self.global_path.stat().st_size,
            'journal_sequence': global_after['seq'], 'journal_head': global_after['head'],
            'fifo_frame': self.frame, 'global_before': report['global_before'],
            'selected_report_path': str(OUT / report_name),
            'selected_report_sha256': digest((canonical(report) + '\n').encode()),
            'resume_requirement': 'Do not use the old window-number snapshot wrapper. Use a separately reviewed handoff-aware wrapper or direct unchanged driver with equivalent guards and preservation.'}
        assert not (OUT / report_name).exists()
        assert not (self.global_out / handoff_name).exists()
        atomic_json(OUT / report_name, report)
        atomic_json(self.global_out / handoff_name, handoff)
        atomic_json(self.global_out / 'latest.json', {
            'report': handoff_name, 'report_sha256': file_hash(self.global_out / handoff_name),
            'database_sha256': global_hash, 'journal_sequence': global_after['seq'],
            'journal_head': global_after['head']})
        atomic_json(OUT / 'latest.json', {
            'report': report_name, 'report_sha256': file_hash(OUT / report_name),
            'selected_database_sha256': selected_hash, 'authoritative_database_sha256': global_hash,
            'journal_sequence': self.state['seq'], 'journal_head': self.state['head']})
        print(canonical(report))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--resume', action='store_true')
    args = parser.parse_args()
    if not args.execute:
        print('SOURCE_ONLY: no database opening or inverse evaluation.')
        return
    pins = json.loads(PINS.read_text())
    assert pins['preparation_hold'] is False, 'Held for independent source review.'
    assert pins['driver_sha256'] == file_hash(Path(__file__))
    assert pins['limits'] == LIMITS
    for label in ('engine', 'original_pins', 'terminal_labels', 'intersection_receipt'):
        assert file_hash(Path(pins[label]['path'])) == pins[label]['sha256'], label
    labels = json.loads(LABELS.read_text())
    original_pins = json.loads(Path(pins['original_pins']['path']).read_text())
    assert original_pins['driver_sha256'] == pins['engine']['sha256']
    assert original_pins['limits'] == LIMITS
    for label in ('primitive', 'terminal_vectors'):
        assert file_hash(Path(original_pins[label]['path'])) == original_pins[label]['sha256'], label
    assert free_bytes() >= LIMITS['launch_free_disk_bytes'], 'Fresh100MiB disk guard failed.'
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS['memory_bytes'], LIMITS['memory_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS['cpu_seconds'], LIMITS['cpu_seconds']))
    # The original lock excludes both ordinary FIFO windows and other cache users.
    with Path(pins['authoritative']['execution_lock']).open('a') as shared_lock:
        fcntl.flock(shared_lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        with (ROOT / 'execution.lock').open('a') as selected_lock:
            fcntl.flock(selected_lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            assert free_bytes() >= LIMITS['launch_free_disk_bytes']
            engine = load_engine(pins['engine']['path'])
            search = SelectedSearch(pins, labels, engine, original_pins, args.resume)
            search.run()


if __name__ == '__main__':
    main()
