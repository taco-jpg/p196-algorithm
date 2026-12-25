"""Lossless storage only; this module contains no physical generator."""
from array import array
from pathlib import Path
import gzip
import hashlib
import json
import os
import resource
import struct
import sys

EDGE = struct.Struct('<IIBB')
U32 = struct.Struct('<I')
U16 = struct.Struct('<H')
NONE_PARENT = b'\xff' * EDGE.size
MEMORY_BYTES = 512 * 1024 * 1024


def memory_limit():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES, MEMORY_BYTES))


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1024 * 1024), b''):
            h.update(b)
    return h.hexdigest()


def atomic_bytes(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + '.tmp')
    with open(temporary, 'wb') as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(temporary, path)
    fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def atomic_json(path, obj):
    atomic_bytes(path, (json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n').encode())


def records(path):
    """Stream a strict top-level JSON array, one complete element at a time."""
    decoder = json.JSONDecoder()
    with gzip.open(path, 'rt', encoding='utf-8') as f:
        buf = ''
        pos = 0
        eof = False

        def more():
            nonlocal buf, pos, eof
            buf = buf[pos:] + f.read(65536)
            pos = 0
            if len(buf) == 0:
                eof = True

        def token():
            nonlocal pos, eof, buf
            while True:
                while pos < len(buf) and buf[pos].isspace():
                    pos += 1
                if pos < len(buf):
                    return buf[pos]
                if eof:
                    raise ValueError('Unexpected end of JSON array')
                more()

        assert token() == '['
        pos += 1
        if token() == ']':
            pos += 1
        else:
            while True:
                while True:
                    try:
                        value, end = decoder.raw_decode(buf, pos)
                        # A number ending exactly at a chunk boundary may continue.
                        if end == len(buf) and not eof:
                            rest = f.read(65536)
                            if rest:
                                buf = buf[pos:] + rest
                                pos = 0
                                continue
                            eof = True
                        pos = end
                        break
                    except json.JSONDecodeError:
                        rest = f.read(65536)
                        if not rest:
                            raise
                        buf = buf[pos:] + rest
                        pos = 0
                yield value
                sep = token()
                pos += 1
                if sep == ']':
                    break
                assert sep == ',', 'Invalid JSON array separator'
                assert token() != ']', 'Trailing comma'
        assert not buf[pos:].strip()
        assert not f.read().strip(), 'Trailing data after JSON array'


def integer(x, lo, hi):
    assert type(x) is int and lo <= x <= hi, (x, lo, hi)
    return x


def port_byte(p):
    assert isinstance(p, (tuple, list)) and len(p) == 5
    h, lo, hi, delay, started = p
    integer(h, 0, 1); integer(lo, 0, 1); integer(hi, 0, 1)
    integer(delay, -1, 9)
    assert type(started) is bool
    return h | (lo << 1) | (hi << 2) | (int(started) << 3) | ((delay + 1) << 4)


def decode_port(b):
    integer(b, 0, 175)
    delay = (b >> 4) - 1
    assert -1 <= delay <= 9
    return [b & 1, (b >> 1) & 1, (b >> 2) & 1, delay, bool((b >> 3) & 1)]


def node_key(raw, count):
    assert isinstance(raw, (tuple, list)) and len(raw) == 2
    ports, grammar = raw
    assert len(ports) == count
    integer(grammar, 0, 6)
    return bytes([*(port_byte(p) for p in ports), grammar])


def decode_node(key, count):
    assert len(key) == count + 1
    integer(key[-1], 0, 6)
    return [[decode_port(b) for b in key[:-1]], key[-1]]


def tuple_node(key, count):
    n = decode_node(key, count)
    return tuple(tuple(p) for p in n[0]), n[1]


def edge_bytes(e, nodes):
    assert set(e) == {'from', 'to', 'input', 'output'}
    return EDGE.pack(integer(e['from'], 0, nodes - 1), integer(e['to'], 0, nodes - 1),
                     integer(e['input'], 0, 18), integer(e['output'], 0, 18))


def decode_edge(data):
    a, b, x, y = EDGE.unpack(data)
    return {'from': a, 'to': b, 'input': x, 'output': y}


def fixed_records(path, size):
    with open(path, 'rb') as f:
        while True:
            b = f.read(size)
            if not b:
                return
            assert len(b) == size
            yield b


def cache_record(row):
    assert set(row) == {'tail', 'input', 'outputs'}
    key = node_key(row['tail'], 12) + bytes([integer(row['input'], 0, 18)])
    answer = bytearray()
    for target, output in row['outputs']:
        answer.extend(node_key(target, 12))
        answer.append(integer(output, 0, 18))
    return key, bytes(answer)


def decode_cache(key, answer):
    assert len(key) == 14 and len(answer) % 14 == 0
    return {'tail': decode_node(key[:13], 12), 'input': key[13],
            'outputs': [[decode_node(answer[i:i+13], 12), answer[i+13]]
                        for i in range(0, len(answer), 14)]}


def cache_frames(path):
    with open(path, 'rb') as f:
        while True:
            key = f.read(14)
            if not key:
                return
            assert len(key) == 14
            length = f.read(4)
            assert len(length) == 4
            n = U32.unpack(length)[0]
            answer = f.read(n * 14)
            assert len(answer) == n * 14
            yield key, answer


def uint_array(path):
    result = array('I')
    assert result.itemsize == 4
    result.frombytes(Path(path).read_bytes())
    if sys.byteorder != 'little':
        result.byteswap()
    return result


class CompactGraph:
    """Retained physical graph and exact saved component answers; no search."""
    def __init__(self, base):
        base = Path(base)
        self.nodes = list(fixed_records(base / 'nodes13.bin', 14))
        self.index = {k: i for i, k in enumerate(self.nodes)}
        assert len(self.index) == len(self.nodes) == 169933
        self.edges = bytearray((base / 'edges13.bin').read_bytes())
        self.depths = uint_array(base / 'depths13.bin')
        self.parents = bytearray((base / 'parents13.bin').read_bytes())
        self.completed = bytearray((base / 'completed13.bin').read_bytes())
        self.frontier = uint_array(base / 'frontier13.bin')
        self.frontier_head = 0
        self.closure_masks = array('H')
        assert self.closure_masks.itemsize == 2
        self.closure_masks.frombytes((base / 'closure_masks13.bin').read_bytes())
        if sys.byteorder != 'little':
            self.closure_masks.byteswap()
        self.closure_done = bytearray((base / 'closure_done13.bin').read_bytes())
        old_nodes = list(fixed_records(base / 'nodes12.bin', 13))
        self.old_index = {k: i for i, k in enumerate(old_nodes)}
        assert len(self.old_index) == len(old_nodes) == 47295
        self.old_completed = (base / 'completed12.bin').read_bytes()
        old_out = {}
        for data in fixed_records(base / 'edges12.bin', EDGE.size):
            source, target, a, y = EDGE.unpack(data)
            assert self.old_completed[source]
            key = (source << 5) | a
            old_out.setdefault(key, bytearray()).extend(old_nodes[target] + bytes([y]))
        self.old_out = {k: bytes(v) for k, v in old_out.items()}
        self.component_cache = dict(cache_frames(base / 'cache12.bin'))
        assert len(self.component_cache) == 905
        assert sum(not v for v in self.component_cache.values()) == 895
        assert sum(len(v) // 14 for v in self.component_cache.values()) == 96
        assert len(self.edges) == 266304 * EDGE.size
        assert len(self.parents) == 169933 * EDGE.size
        assert len(self.depths) == len(self.completed) == len(self.closure_masks) == len(self.closure_done) == 169933
        assert sum(self.completed) == 117026
        assert list(self.frontier) == list(range(117026, 169933))
        assert all(self.closure_done)

    def counts(self):
        return {'nodes': len(self.nodes), 'edges': len(self.edges) // EDGE.size,
                'completed': sum(self.completed),
                'frontier': len(self.frontier) - self.frontier_head,
                'cache12_keys': len(self.component_cache),
                'cache12_empty': sum(not v for v in self.component_cache.values())}
