"""Identity-only restoration. Never imports or invokes a physical generator."""
from pathlib import Path
from datetime import datetime, timezone
import gzip
import json
import os
import resource
import time
from compact_storage import (CompactGraph, EDGE, NONE_PARENT, U16, U32, atomic_json,
                             cache_record, decode_cache, decode_edge, decode_node,
                             edge_bytes, integer, memory_limit, node_key, records, sha)

ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
SOURCE = WORK / 'p196_thirteenth_center_continuation2/result'
OLD = WORK / 'p196_twelfth_frontier_continuation/result'
META = WORK / 'p196_thirteenth_memory_plan/resume_metadata_review.json'
BASE = ROOT / 'identity_base'
EXPECTED_META = 'd5bc8584d503152b45bd706f133d4cf778f4834dc54d494e23b39fb8d77f17e6'


def raw_value(path):
    with gzip.open(path, 'rt') as f:
        return json.load(f)


def write_records(name, values, transform):
    path = BASE / name
    count = 0
    with open(path, 'xb') as f:
        for i, value in enumerate(values):
            f.write(transform(value, i))
            count += 1
        f.flush()
        os.fsync(f.fileno())
    return count


def restore_nodes(root, number, expected):
    def encode(x, i):
        key = node_key(x, number)
        assert decode_node(key, number) == x, ('node roundtrip', number, i)
        return key
    assert write_records(f'nodes{number}.bin', records(root/'nodes.json.gz'), encode) == expected


def restore_edges(root, number, nodes, expected, completed):
    def encode(x, i):
        data = edge_bytes(x, nodes)
        assert decode_edge(data) == x, ('edge roundtrip', number, i)
        assert completed[x['from']]
        return data
    assert write_records(f'edges{number}.bin', records(root/'edges.json.gz'), encode) == expected


def main():
    memory_limit()
    started = time.monotonic()
    started_utc = datetime.now(timezone.utc).isoformat()
    assert not BASE.exists(), 'Do not overwrite an existing identity restoration'
    assert sha(META) == EXPECTED_META
    metadata = json.loads(META.read_text())
    for root, key in [(SOURCE, 'files'), (OLD, 'original12_files')]:
        for name, item in metadata[key].items():
            p = root/name
            assert p.stat().st_size == item['bytes'] and sha(p) == item['sha256'], str(p)
    BASE.mkdir()
    atomic_json(ROOT/'restore_started.json', {'started_at_utc': started_utc,
                'pid': os.getpid(), 'cwd': os.getcwd(), 'memory_limit_bytes': 512*1024*1024,
                'source_sha256': sha(Path(__file__)), 'storage_sha256': sha(ROOT/'compact_storage.py'),
                'physical_generator_calls': 0})
    restore_nodes(SOURCE, 13, 169933)
    restore_nodes(OLD, 12, 47295)
    completed13 = bytearray(169933)
    completed12 = bytearray(47295)
    for root, number, mask, expected in [(SOURCE,13,completed13,117026), (OLD,12,completed12,32896)]:
        count = 0
        for i, value in enumerate(records(root/'completed.json.gz')):
            integer(value,0,len(mask)-1)
            assert not mask[value]
            if number == 13:
                assert value == i
            mask[value] = 1
            count += 1
        assert count == expected
        (BASE/f'completed{number}.bin').write_bytes(mask)
    restore_edges(SOURCE,13,169933,266304,completed13)
    restore_edges(OLD,12,47295,75124,completed12)
    def scalar(x,i):
        integer(x,0,2**32-1)
        data=U32.pack(x)
        assert U32.unpack(data)[0] == x
        return data
    assert write_records('depths13.bin',records(SOURCE/'depths.json.gz'),scalar)==169933
    def parent(x,i):
        if x is None:
            assert i == 0
            return NONE_PARENT
        assert x['to']==i
        data=edge_bytes(x,169933)
        assert decode_edge(data)==x
        return data
    assert write_records('parents13.bin',records(SOURCE/'parents.json.gz'),parent)==169933
    def frontier(x,i):
        assert x==117026+i
        return scalar(x,i)
    assert write_records('frontier13.bin',records(SOURCE/'physical_frontier.json.gz'),frontier)==52907
    def closing(x,i):
        assert isinstance(x,list) and x==sorted(set(x))
        mask=0
        for d in x:
            integer(d,0,9);mask|=1<<d
        assert [d for d in range(10) if mask&(1<<d)]==x
        return U16.pack(mask)
    assert write_records('closure_masks13.bin',records(SOURCE/'closing_digits.json.gz'),closing)==169933
    def closure_done(x,i):
        assert type(x) is bool and x
        return bytes([int(x)])
    assert write_records('closure_done13.bin',records(SOURCE/'closure_complete.json.gz'),closure_done)==169933
    for name in ['physical_interrupted','pending_physical_children','centre_interrupted']:
        assert raw_value(SOURCE/(name+'.json.gz')) is None
    seen=set();empty=0;answers=0
    def cache(x,i):
        nonlocal empty,answers
        key,value=cache_record(x)
        assert decode_cache(key,value)==x, ('cache roundtrip',i)
        assert key not in seen
        seen.add(key);empty+=not value;answers+=len(value)//14
        return key+U32.pack(len(value)//14)+value
    assert write_records('cache12.bin',records(SOURCE/'new_twelve_component_cache.json.gz'),cache)==905
    assert (empty,answers)==(895,96)
    for p in BASE.iterdir():
        with p.open('rb') as f:
            os.fsync(f.fileno())
    graph=CompactGraph(BASE)
    files={p.name:{'bytes':p.stat().st_size,'sha256':sha(p)} for p in sorted(BASE.iterdir())}
    receipt={'schema':'p196-r13-compact-identity-v1','status':'IDENTITY_ROUNDTRIP_PASSED_NO_GENERATION',
             'started_at_utc':started_utc,'finished_at_utc':datetime.now(timezone.utc).isoformat(),
             'seconds':time.monotonic()-started,'pid':os.getpid(),'cwd':os.getcwd(),
             'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
             'address_space_limit_bytes':512*1024*1024,'input_commit':metadata['input_commit'],
             'source_metadata_sha256':sha(META),'storage_sha256':sha(ROOT/'compact_storage.py'),
             'restore_sha256':sha(Path(__file__)),'files':files,'counts':graph.counts(),
             'roundtrips':{'nodes13':169933,'nodes12':47295,'edges13':266304,'edges12':75124,
                           'cache12_keys':905,'cache12_empty':895,'cache12_output_rows':96,
                           'depths':169933,'parents':169933,'closure_masks':169933,'frontier':52907},
             'all_original_order_and_ids_retained':True,'physical_generator_calls':0,
             'inverse_queries':0,'orbit_evaluations':0,'native_processes':0,
             'lost_cap24_unretained_progress':'UNKNOWN'}
    atomic_json(ROOT/'identity_receipt.json',receipt)
    print(json.dumps(receipt,indent=2))


if __name__=='__main__':
    main()
