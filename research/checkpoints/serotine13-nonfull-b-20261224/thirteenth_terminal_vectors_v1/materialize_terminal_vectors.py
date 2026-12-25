"""Materialize only saved correlated DAG paths; no physical generator imports."""
from pathlib import Path
from collections import Counter,defaultdict
from datetime import datetime,timezone
import gzip,hashlib,json,os,resource,time

ROOT=Path(__file__).resolve().parent
INPUT=ROOT.parent/'p196_thirteenth_backward_boundary'
OUT=ROOT/'result'
PINS={
 'result/original_answers.jsonl':'df189de383618365279128ee1a4e6f486ad3b30e8bce346caece7cd1fa028fab',
 'result/generic_bounded_terminal.json':'0e3b18a7d8525be40f5258564d405f26fcb26762d00982588fde6e8b32852b28',
 'result/full_word_last_tail.json':'ec2586b0d9e12d5ce008ab4ec5c24361619fa87e7aed4c3933996ece96801e95',
 'independent_data_review.json':'262ff7339cdee680f372254e109b001671147e78e5255debcfdca8c5a7676c29',
 'BThirteenthBackwardBoundarySpec.lean.txt':'2e895ecd1e919ad23a1ff4fd2d63ef0844663d080a72d34eb496b2357525ad6d',
}
MAX_PATHS=500000
MAX_SECONDS=20
MEMORY_BYTES=512*1024*1024
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def write_json(path,data):
    tmp=path.with_suffix(path.suffix+'.tmp')
    with tmp.open('w') as f:
        json.dump(data,f,sort_keys=True,separators=(',',':'));f.write('\n');f.flush();os.fsync(f.fileno())
    os.replace(tmp,path)
    fd=os.open(path.parent,os.O_RDONLY|os.O_DIRECTORY)
    try:os.fsync(fd)
    finally:os.close(fd)
def tail(v):return tuple(v[0]),v[1]
def portcode(s):
    h,lo,hi,delay,started=s
    assert h in (0,1) and lo in (0,1) and hi in (0,1) and started is True
    assert delay==-1 if h==0 else 0<=delay<10
    return h|(lo<<1)|(hi<<2)|8|((delay+1)<<4)

def main():
    assert not OUT.exists(),'Preserve a prior complete or partial materialization; do not rerun.'
    for name,digest in PINS.items():assert sha(INPUT/name)==digest,name
    free=os.statvfs(ROOT);free_bytes=free.f_bavail*free.f_frsize
    assert free_bytes>=32*1024*1024,'Need space for complete raw data and compressed vectors.'
    resource.setrlimit(resource.RLIMIT_AS,(MEMORY_BYTES,MEMORY_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU,(25,25))
    OUT.mkdir();started=datetime.now(timezone.utc).isoformat();start=time.monotonic()
    write_json(OUT/'started.json',{'started_at_utc':started,'script_sha256':sha(Path(__file__)),
        'input_sha256':PINS,'input_commit':'30b84fb8d33653a4078517df6707618f418c401c',
        'limits':{'algorithm_seconds':MAX_SECONDS,'paths':MAX_PATHS,'memory_bytes':MEMORY_BYTES},
        'free_disk_before_bytes':free_bytes,'physical_evaluations':0,'native_processes':0})
    def budget():
        if time.monotonic()-start>=MAX_SECONDS:raise TimeoutError('20-second data-only materialization cap')
    counts={'generic_list_paths':0,'full_word_list_paths':0,'dfs_calls':0}
    active=[];unique=set();restricted_unique=set();centres=Counter();restricted_centres=Counter()
    try:
        dag=json.loads((INPUT/'result/generic_bounded_terminal.json').read_text())
        required={idx for layer in dag['layers_reverse_order'] for idx,pos in layer['original_edge_refs']}
        entries={}
        with (INPUT/'result/original_answers.jsonl').open() as f:
            for line in f:
                x=json.loads(line)
                if x['id'] in required:entries[x['id']]=x
        assert set(entries)==required
        incoming={}
        for layer in dag['layers_reverse_order']:
            row=layer['row'];buckets=defaultdict(list)
            for idx,pos in layer['original_edge_refs']:
                entry=entries[idx]
                assert entry['type']==layer['type']
                target=tail(entry['outputs'][pos]);source=tail(entry['input'])
                buckets[target].append((idx,pos,portcode(entry['state']),source))
            incoming[row]=buckets
        assert set(incoming)==set(range(13))
        with (OUT/'generic_list_paths.bin').open('xb') as generic,(OUT/'full_word_list_paths.bin').open('xb') as full:
            def progress():
                generic.flush();full.flush();os.fsync(generic.fileno());os.fsync(full.fileno())
                write_json(OUT/'progress.json',{'counts':counts,'active_dfs_stack':active,
                    'generic_distinct_so_far':len(unique),'full_word_distinct_so_far':len(restricted_unique),
                    'seconds':time.monotonic()-start,'not_a_complete_result':True})
            def dfs(row,target,reverse_ports,full_word):
                counts['dfs_calls']+=1
                if counts['dfs_calls']%1024==0:budget()
                if row<0:
                    assert target[0]==() and target[1] is not None and target[1]%2==0 and 0<=target[1]<=18
                    digit=target[1]//2;record=bytes(reversed(reverse_ports))+bytes([digit])
                    assert len(record)==14
                    counts['generic_list_paths']+=1
                    if counts['generic_list_paths']>MAX_PATHS:raise RuntimeError('500000-path cap')
                    generic.write(record);unique.add(record);centres[digit]+=1
                    if full_word:
                        full.write(record);restricted_unique.add(record);restricted_centres[digit]+=1
                        counts['full_word_list_paths']+=1
                    if counts['generic_list_paths']%8192==0:progress()
                    return
                options=incoming[row].get(target,[])
                active.append({'row':row,'target':[list(target[0]),target[1]],'next_option':0,
                    'reverse_ports':list(reverse_ports),'full_word':full_word})
                for choice,(idx,pos,code,source) in enumerate(options):
                    active[-1]['next_option']=choice
                    dfs(row-1,source,reverse_ports+(code,),source==((15,5),0) if row==12 else full_word)
                    active[-1]['next_option']=choice+1
                active.pop()
            try:
                dfs(12,((11,11),0),(),False);progress()
            except BaseException:
                progress();raise
        assert counts['generic_list_paths']==393580 and counts['full_word_list_paths']==125268
        assert restricted_unique<=unique and not active
        outputs=[]
        for label,records,paths,center_counts in [
            ('generic',unique,counts['generic_list_paths'],centres),
            ('full_word',restricted_unique,counts['full_word_list_paths'],restricted_centres)]:
            budget();ordered=sorted(records);raw=b''.join(ordered)
            assert len(raw)==14*len(records)
            compressed=gzip.compress(raw,mtime=0)
            assert gzip.decompress(compressed)==raw
            file=OUT/(label+'_distinct_vectors.bin.gz');file.write_bytes(compressed)
            with file.open('rb') as f:os.fsync(f.fileno())
            outputs.append({'mode':label,'list_paths':paths,'distinct_vectors':len(records),
                'vector_bytes':14,'path_counts_by_source_digit':dict(sorted(center_counts.items())),
                'distinct_vectors_by_source_digit':dict(sorted(Counter(r[-1] for r in records).items())),
                'distinct_port_codes':sorted({x for r in records for x in r[:13]}),
                'distinct_codes_by_port':[sorted({r[j] for r in records}) for j in range(13)],
                'path_file':label+'_list_paths.bin','path_file_sha256':sha(OUT/(label+'_list_paths.bin')),
                'sorted_vector_sha256':hashlib.sha256(raw).hexdigest(),'compressed_file':file.name,
                'compressed_bytes':len(compressed),'compressed_sha256':sha(file)})
            del ordered,raw,compressed
        budget()
        report={'schema':'p196-r13-terminal-vector-materialization-v1',
            'status':'COMPLETE_DATA_ONLY_TERMINAL_VECTOR_MATERIALIZATION',
            'started_at_utc':started,'finished_at_utc':datetime.now(timezone.utc).isoformat(),
            'seconds':time.monotonic()-start,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            'script_sha256':sha(Path(__file__)),'input_commit':'30b84fb8d33653a4078517df6707618f418c401c',
            'input_sha256':PINS,'counts':counts,'outputs':outputs,
            'record_format':'13 chronological port bytes followed by source-centre digit d; coefficient is2*d',
            'port_encoding':'h | (lo<<1) | (hi<<2) | 8 | ((delay+1)<<4)',
            'sorted_order':'lexicographic unsigned bytes; fixed width14; duplicates removed separately',
            'physical_generator_imports':0,'physical_evaluations':0,'native_processes':0,
            'ordinary_orbit_evaluations':0,'full_forward_graph_closed':False,
            'qualification':'Exact saved-data path materialization only; original answer semantics and Lean certificates remain native pending.'}
        write_json(OUT/'report.json',report)
        print(json.dumps(report,separators=(',',':')))
    except BaseException as error:
        write_json(OUT/'interrupted.json',{'type':type(error).__name__,'message':str(error),'counts':counts,
            'active_dfs_stack':active,'seconds':time.monotonic()-start,'rerun_prohibited':True})
        raise

if __name__=='__main__':main()
