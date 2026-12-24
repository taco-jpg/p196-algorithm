#!/usr/bin/env python3
"""Bounded engineering controls only. Never writes or adopts a production cursor."""
import gzip,hashlib,importlib.util,json,os,resource,shutil,signal,subprocess,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
SPATIAL=ROOT.parent.parent
OUT=ROOT/'controls/engineering_0001'
TMP=Path('/tmp/p196_d13_path_engineering_0001')
NODE=os.environ.get('CODEX_PRIMARY_RUNTIME_NODE') or shutil.which('node')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
write=lambda p,x:Path(p).write_text(json.dumps(x,indent=2)+'\n')
spec=importlib.util.spec_from_file_location('path_transport',SPATIAL/'joined_left13/join_convert.py')
transport=importlib.util.module_from_spec(spec);spec.loader.exec_module(transport)


def limits(memory,cpu):
    def apply():
        assert 4 in os.sched_getaffinity(0)
        os.sched_setaffinity(0,{4})
        resource.setrlimit(resource.RLIMIT_AS,(memory,memory))
        resource.setrlimit(resource.RLIMIT_CPU,(cpu,cpu+2))
    return apply


def run(name,command,seconds=90,memory=512*1024**2,cpu=75):
    stdout,stderr=OUT/(name+'.stdout'),OUT/(name+'.stderr')
    start=time.monotonic()
    with stdout.open('w') as out,stderr.open('w') as err:
        p=subprocess.Popen([str(x)for x in command],stdout=out,stderr=err,
                           preexec_fn=limits(memory,cpu),start_new_session=True)
        timeout=False
        try:code=p.wait(timeout=seconds)
        except subprocess.TimeoutExpired:
            timeout=True
            try:os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            code=p.wait()
    receipt={'command':[str(x)for x in command],'exit_code':code,'timeout':timeout,
             'wall_seconds':time.monotonic()-start,'cpu_affinity':[4],
             'memory_limit_bytes':memory,'cpu_limit_seconds':cpu,
             'stdout_sha256':sha(stdout),'stderr_sha256':sha(stderr)}
    write(OUT/(name+'.process.json'),receipt)
    assert code==0 and not timeout,stderr.read_text()[-4000:]
    return stdout,receipt


def archive(p,name):
    target=OUT/(name+'.gz')
    with target.open('wb') as f:
        with gzip.GzipFile(fileobj=f,mode='wb',mtime=0) as z:z.write(Path(p).read_bytes())
    assert gzip.decompress(target.read_bytes())==Path(p).read_bytes()
    return {'path':str(target),'gzip_sha256':sha(target),'uncompressed_sha256':sha(p)}


def main():
    OUT.mkdir(parents=True,exist_ok=False);TMP.mkdir(parents=True,exist_ok=False)
    generated=read(ROOT/'GENERATED.json')
    assert generated['status']=='GENERATED_UNCOMPILED_UNSEARCHED'
    for p,h in generated['inputs'].items():assert sha(p)==h
    for name,h in {**generated['outputs'],**generated['included_sources']}.items():assert sha(ROOT/name)==h
    sources={str(ROOT/name):sha(ROOT/name)for name in ['generate.py','path_engine.cpp','path_mapping.hpp',
       'path_methods.inc','path_filter.js','path_runtime.js','path_reference.js','path_restore.js',
       'check_reference_filter.js','reference_control.js','engineering.py']}
    compiler=shutil.which('g++');assert compiler
    before_children=resource.getrusage(resource.RUSAGE_CHILDREN)
    _,compiled=run('compile',[compiler,
       '-std=c++17','-O2','-Wall','-Wextra','-Wno-misleading-indentation',str(ROOT/'path_engine.cpp'),'-o',str(ROOT/'path_engine')],
       seconds=150,memory=512*1024**2,cpu=120)
    compiled.update(compiler_sha256=sha(compiler),binary_sha256=sha(ROOT/'path_engine'),
                    max_child_rss_kib_including_compiler=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                    inherited_child_rss_kib_before_compile=before_children.ru_maxrss,
                    rss_scope='Cumulative child high-water mark; inherited pre-exec children are explicitly retained',
                    only_child_command_started_by_this_script_so_far_was_compiler=True)
    write(OUT/'compile.json',compiled)
    stdout,_=run('reference_filter',[NODE,'--max-old-space-size=128',str(ROOT/'check_reference_filter.js')],
                  memory=8*1024**3)
    pure=read(stdout);assert pure['status']=='REFERENCE_FILTER_MATCHES_ALL255_SAVED_EXACT_CASES'
    write(OUT/'reference_filter.json',pure)
    parent=SPATIAL/'headed_left13/migration_joined_run0007/resume.json'
    parent_hash='8a7615e3dd48565b91b2d88766cc91c3415f8ad628c1535b3904894edda4a23d'
    assert sha(parent)==parent_hash
    old=read(parent);assert len(old['dom'])==20547 and len(old['cons'])==14279 and len(old['rels'])==27
    packed=transport.pack(parent,ROOT/'path_reference.js',SPATIAL/'joined_left13/frozen/input.json',TMP/'snapshot.bin')
    controls={}
    for mode in ['propagate_all','propagate_undo']:
        native=TMP/(mode+'.dynamic.json');native_state=TMP/(mode+'.native_state.json');reference=TMP/(mode+'.reference_state.json')
        native_stdout,_=run(mode+'_native',[ROOT/'path_engine',TMP/'snapshot.bin',native,'0','0',mode])
        ref_stdout,_=run(mode+'_reference',[NODE,'--max-old-space-size=128','--expose-gc',ROOT/'reference_control.js',
                                           mode,parent,reference,'0'],memory=8*1024**3)
        transport.merge(parent,native,ROOT/'path_reference.js',SPATIAL/'joined_left13/frozen/input.json',native_state)
        a,b=read(native_state),read(reference)
        assert a==b,'Native/reference dynamic or retained metadata mismatch: '+mode
        nsummary,rsummary=read(native_stdout),read(ref_stdout)
        assert nsummary['propagation_ok']==rsummary['propagation_ok']
        assert a['stats']['decisions']==old['stats']['decisions']
        if mode=='propagate_undo':
            for key in ['dom','alive','trail','stack','descend','status','elapsedMs']:
                assert a[key]==old[key], 'Undo changed the original field '+key
        controls[mode]={'all_encoded_fields_equal':True,'decision_delta':0,
          'propagation_ok':nsummary['propagation_ok'],'stats_delta':{k:a['stats'][k]-old['stats'][k]for k in old['stats']},
          'failure':a['failure'],'source_trail_length':len(old['trail']),'output_trail_length':len(a['trail']),
          'reference_max_rss_kib':rsummary['max_rss_kib'],
          'native_state':archive(native_state,mode+'.native_state.json'),
          'reference_state':archive(reference,mode+'.reference_state.json'),
          'native_dynamic':archive(native,mode+'.dynamic.json')}
    assert sha(parent)==parent_hash
    for p,h in sources.items():assert sha(p)==h
    result={'status':'NATIVE_REFERENCE_COMBINED_GAC_AND_UNDO_CONTROLS_PASS',
      'scope':'Engineering clones only; stale headed migration snapshot is never an adoption parent',
      'sources':sources,'generated_sha256':sha(ROOT/'GENERATED.json'),'binary_sha256':sha(ROOT/'path_engine'),
      'original_transport_sha256':sha(SPATIAL/'joined_left13/join_convert.py'),
      'parent':str(parent),'parent_sha256':parent_hash,'parent_unchanged':True,
      'ordinary_constraints':14279,'ordinary_relations':27,'additional_even_path_events':114,
      'pure_reference_control':pure,'compile':compiled,'packed':packed,'controls':controls,
      'new_search_decisions':0,'DFS_equivalence_pending':True,'production_modified':False,
      'no_cap_certificate_or_exclusion_claim':True}
    write(OUT/'receipt.json',result)
    print(json.dumps({'status':result['status'],'binary_sha256':result['binary_sha256'],
       'controls':{k:{q:v[q]for q in ['all_encoded_fields_equal','propagation_ok','stats_delta','source_trail_length','output_trail_length']}
                   for k,v in controls.items()},'new_search_decisions':0}))


if __name__=='__main__':main()
